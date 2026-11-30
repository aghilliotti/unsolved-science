"""Exact checks of the graph-only color count and alternating-walk criteria."""
from fractions import Fraction
from itertools import combinations, permutations
from math import gcd


def rref(rows, width):
    matrix = [list(map(Fraction, row)) for row in rows]
    pivots = []
    for col in range(width):
        next_row = len(pivots)
        row_id = next((i for i in range(next_row, len(matrix)) if matrix[i][col]), None)
        if row_id is None:
            continue
        matrix[next_row], matrix[row_id] = matrix[row_id], matrix[next_row]
        row = matrix[next_row]
        divisor = row[col]
        matrix[next_row] = row = [entry / divisor for entry in row]
        for i, other in enumerate(matrix):
            if i != next_row and other[col]:
                factor = other[col]
                matrix[i] = [a - factor*b for a, b in zip(other, row)]
        pivots.append(col)
    return matrix, pivots


def nullbasis(rows, width):
    matrix, pivots = rref(rows, width)
    basis = []
    for free in range(width):
        if free in pivots:
            continue
        vector = [0] * width
        vector[free] = 1
        for col, row in zip(pivots, matrix):
            vector[col] = -row[free]
        basis.append(vector)
    return basis


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def zero_in_convex_hull(points):
    dimension = len(points[0])
    for size in range(1, min(dimension + 1, len(points)) + 1):
        for group in combinations(points, size):
            rows = [tuple(row) + (0,) for row in zip(*group)]
            rows.append((1,) * (size + 1))
            matrix, pivots = rref(rows, size)
            if len(pivots) != size:
                continue
            if any(row[-1] for row in matrix[size:]):
                continue
            if all(row[-1] >= 0 for row in matrix[:size]):
                return True
    return False


def proper_colorings(neighbors, count):
    colors = []
    def search(used):
        node = len(colors)
        if node == len(neighbors):
            if used == count:
                yield tuple(colors)
            return
        banned = {colors[v] for v in neighbors[node] if v < node}
        for color in range(min(used + 1, count)):
            if color not in banned:
                colors.append(color)
                yield from search(max(used, color + 1))
                colors.pop()
    yield from search(0)


def optimal_colorings(neighbors):
    for count in range(len(neighbors) + 1):
        colorings = iter(proper_colorings(neighbors, count))
        first = next(colorings, None)
        if first is not None:
            yield count, first
            for colors in colorings:
                yield count, colors
            return


def graph_components(neighbors):
    unseen = set(range(len(neighbors)))
    while unseen:
        first = unseen.pop()
        side = {first: 0}
        queue = [first]
        bipartite = True
        for v in queue:
            for u in neighbors[v]:
                if u not in side:
                    unseen.remove(u)
                    queue.append(u)
                    side[u] = 1 - side[v]
                else:
                    bipartite &= side[u] != side[v]
        sides = tuple(frozenset(x for x in side if side[x] == i) for i in (0, 1))
        yield frozenset(queue), sides if bipartite else None


def graph_neighbors(order, edges):
    neighbors = [set() for _ in range(order)]
    for u, v in edges:
        neighbors[u].add(v)
        neighbors[v].add(u)
    return neighbors


def vertex_equality(order, edges):
    if not edges:
        return True
    neighbors = graph_neighbors(order, edges)
    if not all(neighbors):
        return False
    components = list(graph_components(neighbors))
    for count, colors in optimal_colorings(neighbors):
        def profile(subset):
            values = [0] * count
            for v in subset:
                values[colors[v]] += 1
            return values
        side_diffs = [[a-b for a,b in zip(profile(sides[0]), profile(sides[1]))]
                      for _, sides in components if sides is not None]
        orthogonal = nullbasis(side_diffs, count)
        coords = list(zip(*orthogonal)) if orthogonal else [()] * count
        if len(set(coords)) < count:
            continue
        points = set(coords)
        for vertices, sides in components:
            for size in range(1, len(vertices) + 1):
                for choice in combinations(vertices, size):
                    chosen = frozenset(choice)
                    if sides is not None and chosen in sides:
                        continue
                    adjacent = set().union(*(neighbors[v] for v in chosen))
                    if chosen & adjacent:
                        continue
                    delta = [a-b for a,b in zip(profile(adjacent), profile(chosen))]
                    points.add(tuple(dot(row, delta) for row in orthogonal))
        if not zero_in_convex_hull(list(points)):
            return True
    return False


def edge_equality(order, edges):
    if not edges:
        return True
    incidence = [[int(v in edge) for edge in edges] for v in range(order)]
    relations = nullbasis(incidence, len(edges))
    line_graph = [{j for j, other in enumerate(edges) if i != j and set(edge).intersection(other)}
                  for i, edge in enumerate(edges)]
    for count, colors in optimal_colorings(line_graph):
        colored = [[sum(x for x, color in zip(rel, colors) if color == i)
                    for i in range(count)] for rel in relations]
        orthogonal = nullbasis(colored, count)
        coords = list(zip(*orthogonal)) if orthogonal else [()] * count
        if len(set(coords)) == count:
            return True
    return False


def bipartite_hall(neighbors, sides):
    if len(sides[0]) == len(sides[1]):
        return False
    for own, opposite in (sides, sides[::-1]):
        for size in range(1, len(own)):
            for choice in combinations(own, size):
                adjacent = set().union(*(neighbors[v] for v in choice))
                if len(adjacent)*len(own) <= size*len(opposite):
                    return False
    return True



def feasible(inequalities, dimension):
    # Integer Fourier-Motzkin elimination for inequalities row*x >= rhs.
    rows = set(inequalities)
    while dimension:
        if any(not any(coeffs) and rhs > 0 for coeffs, rhs in rows):
            return False
        rows = {(coeffs, rhs) for coeffs, rhs in rows if any(coeffs)}
        def estimated_pairs(column):
            return (sum(a[column] > 0 for a, _ in rows) *
                    sum(a[column] < 0 for a, _ in rows))
        column = min(range(dimension), key=estimated_pairs)
        positive, negative, following = [], [], set()
        for coeffs, rhs in rows:
            slope = coeffs[column]
            rest = coeffs[:column] + coeffs[column+1:]
            if slope > 0:
                positive.append((slope, rest, rhs))
            elif slope < 0:
                negative.append((-slope, rest, rhs))
            else:
                following.add((rest, rhs))
        for gain, left, left_rhs in positive:
            for loss, right, right_rhs in negative:
                combined = tuple(loss*a + gain*b for a, b in zip(left, right))
                rhs = loss*left_rhs + gain*right_rhs
                divisor = gcd(*combined, rhs) or 1
                following.add((tuple(entry // divisor for entry in combined), rhs // divisor))
        rows = following
        dimension -= 1
    return all(rhs <= 0 for _, rhs in rows)


def direct_coloring_feasibility(conflict_graph, incidence, label_count):
    positive = [
        (tuple(int(i == j) for i in range(label_count)), 1)
        for j in range(label_count)
    ]
    for count, coloring in optimal_colorings(conflict_graph):
        representatives = [coloring.index(j) for j in range(count)]
        def difference(u, v):
            return tuple(x-y for x,y in zip(incidence[u], incidence[v]))
        equalities = []
        for u, color in enumerate(coloring):
            v = representatives[color]
            if u != v:
                equalities.extend([(difference(u, v), 0), (difference(v, u), 0)])
        for order in permutations(representatives):
            strict = [(difference(v, u), 1) for u,v in zip(order, order[1:])]
            if feasible(positive + equalities + strict, label_count):
                return True
    return False


def direct_vertex_equality(order, edges):
    graph = graph_neighbors(order, edges)
    incidence = [[int(v in edge) for edge in edges] for v in range(order)]
    return direct_coloring_feasibility(graph, incidence, len(edges))


def direct_edge_equality(order, edges):
    line_graph = [{j for j, other in enumerate(edges) if i != j and set(edge).intersection(other)}
                  for i, edge in enumerate(edges)]
    incidence = [[int(v in edge) for v in range(order)] for edge in edges]
    return direct_coloring_feasibility(line_graph, incidence, order)

def main():
    for order, edges, vertex_expected, edge_expected in (
        (2, [(0, 1)], False, True),
        (3, [(0, 1), (1, 2)], True, True),
        (3, [(0, 1), (1, 2), (0, 2)], True, True),
        (4, [(0, 1), (1, 2), (2, 3)], False, True),
        (4, [(0, 1), (1, 2), (2, 3), (0, 3)], False, False),
        (5, [(0, 1), (1, 2), (2, 3), (3, 4)], True, True),
        (5, [(0, 1), (0, 2), (1, 3), (1, 4)], False, True),
        (5, [(0, 1), (1, 2), (0, 2)], False, True),
        (6, [(0, 1), (1, 2), (0, 2), (0, 3), (1, 4), (2, 5)], False, True),
    ):
        assert vertex_equality(order, edges) == vertex_expected, (order, edges)
        assert edge_equality(order, edges) == edge_expected, (order, edges)
    checked = 0
    primal_checked = 0
    for order in range(2, 6):
        possible = list(combinations(range(order), 2))
        for bits in range(1 << len(possible)):
            edges = [edge for i, edge in enumerate(possible) if bits >> i & 1]
            if order <= 4:
                assert vertex_equality(order, edges) == direct_vertex_equality(order, edges)
                assert edge_equality(order, edges) == direct_edge_equality(order, edges)
                primal_checked += 1
            neighbors = graph_neighbors(order, edges)
            components = list(graph_components(neighbors))
            if len(components) == 1 and components[0][1] is not None:
                assert vertex_equality(order, edges) == bipartite_hall(neighbors, components[0][1])
                checked += 1
    print(f"Primal feasibility checks for both equalities on {primal_checked} labeled graphs.")
    print(f"Verified nine exact examples and the Hall specialization on {checked} labeled connected bipartite graphs.")


if __name__ == "__main__":
    main()
