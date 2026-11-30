"""Exact checks for the unit-edge comparison. Run with Python 3, standard library only."""

from fractions import Fraction
from itertools import combinations
from math import inf

HALF = Fraction(1, 2)


def hops(n, edges):
    distance = [[inf] * n for _ in range(n)]
    for v in range(n):
        distance[v][v] = 0
    for u, v in edges:
        distance[u][v] = distance[v][u] = 1
    for pivot in range(n):
        for u in range(n):
            for v in range(n):
                distance[u][v] = min(distance[u][v], distance[u][pivot] + distance[pivot][v])
    return distance


def endpoints(center):
    edge, offset = center
    u, v = edge
    if u == v:
        return ((u, 0),)
    return ((u, offset), (v, 1 - offset))


def at_vertex(distance, center, target):
    return min(length + distance[vertex][target] for vertex, length in endpoints(center))


def separation(distance, left, right):
    result = min(
        a + distance[u][v] + b
        for u, a in endpoints(left)
        for v, b in endpoints(right)
    )
    if left[0] == right[0]:
        result = min(result, abs(left[1] - right[1]))
    return result


def covers_unit(intervals):
    covered_to = 0
    for left, right in sorted(intervals):
        if left > covered_to:
            return False
        covered_to = max(covered_to, right)
    return covered_to == 1


def is_forest(n, edges):
    parent = list(range(n))

    def root(vertex):
        while parent[vertex] != vertex:
            vertex = parent[vertex]
        return vertex

    for u, v in edges:
        ru, rv = root(u), root(v)
        if ru == rv:
            return False
        parent[ru] = rv
    return True


def ordinary_coloring(vertices, edges):
    neighbors = {v: set() for v in vertices}
    for u, v in edges:
        neighbors[u].add(v)
        neighbors[v].add(u)
    remaining = set(vertices)
    order = []
    max_removed_degree = -1
    while remaining:
        vertex = min(remaining, key=lambda v: (len(neighbors[v] & remaining), v))
        max_removed_degree = max(max_removed_degree, len(neighbors[vertex] & remaining))
        remaining.remove(vertex)
        order.append(vertex)
    assigned = {}
    for vertex in reversed(order):
        unavailable = {assigned[v] for v in neighbors[vertex] if v in assigned}
        assigned[vertex] = next(c for c in range(len(vertices)) if c not in unavailable)
    return assigned, max_removed_degree


def check_cover(n, edges, balls, k):
    edges = set(edges)
    for (u, v), offset, color in balls:
        assert 0 <= color < k
        if u == v:
            assert offset == 0 and 0 <= u < n
        else:
            assert (u, v) in edges and 0 < offset < 1
    distance = hops(n, edges)
    for (a, t, i), (b, s, j) in combinations(balls, 2):
        if i == j:
            assert separation(distance, (a, t), (b, s)) > 1, "same-color meeting"
    for vertex in range(n):
        assert any(at_vertex(distance, (edge, t), vertex) <= HALF for edge, t, _ in balls)
    for edge in edges:
        u, v = edge
        intervals = []
        for support, t, _ in balls:
            if support == edge:
                intervals.append((max(0, t - HALF), min(1, t + HALF)))
            du = at_vertex(distance, (support, t), u)
            dv = at_vertex(distance, (support, t), v)
            if du <= HALF:
                intervals.append((0, HALF - du))
            if dv <= HALF:
                intervals.append((HALF + dv, 1))
        assert covers_unit(intervals), "uncovered segment"

    s = {u: color for (u, v), _, color in balls if u == v}
    t = set(range(n)) - s.keys()
    supports = [{edge for edge, _, color in balls if edge[0] != edge[1] and color == i}
                for i in range(k)]
    assert all(is_forest(n, f) for f in supports)
    assert all(u in s and v in s for u, v in edges - set.union(*supports))
    assert all(s[u] != s[v] for u, v in edges if u in s and v in s)
    t_edges = [(u, v) for u, v in edges if u in t and v in t]
    t_assignment, max_degree = ordinary_coloring(t, t_edges)
    assert max_degree <= 2 * k - 1
    labels = s | {v: color + k for v, color in t_assignment.items()}
    assert all(labels[u] != labels[v] for u, v in edges)
    assert len(set(labels.values())) <= 3 * k
    return len(s), len(t), len(set(labels.values()))


def main():
    checked = 0
    for n in range(1, 6):
        potential = list(combinations(range(n), 2))
        for mask in range(1 << len(potential)):
            edges = [edge for i, edge in enumerate(potential) if mask & (1 << i)]
            coloring, _ = ordinary_coloring(set(range(n)), edges)
            balls = [((u, u), 0, color) for u, color in coloring.items()]
            assert check_cover(n, edges, balls, 1 + max(coloring.values()))[:2] == (n, 0)
            checked += 1

    quarter = Fraction(1, 4)
    source_k4 = [((0, 1), HALF, 0), ((2, 3), HALF, 1),
                 ((0, 2), 3 * quarter, 0), ((1, 3), 3 * quarter, 0),
                 ((0, 3), quarter, 1), ((1, 2), quarter, 1)]
    assert check_cover(4, combinations(range(4), 2), source_k4, 2) == (0, 4, 4)

    mixed = [((0, 1), HALF, 0), ((1, 2), quarter, 2), ((2, 2), 0, 1)]
    assert check_cover(3, [(0, 1), (1, 2)], mixed, 3) == (1, 2, 3)
    print(f"Verified {checked} labeled vertex-center covers, the source K4 cover, and a mixed cover.")


if __name__ == "__main__":
    main()
