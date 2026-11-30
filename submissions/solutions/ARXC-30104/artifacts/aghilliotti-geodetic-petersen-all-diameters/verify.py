#!/usr/bin/env python3
"""Exact finite checks for the all-length Petersen-subdivision classification."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, permutations
from math import comb


VERTICES = tuple(frozenset(pair) for pair in combinations(range(5), 2))
EDGES = tuple((a, b) for a, b in combinations(range(10), 2)
              if VERTICES[a].isdisjoint(VERTICES[b]))
INDEX = {edge: i for i, edge in enumerate(EDGES)}
ADJ = tuple(tuple((b if a == v else a, 1 << i)
                  for i, (a, b) in enumerate(EDGES) if v in (a, b))
            for v in range(10))
ALL = (1 << len(EDGES)) - 1


def bits(indices):
    return sum(1 << i for i in indices)


def edge_index(a, b):
    return INDEX[tuple(sorted((a, b)))]


def canonical_path(a, b):
    if a == b:
        return 0
    if tuple(sorted((a, b))) in INDEX:
        return 1 << edge_index(a, b)
    shared = set(v for v, _ in ADJ[a]) & set(v for v, _ in ADJ[b])
    middle, = shared
    return bits((edge_index(a, middle), edge_index(middle, b)))


CANONICAL = tuple(tuple(canonical_path(a, b) for b in range(10))
                  for a in range(10))


def graph_cycles(size):
    masks = set()
    for vertices in combinations(range(10), size):
        for tail in permutations(vertices[1:]):
            walk = (vertices[0], *tail, vertices[0])
            edges = [tuple(sorted((a, b))) for a, b in zip(walk, walk[1:])]
            if all(edge in INDEX for edge in edges):
                masks.add(bits(INDEX[edge] for edge in edges))
    return masks


def cut(sides):
    return bits(i for i, (a, b) in enumerate(EDGES)
                if ((sides >> a) ^ (sides >> b)) & 1)


CUTS = tuple(cut(sides) for sides in range(1 << 9))


def parity_class(mask):
    return min(mask ^ member for member in CUTS)


def tree_paths(tree, root):
    paths = {root: 0}
    pending = [root]
    while pending:
        v = pending.pop()
        for w, edge in ADJ[v]:
            if tree & edge and w not in paths:
                paths[w] = paths[v] | edge
                pending.append(w)
    return paths


def tree_domains():
    classes = defaultdict(list)
    for indices in combinations(range(15), 9):
        tree = bits(indices)
        first = tree_paths(tree, 0)
        if len(first) == 10:
            paths = (first, *(tree_paths(tree, root) for root in range(1, 10)))
            classes[parity_class(ALL ^ tree)].append((tree, paths))
    return classes


def opposing_constraints():
    groups = [[] for _ in VERTICES]
    for i, j in combinations(range(15), 2):
        a, b = EDGES[i]
        c, d = EDGES[j]
        groups[max(a, b, c, d)].append((1 << i, 1 << j, a, b, c, d))
    return tuple(groups)


CONSTRAINTS = opposing_constraints()


def implied_equalities(profile, group, parity):
    for e, f, a, b, c, d in group:
        ta, pa = profile[a]
        tb, pb = profile[b]
        tc, _ = profile[c]
        td, _ = profile[d]
        if (ta | tb) & f or (tc | td) & e:
            continue
        ac, bd, ad, bc = pa[a][c], pb[b][d], pa[a][d], pb[b][c]
        if (parity & (e ^ f ^ ac ^ bd)).bit_count() % 2:
            continue
        if (parity & (e ^ f ^ ad ^ bc)).bit_count() % 2:
            continue
        yield tuple(((ac >> i) & 1) + ((bd >> i) & 1)
                    - ((ad >> i) & 1) - ((bc >> i) & 1) for i in range(15))


def profiles(classes):
    assigned = []
    visit_counts = [0] * 11

    def visit(domain, parity):
        v = len(assigned)
        visit_counts[v] += 1
        if v == 10:
            yield parity, tuple(assigned)
            return
        for tree, paths in domain:
            if any(paths[v][w] != other[w][v]
                   for w, (_, other) in enumerate(assigned)):
                continue
            assigned.append((tree, paths))
            if not any(any(row) and (min(row) >= 0 or max(row) <= 0)
                       for row in implied_equalities(assigned, CONSTRAINTS[v], parity)):
                yield from visit(domain, parity)
            assigned.pop()

    for parity, domain in sorted(classes.items()):
        yield from visit(domain, parity)
    assert visit_counts == [63, 2000, 14168, 30557, 14206, 17780, 9541, 676, 66, 19, 19]


def echelon(rows):
    basis = {}
    for values in rows:
        row = list(map(Fraction, values))
        for i, pivot in sorted(basis.items()):
            factor = row[i]
            if factor:
                row = [a - factor * b for a, b in zip(row, pivot)]
        for i, value in enumerate(row):
            if value:
                basis[i] = [a / value for a in row]
                break
    for i in sorted(basis, reverse=True):
        pivot = basis[i]
        for j in tuple(basis):
            if j < i and basis[j][i]:
                factor = basis[j][i]
                basis[j] = [a - factor * b for a, b in zip(basis[j], pivot)]
    return basis


def check_profiles(matchings):
    classes = tree_domains()
    assert len(classes) == 63
    assert sum(map(len, classes.values())) == 2000
    survivors = Counter()
    for parity, profile in profiles(classes):
        assert parity == parity_class(ALL)
        remaining = sum(paths[v][w] != CANONICAL[v][w]
                        for v, (_, paths) in enumerate(profile) for w in range(v))
        rows = tuple(row for group in CONSTRAINTS
                     for row in implied_equalities(profile, group, parity))
        basis = echelon(rows)
        forced_zero = sum(sum(bool(value) for value in row) == 1
                          for row in basis.values())
        survivors[remaining, len(basis), forced_zero] += 1
        if not remaining:
            assert len(basis) == 9
            assert all(sum(row[i] for i in range(15) if matching & (1 << i)) == 0
                       for row in rows for matching in matchings)
        else:
            assert forced_zero > 0
    assert survivors == {(0, 9, 0): 1, (5, 14, 5): 12, (10, 10, 5): 6}
    print("Tree profiles (noncanonical pairs, rank, forced-zero lengths):", dict(survivors))


def check_core():
    pentagons = graph_cycles(5)
    hexagons = graph_cycles(6)
    assert len(pentagons) == 12 and len(hexagons) == 10
    matchings = tuple(bits(indices) for indices in combinations(range(15), 5)
                      if len({v for i in indices for v in EDGES[i]}) == 10)
    assert len(matchings) == 6
    assert all(sum(bool(matching & (1 << i)) for matching in matchings) == 2
               for i in range(15))
    assert len(echelon([[int(bool(matching & (1 << i))) for i in range(15)]
                        for matching in matchings])) == 6
    for matching in matchings:
        complement = ALL ^ matching
        split = [(a, b) for a, b in combinations(pentagons, 2)
                 if not a & b and a | b == complement]
        assert len(split) == 1
        cut_side = set(v for i, edge in enumerate(EDGES)
                       if split[0][0] & (1 << i) for v in edge)
        assert len(cut_side) == 5 and matching == cut(bits(cut_side))
        assert all((matching & cycle).bit_count() == 2 for cycle in hexagons)

    # Each coefficient y_j is witnessed by two complementary pentagon paths
    # whose difference is exactly twice the j-th matching coordinate.
    witnesses = set()
    for cycle in pentagons:
        for root in range(10):
            for target in range(root):
                short_path = CANONICAL[root][target]
                if short_path.bit_count() != 2 or short_path & cycle != short_path:
                    continue
                long_path = cycle ^ short_path
                difference = tuple((long_path & m).bit_count() - (short_path & m).bit_count()
                                   for m in matchings)
                if sum(value != 0 for value in difference) == 1 and 2 in difference:
                    witnesses.add(difference.index(2))
    assert witnesses == set(range(6))

    no_pentagon = 0
    for i, j in combinations(range(15), 2):
        e, f = 1 << i, 1 << j
        if any(cycle & e and cycle & f for cycle in pentagons):
            continue
        no_pentagon += 1
        a, b = EDGES[i]
        c, d = EDGES[j]
        ac, bd, ad, bc = (CANONICAL[u][v] for u, v in ((a, c), (b, d), (a, d), (b, c)))
        assert all(path.bit_count() == 2 for path in (ac, bd, ad, bc))
        assert (e | f | ac | bd) in hexagons and (e | f | ad | bc) in hexagons
    assert no_pentagon == 15
    assert all(any(cycle & (1 << i) for cycle in pentagons) for i in range(15))
    assert not graph_cycles(3) and not graph_cycles(4)

    types = Counter()
    for perm in permutations(range(5)):
        vertices = [VERTICES.index(frozenset(perm[i] for i in pair)) for pair in VERTICES]
        edges = [edge_index(vertices[a], vertices[b]) for a, b in EDGES]
        action = [matchings.index(bits(edges[i] for i in range(15) if matching & (1 << i)))
                  for matching in matchings]
        cycles = []
        todo = set(range(6))
        while todo:
            start = current = min(todo)
            size = 0
            while current in todo:
                todo.remove(current)
                current = action[current]
                size += 1
            assert current == start
            cycles.append(size)
        types[tuple(sorted(cycles))] += 1
    assert types == {(1, 1, 1, 1, 1, 1): 1, (2, 2, 2): 10, (1, 1, 2, 2): 15,
                     (3, 3): 20, (6,): 20, (1, 1, 4): 30, (1, 5): 24}

    fixed_counts = 0
    for cycles, multiplicity in types.items():
        coefficients = [1] + [0] * 6
        for size in cycles:
            for j in range(size, 7):
                coefficients[j] += coefficients[j - size]
        fixed_counts += multiplicity * coefficients[6]
    partitions = [1] + [0] * 6
    for part in range(1, 7):
        for weight in range(part, 7):
            partitions[weight] += partitions[weight - part]
    assert comb(11, 5) == 462 and fixed_counts == 120 * 12 and partitions[6] == 11
    print("Core: six independent matchings, 90 pentagon pairs, 15 double-hexagon pairs.")
    print("Diameter 8: 462 labeled and 12 unlabeled subdivisions (11 predicted).")
    return matchings


if __name__ == "__main__":
    check_profiles(check_core())
