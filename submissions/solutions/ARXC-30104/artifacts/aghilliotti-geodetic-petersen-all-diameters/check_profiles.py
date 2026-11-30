#!/usr/bin/env python3
"""Independent cycle-basis parity and rational check of Petersen tree profiles."""
from collections import defaultdict
from fractions import Fraction
from itertools import combinations
from verify_d8 import EDGES

VERTICES = 10
EDGE_COUNT = len(EDGES)
EACH_EDGE = (1 << EDGE_COUNT) - 1


def indexed_tree_paths(used):
    adjacency = [[] for _ in range(VERTICES)]
    for edge in used:
        a, b = EDGES[edge]
        adjacency[a].append((b, 1 << edge))
        adjacency[b].append((a, 1 << edge))
    all_paths = []
    for root in range(VERTICES):
        paths = {root: 0}
        queue = [root]
        for vertex in queue:
            for target, edge in adjacency[vertex]:
                if target not in paths:
                    paths[target] = paths[vertex] | edge
                    queue.append(target)
        if len(paths) != VERTICES:
            return None
        all_paths.append(tuple(paths[v] for v in range(VERTICES)))
    return tuple(all_paths)


def output_for_cycle_basis(mask, basis):
    return tuple((mask & cycle).bit_count() % 2 for cycle in basis)


def row_of(u, v, w, z):
    return tuple(((u >> i) & 1) + ((v >> i) & 1) - ((w >> i) & 1) - ((z >> i) & 1)
                 for i in range(EDGE_COUNT))


def zero_forced_by_rows(rows):
    basis = {}
    for row in rows:
        values = list(map(Fraction, row))
        for column in sorted(basis):
            scalar = values[column]
            if scalar:
                values = [v - scalar * w for v, w in zip(values, basis[column])]
        if not any(values):
            continue
        j = next(i for i, x in enumerate(values) if x)
        pivot = values[j]
        values = [x / pivot for x in values]
        for i, w in basis.items():
            if w[j]:
                basis[i] = [v - w[j] * x for v, x in zip(w, values)]
        basis[j] = values
    return {j for j, row in basis.items() if sum(map(bool, row)) == 1}


def enumerate_profiles():
    groups = defaultdict(list)
    basis = None
    for tree in combinations(range(EDGE_COUNT), VERTICES - 1):
        paths = indexed_tree_paths(tree)
        if paths is None:
            continue
        used = sum(1 << i for i in tree)
        non_tree = used ^ EACH_EDGE
        if basis is None:
            basis = tuple((1 << i) | paths[a][b]
                          for i, (a, b) in enumerate(EDGES) if (1 << i) & non_tree)
        groups[output_for_cycle_basis(non_tree, basis)].append((used, paths))
    assert len(basis) == 6 and sum(len(v) for v in groups.values()) == 2000
    assert len(groups) == 63  # One switching class has no spanning-tree cotree.

    # Independent root order. A step may make new opposite-edge pairs available.
    order = (9, 6, 4, 7, 2, 8, 1, 0, 3, 5)
    events = [[] for _ in range(VERTICES)]
    position = {v: i for i, v in enumerate(order)}
    for i, j in combinations(range(EDGE_COUNT), 2):
        a, b = EDGES[i]
        c, d = EDGES[j]
        depth = max(position[u] for u in (a, b, c, d))
        events[depth].append((i, j, a, b, c, d))

    canonical = {}
    survivors = defaultdict(int)
    joined = [None for _ in order]

    def extend(group, depth, equalities):
        if depth == VERTICES:
            noncanonical = sum(joined[u][1][u][v].bit_count() != (1 if (u, v) in EDGES else 2)
                               for u, v in combinations(range(VERTICES), 2))
            if noncanonical:
                assert zero_forced_by_rows(equalities)
            else:
                canonical[tuple(entry[0] for entry in joined)] = equalities
            survivors[noncanonical] += 1
            return
        v = order[depth]
        for tree_type in group:
            if any(tree_type[1][v][w] != joined[w][1][w][v] for w in order[:depth]):
                continue
            joined[v] = tree_type
            next_rows = list(equalities)
            rejected = False
            for i, j, a, b, c, d in events[depth]:
                if any(joined[u][0] >> k & 1 for u, k in ((a, j), (b, j), (c, i), (d, i))):
                    continue
                row = row_of(joined[a][1][a][c], joined[b][1][b][d],
                             joined[a][1][a][d], joined[b][1][b][c])
                if any(row):
                    if min(row) >= 0 or max(row) <= 0:
                        rejected = True
                        break
                    next_rows.append(row)
            if not rejected:
                extend(group, depth + 1, next_rows)

    for group in groups.values():
        extend(group, 0, [])
    assert survivors == {0: 1, 5: 12, 10: 6}
    assert len(canonical) == 1
    print(f"Independent parity-class search: {dict(sorted(survivors.items()))}; all 18 noncanonical profiles force some segment length to be zero.")


if __name__ == "__main__":
    enumerate_profiles()
