#!/usr/bin/env python3
"""Reproduce twelve nonisomorphic geodetic Petersen subdivisions of diameter 8."""
from collections import Counter, deque
from itertools import combinations, permutations

VERTICES = tuple(frozenset(pair) for pair in combinations(range(5), 2))
EDGES = tuple((u, v) for u, v in combinations(range(10), 2)
              if VERTICES[u].isdisjoint(VERTICES[v]))
EDGE_INDEX = {edge: i for i, edge in enumerate(EDGES)}
MATCHINGS = tuple(indices for indices in combinations(range(15), 5)
                  if len({v for i in indices for v in EDGES[i]}) == 10)


def core_permutations():
    for permutation in permutations(range(5)):
        vertex_map = {
            i: VERTICES.index(frozenset(permutation[x] for x in vertex))
            for i, vertex in enumerate(VERTICES)
        }
        yield tuple(EDGE_INDEX[tuple(sorted((vertex_map[u], vertex_map[v])))] for u, v in EDGES)


def compositions(total, parts):
    if parts == 1:
        yield (total,)
        return
    for first in range(total + 1):
        for tail in compositions(total - first, parts - 1):
            yield (first, *tail)


def lengths_at(parameters):
    return tuple(1 + sum(x for x, matching in zip(parameters, MATCHINGS) if i in matching)
                 for i in range(15))


def subdivide(lengths):
    neighbors = [[] for _ in VERTICES]
    for (u, v), length in zip(EDGES, lengths):
        for _ in range(length - 1):
            new_vertex = len(neighbors)
            neighbors.append([u])
            neighbors[u].append(new_vertex)
            u = new_vertex
        neighbors[u].append(v)
        neighbors[v].append(u)
    return neighbors


def verify_geodetic_diameter(adjacency):
    diameter = 0
    for root in range(len(adjacency)):
        distance = [-1] * len(adjacency)
        ways = [0] * len(adjacency)
        queue = deque([root])
        distance[root] = 0
        ways[root] = 1
        while queue:
            u = queue.popleft()
            for v in adjacency[u]:
                if distance[v] == -1:
                    distance[v] = distance[u] + 1
                    queue.append(v)
                if distance[v] == distance[u] + 1:
                    ways[v] += ways[u]
        if set(ways) != {1}:
            raise AssertionError("Disconnected graph or shortest-path tie")
        diameter = max(diameter, max(distance))
    return diameter


def partition_count(total, parts, minimum=1):
    if parts == 0:
        return int(total == 0)
    return sum(partition_count(total - value, parts - 1, value)
               for value in range(minimum, total // parts + 1))


def main():
    assert len(EDGES) == 15 and len(MATCHINGS) == 6
    core_maps = tuple(core_permutations())
    assert len(set(core_maps)) == 120
    labeled = set()
    types = {}
    for vector in compositions(6, 6):
        lengths = lengths_at(vector)
        labeled.add(lengths)
        assert verify_geodetic_diameter(subdivide(lengths)) == 8
        key = min(tuple(lengths[i] for i in p) for p in core_maps)
        types.setdefault(key, vector)
    assert len(labeled) == 462
    assert len(types) == 12
    assert partition_count(12, 6) == 11

    # The multiset of the three segment lengths at each degree-three
    # vertex already distinguishes the twelve graph representatives.
    signatures = {
        tuple(sorted(tuple(sorted(lengths[i] for i, edge in enumerate(EDGES) if v in edge))
                     for v in range(10)))
        for lengths in types
    }
    assert len(signatures) == 12

    pattern_count = Counter(tuple(sorted(v)) for v in types.values())
    assert pattern_count[(0, 0, 1, 1, 2, 2)] == 2
    assert sum(v > 1 for v in pattern_count.values()) == 1
    for lengths, vector in sorted(types.items(), key=lambda item: item[1]):
        print(f"{vector}: {lengths}")
    print("462 checked diameter-8 assignments, giving 12 nonisomorphic graphs.")
    print("The conjectured unlabeled count is p_6(12) = 11.")


if __name__ == "__main__":
    main()
