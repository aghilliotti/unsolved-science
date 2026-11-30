#!/usr/bin/env python3
"""Compare the solver against exhaustive matchings and unordered pairings."""

from functools import cache
from itertools import combinations
from random import Random

from solve import graph_from_edges, solve


def brute(adjacency):
    @cache
    def matchings(vertices):
        if not vertices:
            return ((),)
        vertex = min(vertices)
        residual = vertices - {vertex}
        candidates = list(matchings(residual))
        for neighbor in adjacency[vertex] & residual:
            candidates.extend(
                ((vertex, neighbor), *child)
                for child in matchings(residual - {neighbor})
            )
        largest = max(map(len, candidates))
        return tuple(matching for matching in candidates if len(matching) == largest)

    def signatures(matching):
        matched = {endpoint for edge in matching for endpoint in edge}
        profiles = {}
        for vertex in adjacency.keys() - matched:
            free = set()
            for left, right in matching:
                if left in adjacency[vertex] and right not in adjacency[vertex]:
                    free.add(left)
                if right in adjacency[vertex] and left not in adjacency[vertex]:
                    free.add(right)
            profiles[vertex] = free
        return profiles

    def optimal_pair_count(profiles):
        @cache
        def pack(vertices):
            if not vertices:
                return 0
            first = min(vertices)
            rest = vertices - {first}
            return max(
                [pack(rest)]
                + [
                    1 + pack(rest - {other})
                    for other in rest
                    if profiles[first] != profiles[other]
                ]
            )
        return pack(frozenset(profiles))

    all_maximum = matchings(frozenset(adjacency))
    values = {optimal_pair_count(signatures(matching)) for matching in all_maximum}
    return len(all_maximum[0]), values, signatures


def check(adjacency):
    cardinality, values, signatures = brute(adjacency)
    result, matching, pairs = solve(adjacency)
    assert result == max(values)
    assert len(matching) == cardinality
    assert all(right in adjacency[left] for left, right in matching)
    assert len({vertex for edge in matching for vertex in edge}) == 2 * len(matching)
    assert len(pairs) == result
    assert len({vertex for pair in pairs for vertex in pair}) == 2 * result
    profiles = signatures(matching)
    assert all(profiles[left] != profiles[right] for left, right in pairs)
    return values


def main():
    census_count = 0
    varying = 0
    for order in range(7):
        all_edges = tuple(combinations(range(order), 2))
        for mask in range(1 << len(all_edges)):
            edges = [edge for j, edge in enumerate(all_edges) if mask >> j & 1]
            values = check(graph_from_edges(order, edges))
            census_count += 1
            varying += len(values) > 1
    print(f"Exhaustive labeled graphs of order 0–6: {census_count} passed, {varying} vary across maximum matchings.")
    assert census_count == 33868
    assert varying > 0

    rng = Random(43921)
    for order in range(7, 13):
        all_edges = tuple(combinations(range(order), 2))
        for i in range(40):
            density = i % 10
            edges = [edge for edge in all_edges if rng.randrange(10) < density]
            check(graph_from_edges(order, edges))
    print("240 fixed-seed graphs of orders 7–12 passed.")

    examples = [
        # An untight factor-critical C5, three isolates.
        (8, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)], {1}),
        # A single separator with neighbors in one strict subset of each triangle.
        (9, [(0, 1), (1, 2), (2, 0), (3, 4), (4, 5), (5, 3),
             (6, 0), (6, 3), (6, 7)], {0, 1}),
    ]
    for order, edges, values in examples:
        assert check(graph_from_edges(order, edges)) == values
    print("The private-profile and variable exposed-vertex examples passed.")


if __name__ == "__main__":
    main()
