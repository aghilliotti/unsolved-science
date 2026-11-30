#!/usr/bin/env python3
"""Exact moments of the number of parking functions on a rooted Cayley tree."""

import argparse
from collections import Counter
from fractions import Fraction
from heapq import heapify, heappop, heappush
from itertools import product
from math import comb, prod


def vectors(bounds):
    return product(*(range(bound + 1) for bound in bounds))


def tree_and_forest_tables(limit, moment):
    zero = (0,) * moment
    forests = [{zero: 1}]
    trees = [{}]
    for n in range(1, limit + 1):
        tree, forest = {}, {}
        for exterior in vectors((limit - n,) * moment):
            car_counts = tuple(n + value for value in exterior)
            child_bounds = tuple(value + 1 for value in exterior)
            value = 0
            for child_flow in vectors(child_bounds):
                position_choices = prod(
                    comb(cars, bound - flow)
                    for cars, bound, flow in zip(car_counts, child_bounds, child_flow)
                )
                value += forests[n - 1].get(child_flow, 0) * position_choices
            tree[exterior] = n * value
        trees.append(tree)

        for exterior in vectors((limit - n,) * moment):
            car_counts = tuple(n + value for value in exterior)
            value = 0
            for component in range(1, n + 1):
                labels = comb(n - 1, component - 1)
                for component_flow in vectors(exterior):
                    rest_flow = tuple(r - u for r, u in zip(exterior, component_flow))
                    interleavings = prod(
                        comb(cars, component + flow)
                        for cars, flow in zip(car_counts, component_flow)
                    )
                    value += (
                        labels * interleavings
                        * trees[component][component_flow]
                        * forests[n - component].get(rest_flow, 0)
                    )
            forest[exterior] = value
        forests.append(forest)
    return trees, forests


def tree_totals(limit, moment):
    trees, _ = tree_and_forest_tables(limit, moment)
    return [tree[(0,) * moment] for tree in trees[1:]]


def mapping_totals(limit, moment):
    _, forests = tree_and_forest_tables(limit, moment)
    decorations = [{}]
    zero = (0,) * moment
    for n in range(1, limit + 1):
        decoration = Counter()
        for child_flow, count in forests[n - 1].items():
            forest_cars = tuple(n - 1 + r for r in child_flow)
            for root_cars in vectors(tuple(limit - m for m in forest_cars)):
                arrivals = tuple(m + c for m, c in zip(forest_cars, root_cars))
                choices = prod(comb(m, c) for m, c in zip(arrivals, root_cars))
                decoration[arrivals] += n * count * choices
        decorations.append(decoration)

    sequences = [{zero: 1}, *({} for _ in range(limit))]
    connected = [0] * (limit + 1)
    for cycle_length in range(1, limit + 1):
        extended = [{} for _ in range(limit + 1)]
        for n in range(cycle_length, limit + 1):
            counts = Counter()
            for first_size in range(1, n - cycle_length + 2):
                choices = comb(n, first_size)
                for first, first_count in decorations[first_size].items():
                    for rest, rest_count in sequences[n - first_size].items():
                        arrivals = tuple(a + b for a, b in zip(first, rest))
                        if max(arrivals) > limit:
                            continue
                        interleavings = prod(comb(m, a) for m, a in zip(arrivals, first))
                        counts[arrivals] += choices * interleavings * first_count * rest_count
            extended[n] = counts
            successful, remainder = divmod(counts[(n,) * moment], cycle_length)
            assert remainder == 0
            connected[n] += successful
        sequences = extended

    totals = [1]
    for n in range(1, limit + 1):
        totals.append(sum(
            comb(n - 1, size - 1) * comb(n, size) ** moment
            * connected[size] * totals[n - size]
            for size in range(1, n + 1)
        ))
    return totals[1:]


def rooted_parents(n):
    if n == 1:
        yield [-1]
        return
    for prufer in product(range(n), repeat=n - 2):
        occurrences = Counter(prufer)
        leaves = [v for v in range(n) if not occurrences[v]]
        heapify(leaves)
        neighbours = [[] for _ in range(n)]
        for vertex in prufer:
            leaf = heappop(leaves)
            neighbours[leaf].append(vertex)
            neighbours[vertex].append(leaf)
            occurrences[vertex] -= 1
            if not occurrences[vertex]:
                heappush(leaves, vertex)
        left, right = leaves
        neighbours[left].append(right)
        neighbours[right].append(left)
        for root in range(n):
            parent = [None] * n
            parent[root] = -1
            stack = [root]
            while stack:
                vertex = stack.pop()
                for neighbour in neighbours[vertex]:
                    if parent[neighbour] is None:
                        parent[neighbour] = vertex
                        stack.append(neighbour)
            yield parent


def parked(parent, preferences):
    filled = set()
    for vertex in preferences:
        while vertex in filled:
            vertex = parent[vertex]
        if vertex == -1:
            return False
        filled.add(vertex)
    return True


def parked_in_mapping(mapping, preferences):
    filled = set()
    for vertex in preferences:
        visited = set()
        while vertex in filled and vertex not in visited:
            visited.add(vertex)
            vertex = mapping[vertex]
        if vertex in visited:
            return False
        filled.add(vertex)
    return True


def check():
    computed = {moment: tree_totals(7 if moment < 3 else 5, moment) for moment in (1, 2, 3)}
    mapped = {moment: mapping_totals(5, moment) for moment in (1, 2, 3)}
    for n in range(1, 6):
        assert mapped[1][n - 1] == n * computed[1][n - 1]
    for n in range(1, 5):
        direct = [0, 0, 0]
        parent_count = 0
        for parent in rooted_parents(n):
            count = sum(parked(parent, pref) for pref in product(range(n), repeat=n))
            for moment in (1, 2, 3):
                direct[moment - 1] += count**moment
            parent_count += 1
        assert parent_count == n ** (n - 1)
        assert direct == [computed[k][n - 1] for k in (1, 2, 3)]
        direct_mapped = [0, 0, 0]
        for mapping in product(range(n), repeat=n):
            count = sum(parked_in_mapping(mapping, pref) for pref in product(range(n), repeat=n))
            for moment in (1, 2, 3):
                direct_mapped[moment - 1] += count**moment
        assert direct_mapped == [mapped[k][n - 1] for k in (1, 2, 3)]
    assert computed[2][2] == 1968
    print("Verified the first three moments by direct parking on all rooted labeled trees and mappings through n=4.")
    print("Verified the published first-moment identity through n=5.")
    for n, total in enumerate(computed[2], start=1):
        print(f"n={n}: second raw moment = {Fraction(total, n ** (n - 1))}")
    for n, total in enumerate(mapped[2], start=1):
        print(f"n={n}: mapping second raw moment = {Fraction(total, n**n)}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("order", type=int, nargs="?")
    parser.add_argument("moment", type=int, nargs="?")
    parser.add_argument("--mappings", action="store_true", help="Use a uniformly random mapping")
    args = parser.parse_args()
    if args.order is None and args.moment is None:
        check()
    elif args.order and args.order > 0 and args.moment and args.moment > 0:
        order, moment = args.order, args.moment
        if args.mappings:
            print(Fraction(mapping_totals(order, moment)[-1], order**order))
        else:
            print(Fraction(tree_totals(order, moment)[-1], order ** (order - 1)))
    else:
        parser.error("supply a positive order and a positive moment")
