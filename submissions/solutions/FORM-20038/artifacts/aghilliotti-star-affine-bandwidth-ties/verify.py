"""Exact exhaustive checks for the source's large-load StarAffine tie-break."""
from fractions import Fraction as Q
from itertools import combinations, permutations
from math import prod
from random import Random


def square_solve(rows, size):
    matrix = [list(row) for row in rows]
    for col in range(size):
        pivot = next((i for i in range(col, size) if matrix[i][col]), None)
        if pivot is None:
            return None
        matrix[col], matrix[pivot] = matrix[pivot], matrix[col]
        scale = matrix[col][col]
        matrix[col] = [value / scale for value in matrix[col]]
        for i in range(size):
            if i != col and matrix[i][col]:
                scale = matrix[i][col]
                matrix[i] = [a - scale * b for a, b in zip(matrix[i], matrix[col])]
    return [row[-1] for row in matrix]


def exact_capacity(order, workers, deadline):
    size = len(order)
    if not size:
        return Q(0)
    inequalities = []
    communication_startups = Q(0)
    for i, index in enumerate(order):
        g, w, G, W = workers[index]
        communication_startups += G
        inequalities.append(
            tuple(workers[order[j]][0] if j < i else g + w if j == i else Q(0)
                  for j in range(size))
            + (deadline - communication_startups - W,)
        )
        inequalities.append(tuple(Q(-int(j == i)) for j in range(size)) + (Q(0),))
    values = []
    for active in combinations(inequalities, size):
        point = square_solve(active, size)
        if point is None:
            continue
        if all(sum(a * x for a, x in zip(row, point)) <= row[-1] for row in inequalities):
            values.append(sum(point))
    return max(values, default=None)


def greedy(order, workers, deadline):
    total = Q(0)
    for index in order:
        g, w, G, W = workers[index]
        chunk = (deadline - G - W) / (g + w)
        assert chunk > 0
        deadline -= G + g * chunk
        total += chunk
    return total


def cutoff(workers):
    latency = sum(G + W for g, w, G, W in workers)
    rho = prod(w / (g + w) for g, w, G, W in workers)
    c_min = min(1 / (g + w) for g, w, G, W in workers)
    bandwidths = sorted({g for g, w, G, W in workers})
    min_gap = min((b - a for a, b in zip(bandwidths, bandwidths[1:])), default=None)
    delta = rho * (min(c_min, c_min ** 2 * min_gap) if min_gap is not None else c_min)
    rate = Q(0)
    prefix = Q(1)
    for g, w, G, W in sorted(workers):
        rate += prefix / (g + w)
        prefix *= w / (g + w)
    full = (sum(G for g, w, G, W in workers) + max(G + W for g, w, G, W in workers)) / rho
    return max(latency, full, rate * latency / delta)


def keys(workers):
    return [(g, -(W - w * G / g)) for g, w, G, W in workers]


def check(workers, deadline):
    ordering_keys = keys(workers)
    size = len(workers)
    full_sorted = sorted(range(size), key=ordering_keys.__getitem__)
    optimum = greedy(full_sorted, workers, deadline)
    tested = 0
    for count in range(size + 1):
        for order in permutations(range(size), count):
            value = exact_capacity(order, workers, deadline)
            assert value is not None
            key_order = [ordering_keys[i] for i in order]
            assert (value == optimum) == (count == size and key_order == sorted(key_order))
            assert value <= optimum
            tested += 1
    return tested


def main():
    sample = [(Q(1), Q(1), Q(1), Q(3)), (Q(1), Q(1), Q(2), Q(1))]
    assert exact_capacity((0, 1), sample, Q(20)) == 12
    assert exact_capacity((1, 0), sample, Q(20)) == Q(45, 4)
    assert exact_capacity((1, 0), sample, Q(21)) == 12
    assert exact_capacity((0,), sample, Q(28)) == exact_capacity((1,), sample, Q(27)) == 12

    for M in (Q(5), Q(20), Q(100)):
        fast = [(Q(1), M, Q(1), Q(1)), (Q(1), M, Q(2), Q(1))]
        deadline = cutoff(fast) + 1
        good, bad = exact_capacity((0, 1), fast, deadline), exact_capacity((1, 0), fast, deadline)
        assert good - bad == M / (M + 1) ** 2
        assert exact_capacity((1, 0), fast, deadline + M / (2 * M + 1)) == good

    generator = Random(20038)
    tested = check(sample, cutoff(sample) + 1)
    for i in range(15):
        size = i % 3 + 2
        workers = []
        for j in range(size):
            g = 1 if i % 3 == 0 else j % 2 + 1 if i % 3 == 1 else j + 1
            w = generator.randrange(1, 6)
            G = generator.randrange(0, 9)
            W = generator.randrange(0, 9)
            workers.append(tuple(map(Q, (g, w, G, W))))
        if i == 0:  # identical tie scores, distinct latency choices
            workers = [(Q(1), Q(1), Q(3), Q(4)), (Q(1), Q(1), Q(5), Q(6))]
        tested += check(workers, cutoff(workers) + 1)
    print(f"Verified the exact two-worker instance and {tested} active-worker orders by rational LP vertices.")


if __name__ == "__main__":
    main()
