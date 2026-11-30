#!/usr/bin/env python3
"""Count height strata and cross-check them by integer matrix traces."""

import argparse
from collections import Counter
from itertools import product
from math import comb, prod


POPULATION = (-1, 0, 1)


def block_coefficients(n, symbols):
    """Return [z^0] through [z^n] by the weighted-block recurrence."""
    polynomials = [[1]]
    for size in range(1, n + 1):
        polynomial = [0, *polynomials[-1]]
        for k, value in symbols.items():
            if value and k <= size:
                for degree, coefficient in enumerate(polynomials[size - k]):
                    polynomial[degree] -= value * coefficient
        polynomials.append(polynomial)
    return polynomials[-1]


def envelope_height(n, first):
    """Maximum height across assignments with all symbols before first zero."""
    return max(
        1,
        max(
            sum(
                comb(n - deficit + blocks, blocks)
                * comb(deficit - first * blocks + blocks - 1, blocks - 1)
                for blocks in range(1, deficit // first + 1)
            )
            for deficit in range(first, n + 1)
        ),
    )


def cumulative_count(n, height):
    if height < 1:
        return 0
    first = max(1, n - height + 1)
    if 2 * first > n:
        return 3 ** (n - first + 1)

    # The coefficientwise majorant is attained by every effective symbol -1.
    if envelope_height(n, first) <= height:
        return 3 ** (n - first + 1)

    last_interacting = n - first
    interacting = range(first, last_interacting + 1)
    total = 0
    for assignment in product(POPULATION, repeat=len(interacting)):
        coefficients = block_coefficients(n, dict(zip(interacting, assignment)))
        if any(abs(c) > height for c in coefficients[first:]):
            continue
        total += prod(
            sum(abs(c - (degree + 1) * value) <= height for value in POPULATION)
            for degree, c in enumerate(coefficients[:first])
        )
    return total


def trace_charpoly(symbols, subdiagonal):
    """Independent Faddeev–LeVerrier computation from the actual matrix."""
    n = len(symbols)
    matrix = [
        [symbols[j - i] if j >= i else subdiagonal if j == i - 1 else 0 for j in range(n)]
        for i in range(n)
    ]
    previous = [[int(i == j) for j in range(n)] for i in range(n)]
    coefficients = [1]
    for k in range(1, n + 1):
        current = [
            [sum(matrix[i][l] * previous[l][j] for l in range(n)) for j in range(n)]
            for i in range(n)
        ]
        coefficient, remainder = divmod(-sum(current[i][i] for i in range(n)), k)
        assert remainder == 0
        coefficients.append(coefficient)
        for i in range(n):
            current[i][i] += coefficient
        previous = current
    return list(reversed(coefficients))


def verify(max_order):
    published = {
        4: {1: 3, 2: 6, 3: 18, 4: 18, 6: 18, 9: 6, 10: 6, 12: 6},
    }
    checked = 0
    for n in range(1, max_order + 1):
        for sign in (-1, 1):
            exact = Counter()
            envelopes = [1] * (n + 1)
            for symbols in product(POPULATION, repeat=n):
                from_matrix = trace_charpoly(symbols, sign)
                effective = {k: sign ** (k - 1) * value for k, value in enumerate(symbols, 1)}
                assert from_matrix == block_coefficients(n, effective)
                height = max(map(abs, from_matrix))
                exact[height] += 1
                first = next((k for k, value in effective.items() if value), n)
                for k in range(1, first + 1):
                    envelopes[k] = max(envelopes[k], height)
                checked += 1
            if n in published:
                assert exact == published[n]
            prefix = 0
            for height in range(max(exact) + 2):
                prefix += exact[height]
                assert cumulative_count(n, height) == prefix, (n, sign, height)
            assert envelopes[1:] == [envelope_height(n, first) for first in range(1, n + 1)]
        print(f"order {n}: {len(exact)} distinct heights, total {sum(exact.values())}")
    assert cumulative_count(1000, 500) == 3 ** 500
    assert cumulative_count(1998, 1000) == 3 ** 1000
    for height in range(6, 101):
        excess = 0
        while max(m + 1 + comb(m + 2, 2) * (excess - m + 1) for m in range(excess + 1)) <= height:
            excess += 1
        threshold = 2 * height - 1 - excess
        assert envelope_height(threshold, threshold - height + 1) == height
        assert envelope_height(threshold - 1, threshold - height) > height
    print(f"verified {checked} integer matrices under both choices of subdiagonal")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("order", type=int, nargs="?")
    parser.add_argument("height", type=int, nargs="?")
    parser.add_argument("--verify-to", type=int, default=6)
    args = parser.parse_args()
    if args.order is None and args.height is None:
        verify(args.verify_to)
    elif args.order is not None and args.order >= 1 and args.height is not None:
        print(cumulative_count(args.order, args.height) - cumulative_count(args.order, args.height - 1))
    else:
        parser.error("supply a positive order and an integer height")


if __name__ == "__main__":
    main()
