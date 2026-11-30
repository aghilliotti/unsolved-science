"""Verify the rook-diagonal recurrence certificates with integer arithmetic."""

import argparse
from fractions import Fraction
from functools import cache
import json
from math import comb, factorial, gcd
from pathlib import Path


DEGREES = {d: degree for d, degree in enumerate([9, 18, 31, 50, 75, 108, 149, 200, 261], start=4)}


@cache
def transition(d, n):
    """Multiply the moment state by this matrix, then divide by the denominator."""
    indices = [0, *range(2, d + 1)]
    scale = factorial(d + 1)
    zero = [0] * d
    initial_level = [[int(index == j) * d for index in indices] for j in range(d + 1)]
    initial_level[1] = [1, *zero[1:]]
    levels = [initial_level]
    for k in range(d):
        previous = levels[-1]
        current = [zero] * (d + 2)
        for j in range(d, -1, -1):
            raw = [(d - j) * higher + scale * ((k + 1) * same + j * n * lower)
                   for higher, same, lower in zip(current[j + 1], previous[j], previous[j - 1])]
            current[j] = [value // (j + 1) for value in raw]
            assert all(value % (j + 1) == 0 for value in raw)
        levels.append(current[:d + 1])
    matrix = []
    powers_n = [n**k for k in range(d + 1)]
    powers_scale = [scale**k for k in range(d + 1)]
    for j in indices:
        result = [0] * d
        for a in range(d - j + 1):
            for b in range(j + 1):
                factor = comb(d - j, a) * comb(j, b) * (n + 1)**j
                for k in range(d - j - a + 1):
                    scalar = factor * comb(d - j - a, k) * powers_n[d - j - a - k] * powers_scale[d - a - k]
                    result = [s + scalar * m for s, m in zip(result, levels[a + k][a + b])]
        matrix.append(tuple(result))
    return tuple(matrix), d * scale**d * (n + 1)**d


def row_times(row, matrix):
    return [sum(x * y for x, y in zip(row, col)) for col in zip(*matrix)]


def evaluate(poly, x):
    result = 0
    for c in reversed(poly):
        result = result * x + c
    return result


def diagonal(d, n):
    if n == 0:
        return 1
    row = [Fraction(comb(n - 1, j - 1), factorial(j)) for j in range(1, n + 1)]
    power = [Fraction(1)]
    for _ in range(d):
        product = [Fraction(0)] * (len(row) + len(power) - 1)
        for i, a in enumerate(power):
            for j, b in enumerate(row):
                product[i + j] += a * b
        power = product
    result = sum(a * factorial(i + d) for i, a in enumerate(power))
    assert result.denominator == 1
    return result.numerator


def verify(d, polynomials):
    order = len(polynomials) - 1
    degree = max(len(poly) - 1 for poly in polynomials)
    bound = degree + d * order
    for n in range(1, bound + 2):
        row = [evaluate(polynomials[-1], n), *([0] * (d - 1))]
        scalar = 1
        for k in range(order - 1, -1, -1):
            matrix, denominator = transition(d, n + k)
            row = row_times(row, matrix)
            scalar *= denominator
            row[0] += scalar * evaluate(polynomials[k], n)
        assert not any(row), (d, n, row)
    assert not sum(poly[0] * diagonal(d, k) for k, poly in enumerate(polynomials)), (d, 0)
    print(f"d={d:2} order={order:2} degree={degree:3} polynomial rows tested at {bound + 1} points, plus n=0", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("dimensions", nargs="*", type=int, default=list(DEGREES))
    args = parser.parse_args()
    for d in args.dimensions:
        if d not in DEGREES:
            parser.error("dimensions must be in 4..12")
        path = Path(__file__).with_name(f"rook-{d}.json")
        polynomials = json.loads(path.read_text())
        assert len(polynomials) == d + 1
        assert max(len(poly) - 1 for poly in polynomials) == DEGREES[d]
        assert all(poly[-1] for poly in polynomials)
        assert polynomials[-1][-1] > 0
        assert gcd(*(coefficient for poly in polynomials for coefficient in poly)) == 1
        verify(d, polynomials)
        transition.cache_clear()
