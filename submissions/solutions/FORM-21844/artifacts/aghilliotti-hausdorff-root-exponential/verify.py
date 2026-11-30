"""Check finite identities in the singular-value proof with exact fractions."""

from fractions import Fraction
from math import ceil, isqrt, prod


def determinant(matrix):
    rows = [row.copy() for row in matrix]
    value = Fraction(1)
    for column, row in enumerate(rows):
        pivot = row[column]
        assert pivot
        value *= pivot
        for next_row in rows[column + 1 :]:
            ratio = next_row[column] / pivot
            for offset in range(column + 1, len(rows)):
                next_row[offset] -= ratio * row[offset]
    return value


def check_cauchy(size):
    m = isqrt(size - 1) + 1
    ratio = Fraction(m + 1, m)
    indices = [ceil(8 * m * ratio**k) for k in range(1, size + 1)]
    assert len(set(indices)) == size
    nodes = [Fraction(j) + Fraction(1, 2) for j in indices]
    matrix = [[2 * u / (u + v) for v in nodes] for u in nodes]
    # This rational matrix is diagonally similar to the symmetric Cauchy matrix.
    actual = determinant(matrix)
    expected = prod(
        ((u - v) / (u + v)) ** 2
        for i, u in enumerate(nodes)
        for v in nodes[:i]
    )
    assert actual == expected
    for i, u in enumerate(nodes):
        minor = [row[:i] + row[i + 1 :] for k, row in enumerate(matrix) if k != i]
        expected_inverse = prod(((u + v) / (u - v)) ** 2 for k, v in enumerate(nodes) if k != i)
        assert determinant(minor) / actual == expected_inverse


def main():
    for size in range(1, 15):
        check_cauchy(size)
    for j in range(1, 25):
        for power in range(12):
            original = Fraction(1, (power + 1) * (power + j + 1))
            weighted = (Fraction(1, power + 1) - Fraction(1, power + j + 1)) / j
            assert original == weighted
    for exponent in range(10):
        start = 1 << exponent
        center = Fraction(3 * start, 2)
        for j in range(start, 2 * start):
            assert 2 * abs(j - center) / (2 * center + 1) <= Fraction(1, 3)
    print('Exact identities passed: 14 Cauchy determinants, 105 inverse diagonals, 288 moment rows, and 1,023 row ratios.')


if __name__ == '__main__':
    main()
