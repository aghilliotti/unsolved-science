from functools import reduce
from math import comb, gcd
import argparse
import json

from sympy import Poly, Symbol
from verify import transition, row_times


def row_cofactors(rows):
    """Return signed cofactors of a (d+1)-by-d matrix."""
    matrix = [list(r) for r in zip(*rows)]
    d = len(matrix)
    denominator = 1
    sign = 1
    for col in range(d):
        pivot_row = next((j for j in range(col, d) if matrix[j][col]), None)
        if pivot_row is None:
            return row_cofactors_per_minor(rows)
        if col != pivot_row:
            sign = -sign
            matrix[col], matrix[pivot_row] = matrix[pivot_row], matrix[col]
        pivot = matrix[col][col]
        for j in range(col + 1, d):
            m = matrix[j][col]
            for k in range(col + 1, d + 1):
                value = pivot * matrix[j][k] - m * matrix[col][k]
                matrix[j][k] = value // denominator
            matrix[j][col] = 0
        denominator = pivot
    solution = [0] * d + [sign * denominator]
    for col in range(d - 1, -1, -1):
        total = sum(matrix[col][j] * solution[j] for j in range(col + 1, d + 1))
        solution[col] = -total // matrix[col][col]
    return solution


def row_cofactors_per_minor(rows):
    from sympy import Matrix
    d = len(rows) - 1
    return [(-1)**(d + j) * int(Matrix(rows[:j] + rows[j+1:]).det(method='bareiss')) for j in range(d + 1)]


def eval_cofactors(d, n):
    systems = [transition(d, n + k) for k in range(d)]
    matrix_rows = [(1,) + (0,) * (d - 1)]
    for k in range(1, d + 1):
        row = matrix_rows[0]
        for matrix, _ in reversed(systems[:k]):
            row = row_times(row, matrix)
        matrix_rows.append(row)
    return row_cofactors(matrix_rows)


def interpolate(values):
    """Return the primitive integer polynomial through values (up to common scale), at n=1,2,..."""
    # The divided differences are integers because the evaluation polynomial is in Z[n].
    diff = list(values)
    coefficients = []
    fact = 1
    for order in range(len(values)):
        c, r = divmod(diff[0], fact)
        assert r == 0
        coefficients.append(c)
        diff = [b - a for a, b in zip(diff, diff[1:])]
        fact *= order + 1
    result = [coefficients[-1]]
    for i in range(len(coefficients) - 2, -1, -1):
        result = [coefficients[i] - (i + 1) * result[0],
                  *(a - (i + 1) * b for a, b in zip(result, result[1:])), result[-1]]
    return result


def reconstruct(d):
    n = Symbol('n')
    bound = d*d*(d + 1)//2
    evaluations = []
    for x in range(1, bound + 2):
        evaluations.append(eval_cofactors(d, x))
        if x % 100 == 0:
            print(f"d={d} cofactor samples: {x}/{bound + 1}", flush=True)
    coefficients = []
    factor = Poly(1, n, domain='ZZ')
    scale = transition(d, 0)[1]
    # Each observed row q_k is the state numerator, so undo its time-dependent denominator.
    for i, values in enumerate(zip(*evaluations)):
        if i > 0:
            factor *= Poly.from_list([scale * comb(d, j) * i**j for j in range(d+1)], n, domain='ZZ')
        p = Poly.from_list(interpolate(values[:bound - d*i + 1])[::-1], n, domain='ZZ')
        coefficients.append(p * factor)
        print(f"coefficient {i} reconstructed (degree {coefficients[-1].degree()})", flush=True)
    scalar = gcd(*(int(p.content()) for p in coefficients))
    coefficients = [p.exquo_ground(scalar) for p in coefficients]
    removed = []
    for i in range(d + 1):
        f = Poly(n + i, n, domain='ZZ')
        e = 0
        while all(p.eval(-i) == 0 for p in coefficients):
            coefficients = [p.exquo(f) for p in coefficients]
            e += 1
        removed.append(e)
    print('common multiplicities at 0 through -d:', removed, flush=True)
    common = reduce(lambda a, b: a.gcd(b), coefficients)
    coefficients = [p.exquo(common) for p in coefficients]
    print(f"remaining common degree {common.degree()}, final maximum {max(p.degree() for p in coefficients)}", flush=True)
    if coefficients[-1].LC() < 0:
        coefficients = [-p for p in coefficients]
    return [list(map(int, reversed(p.all_coeffs()))) for p in coefficients]


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('dimensions', nargs='+', type=int)
    options = parser.parse_args()
    for d in options.dimensions:
        data = reconstruct(d)
        with open(f'rook-{d}.json', 'w') as stream:
            json.dump(data, stream)
