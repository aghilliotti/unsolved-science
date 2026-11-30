"""Exact graded Betti table recognition over algebraically closed fields.

Input lists generator degrees in each homological position, counting
repetitions. Example: `python decide.py 2 '[[0],[1,1],[2]]'`.
"""

import argparse
from functools import cache
from itertools import combinations
import json

from sympy import Matrix, Poly, QQ, Symbol, expand, groebner, prod


@cache
def powers(variables, degree):
    """Exponent tuples of the monomial basis in one homogeneous degree."""
    if degree < 0:
        return ()
    if variables == 0:
        return ((),) if degree == 0 else ()
    return tuple(
        (first, *tail)
        for first in range(degree + 1)
        for tail in powers(variables - 1, degree - first)
    )


def monomial(variables, exponents):
    return prod(variable**exponent for variable, exponent in zip(variables, exponents))


def table_ranks(columns, nvars):
    """Return the differential ranks forced by exactness over the fraction field."""
    if nvars < 0:
        raise ValueError("variable count must be nonnegative")
    columns = list(columns)
    while columns and not columns[-1]:
        columns.pop()
    if len(columns) > nvars + 1:
        return None
    ranks = [0] * len(columns)
    next_rank = 0
    for i in range(len(columns) - 1, 0, -1):
        ranks[i] = len(columns[i]) - next_rank
        if not 0 <= ranks[i] <= min(len(columns[i]), len(columns[i - 1])):
            return None
        next_rank = ranks[i]
    return columns, ranks


def degree_matrix(variables, minors, degree):
    """Columns are the degree-compatible monomial multiples of the minors."""
    row_index = {exponents: i for i, exponents in enumerate(powers(len(variables), degree))}
    columns = []
    for size, minor in minors:
        terms = Poly(minor, *variables).terms()
        for shift in powers(len(variables), degree - size):
            column = {}
            for exponents, coefficient in terms:
                shifted = tuple(a + b for a, b in zip(shift, exponents))
                column[row_index[shifted]] = coefficient
            columns.append(column)
    return len(row_index), columns


def presentation(nvars, table):
    """Construct equations defining exactly the realizable tables.

    Return None on an immediate integer/rank obstruction. Otherwise return
    (equations, coefficient_symbols, rank_tests).
    """
    data = table_ranks(table, nvars)
    if data is None:
        return None
    table, ranks = data
    if len(table) <= 1:
        return [], [], []
    variables = tuple(Symbol(f"x{j}") for j in range(nvars))
    parameters = []

    def parameter():
        symbol = Symbol(f"z{len(parameters)}")
        parameters.append(symbol)
        return symbol

    def generic_entry(degree):
        if degree <= 0:
            return 0
        return sum(parameter() * monomial(variables, e) for e in powers(nvars, degree))

    differentials = [
        Matrix(len(target), len(source), lambda row, col: generic_entry(source[col] - target[row]))
        for target, source in zip(table, table[1:])
    ]
    equations = []
    rank_tests = []
    for left, right in zip(differentials, differentials[1:]):
        for entry in left * right:
            if entry:
                equations.extend(Poly(entry, *variables).coeffs())

    for i, (matrix, rank) in enumerate(zip(differentials, ranks[1:]), start=1):
        if rank == 0:
            continue
        remaining = variables[:i]
        restriction = matrix.subs(dict.fromkeys(variables[i:], 0))
        minors = []
        for rows in combinations(range(matrix.rows), rank):
            for columns in combinations(range(matrix.cols), rank):
                minor = expand(restriction.extract(rows, columns).det())
                if minor:
                    degree = sum(table[i][j] for j in columns) - sum(table[i - 1][j] for j in rows)
                    minors.append((degree, minor))
        if not minors:
            return None
        cutoff = i * (max(degree for degree, _ in minors) - 1) + 1
        rows, columns = degree_matrix(remaining, minors, cutoff)
        if len(columns) < rows or set().union(*columns) != set(range(rows)):
            return None
        rank_tests.append((rows, columns))
    return equations, parameters, rank_tests


def maximal_minors(rows, columns):
    for selection in combinations(columns, rows):
        determinant = expand(Matrix(rows, rows, lambda r, c: selection[c].get(r, 0)).det())
        if determinant:
            yield determinant


def proper(equations, parameters, characteristic):
    if not equations:
        return True
    if not parameters:
        return all(eq % characteristic == 0 if characteristic else eq == 0 for eq in equations)
    options = {"modulus": characteristic} if characteristic else {"domain": QQ}
    basis = groebner(equations, *parameters, order="grevlex", **options)
    return not any(polynomial.total_degree() == 0 for polynomial in basis.polys)


def realizable(nvars, table, characteristic=0):
    """Decide over an algebraically closed field of characteristic 0 or p."""
    data = presentation(nvars, table)
    if data is None:
        return False
    equations, parameters, rank_tests = data

    def search(index, equations, parameters):
        if index == len(rank_tests):
            return proper(equations, parameters, characteristic)
        rows, columns = rank_tests[index]
        inverse = Symbol(f"t{index}")
        for determinant in maximal_minors(rows, columns):
            if search(index + 1, [*equations, inverse * determinant - 1], [*parameters, inverse]):
                return True
        return False

    return search(0, equations, parameters)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("nvars", type=int)
    parser.add_argument("table", type=json.loads)
    parser.add_argument("--characteristic", type=int, default=0, help="0 or a prime")
    args = parser.parse_args()
    table = args.table
    if not isinstance(table, list) or any(
        not isinstance(column, list) or any(type(degree) is not int for degree in column)
        for column in table
    ):
        parser.error("table must be a JSON list of homological degree lists of integers")
    if args.characteristic:
        from sympy import isprime

        if not isprime(args.characteristic):
            parser.error("characteristic must be zero or prime")
    print("realizable" if realizable(args.nvars, table, args.characteristic) else "not realizable")


if __name__ == "__main__":
    main()
