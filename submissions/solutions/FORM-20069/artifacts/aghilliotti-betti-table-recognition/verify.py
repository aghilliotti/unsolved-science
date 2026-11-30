"""Exact independent controls for the grade test and full-table examples."""

from itertools import combinations_with_replacement, product

from sympy import Matrix, Poly, QQ, groebner, prod, symbols

from decide import degree_matrix, presentation, realizable


def certify_slice(nvars, generators):
    """Compare the Macaulay cutoff with a Gröbner test for zero-dimensionality."""
    variables = symbols(f"x:{nvars}")
    polys = [Poly(generator, *variables) for generator in generators]
    cutoff = nvars * (max(poly.total_degree() for poly in polys) - 1) + 1
    rows, columns = degree_matrix(
        variables, [(poly.total_degree(), poly.as_expr()) for poly in polys], cutoff,
    )
    macaulay = Matrix(rows, len(columns), lambda row, col: columns[col].get(row, 0))
    basis = groebner(generators, *variables, domain=QQ)
    assert (macaulay.rank() == rows) == basis.is_zero_dimensional, generators


def slice_controls():
    """Use monomial and nonmonomial ideals with actual height variation."""
    count = 0
    for nvars in (1, 2, 3):
        variables = symbols(f"x:{nvars}")
        degrees = [
            prod(variables[j] for j in indices)
            for degree in (1, 2)
            for indices in combinations_with_replacement(range(nvars), degree)
        ]
        for pair in product(degrees, repeat=2):
            certify_slice(nvars, pair)
            count += 1
        # A regular sequence and a family of multiples of a common linear form.
        certify_slice(nvars, [v**2 + (variables[(j + 1) % nvars]**2 if j < nvars - 1 else 0)
                              for j, v in enumerate(variables)])
        certify_slice(nvars, [variables[0] * v for v in variables])
        count += 2
    return count


def table_controls():
    fixtures = [
        (0, [], True, "zero module"),
        (0, [[-3, 5]], True, "free module"),
        (0, [[0], [1]], False, "length exceeds variable count"),
        (1, [[0], [0]], False, "constant entries violate minimality"),
        (1, [[-2, 0], [1]], True, "S(-2) direct sum S/(x)"),
        (1, [[0], [1, 2]], False, "rank exceeds target"),
        (2, [[0], [1, 1], [2]], True, "Koszul on x,y"),
        (2, [[-3], [-2, -2], [-1]], True, "negatively shifted Koszul"),
        (2, [[0], [1, 2], [3]], True, "Koszul on x,y^2"),
        (2, [[0], [2, 2], [4]], True, "Koszul on x^2,y^2"),
        (2, [[0], [2, 2], [3]], True, "the ideal (x^2,xy)"),
        (2, [[0], [0, 1], [2]], False, "one zero first entry forces top grade failure"),
        (2, [[0], [1, 1], [3]], False, "independent linear forms give degree-two syzygy; "
                                               "dependent forms give degree-one syzygy"),
    ]
    for nvars, table, expected, reason in fixtures:
        assert realizable(nvars, table) == expected, (table, reason)
    assert presentation(2, fixtures[-1][1]) is not None
    assert presentation(2, fixtures[-2][1]) is not None
    # Quotient by the two-variable Koszul ideal is independent of characteristic.
    for prime in (2, 3, 5):
        assert realizable(2, [[0], [1, 1], [2]], prime)
        assert not realizable(2, [[0], [0, 1], [2]], prime)
    return len(fixtures) + 6


if __name__ == "__main__":
    print(f"passed {slice_controls()} homogeneous ideal slice controls", flush=True)
    print(f"passed {table_controls()} whole-table checks", flush=True)
