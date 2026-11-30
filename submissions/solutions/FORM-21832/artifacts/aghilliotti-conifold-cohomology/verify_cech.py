"""Direct two-chart rational Čech computation for the four witnesses."""

from fractions import Fraction


def multiply(left, right):
    product = {}
    for (z, u, v), a in left.items():
        for (w, x, y), b in right.items():
            if u + x + v + y <= 2:
                monomial = (z + w, u + x, v + y)
                product[monomial] = product.get(monomial, 0) + a * b
    return {monomial: coefficient for monomial, coefficient in product.items() if coefficient}


def negate(polynomial):
    return {monomial: -val for monomial, val in polynomial.items()}


def rational_rank(columns):
    echelon = {}
    for raw_column in columns:
        column = {key: Fraction(value) for key, value in raw_column.items()}
        while column:
            pivot = min(column)
            scale = column[pivot]
            if pivot not in echelon:
                echelon[pivot] = {key: value / scale for key, value in column.items()}
                break
            for key, value in echelon[pivot].items():
                updated = column.get(key, 0) - scale * value
                if updated:
                    column[key] = updated
                else:
                    column.pop(key, None)
    return len(echelon)


def endomorphism_height(p, cutoff):
    if cutoff < 4:
        raise ValueError("Use a cutoff below every possible split Čech gap")

    one = {(0, 0, 0): 1}
    zero = {}
    # Entries in order upper diagonal, upper right, lower left, lower diagonal.
    p_squared = multiply(p, p)
    conjugated_units = (
        (one, negate(p), zero, zero),
        (zero, one, zero, zero),
        (p, negate(p_squared), one, negate(p)),
        (zero, p, zero, one),
    )
    fiber_monomials = [(u, v) for u in range(3) for v in range(3 - u)]
    split_frame_shifts = (0, -4, 4, 0)
    columns = []
    for d, conjugate in zip(split_frame_shifts, conjugated_units, strict=True):
        for u, v in fiber_monomials:
            for z in range(-cutoff, d + u + v + 1):
                baseline = {(z, u, v): 1}
                columns.append({
                    (entry, *monomial): coefficient
                    for entry, polynomial in enumerate(conjugate)
                    for monomial, coefficient in multiply(baseline, polynomial).items()
                    if -cutoff <= monomial[0] < 0
                })
    # Nonnegative exponents are removed by the U chart. Exponents below the
    # cutoff have every split matrix unit as a V column, and nondiagonal
    # changes from p only lower the exponent and raise the fiber degree.
    return 4 * len(fiber_monomials) * cutoff - rational_rank(columns)


def main():
    examples = (
        ("split", {}, 10),
        ("quadratic", {(-1, 2, 0): 1}, 9),
        ("rank-one linear", {(-1, 1, 0): 1}, 7),
        ("rank-two linear", {(-2, 1, 0): 1, (-1, 0, 1): 1}, 6),
        ("rank-one linear with quadratic terms",
         {(-2, 1, 0): 2, (-2, 0, 1): -4, (-1, 1, 0): 1, (-1, 0, 1): -2,
          (-1, 2, 0): 5, (-1, 0, 2): 3}, 7),
    )
    for name, p, expected in examples:
        actual = [endomorphism_height(p, cutoff) for cutoff in (4, 8)]
        assert actual == [expected, expected], (name, actual, expected)
        print(f"{name}: h^1={expected}")


if __name__ == "__main__":
    main()
