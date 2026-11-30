"""Exact tests for the just-touching criterion. Requires SymPy."""
from collections import defaultdict
from itertools import combinations, product
from random import Random

from sympy import Matrix, Rational, ZZ, eye, floor
from sympy.matrices.normalforms import smith_normal_form


def generated_lattice(matrix, generators, dimension):
    """Return the rank and the index within the saturated lattice."""
    columns = list(generators)
    if not columns:
        return 0, 1
    powers = columns.copy()
    for _ in range(1, dimension):
        powers = [matrix * column for column in powers]
        columns.extend(powers)
    diagonal = smith_normal_form(Matrix.hstack(*columns), domain=ZZ)
    invariants = [abs(x) for x in diagonal.diagonal() if x]
    index = 1
    for invariant in invariants:
        index *= invariant
    return len(invariants), index


def evaluate(polynomial, matrix):
    result = matrix * 0
    identity = eye(matrix.rows)
    for coefficient in polynomial.all_coeffs():
        result = result * matrix + coefficient * identity
    return result


def just_touching(matrix, digits):
    """Apply the invariant-subspace criterion under the source hypotheses."""
    dimension = matrix.rows
    digit_vectors = list(map(Matrix, digits))
    if generated_lattice(matrix, digit_vectors, dimension) != (dimension, 1):
        return False
    factors = [factor for factor, _ in matrix.charpoly().as_poly().factor_list()[1]]
    if sum(factor.degree() for factor in factors) != dimension:
        raise ValueError("The characteristic polynomial must be square-free.")
    evaluated = [evaluate(factor, matrix) for factor in factors]
    determinants = [abs(factor.TC()) for factor in factors]
    for size in range(1, len(factors)):
        for selection in combinations(range(len(factors)), size):
            projection = eye(dimension)
            quotient_determinant = len(digits)
            subspace_dimension = 0
            for i in selection:
                projection = projection * evaluated[i]
                quotient_determinant //= determinants[i]
                subspace_dimension += factors[i].degree()
            fibers = defaultdict(list)
            for digit in digit_vectors:
                fibers[tuple(projection * digit)].append(digit)
            if len(fibers) != quotient_determinant:
                continue
            differences = [digit - fiber[0] for fiber in fibers.values() for digit in fiber[1:]]
            rank, index = generated_lattice(matrix, differences, subspace_dimension)
            assert rank == subspace_dimension
            if index > 1:
                return False
    return True


def carry_check(matrix, digits):
    """Independently decide whether all integer vectors have expansions."""
    difference_set = {tuple(a - b for a, b in zip(x, y)) for x, y in product(digits, repeat=2)}
    differences = list(map(Matrix, difference_set))
    inverse = matrix.inv()

    def norm(vector):
        return max(map(abs, vector))

    power = inverse
    inverse_powers = [eye(matrix.rows)]
    while max(sum(map(abs, row)) for row in power.tolist()) > Rational(1, 2):
        inverse_powers.append(power)
        power = power * inverse
    q = len(inverse_powers)
    scale = 1 + Rational(1, 2 * q)

    def contractive_norm(vector):
        return max(scale**i * norm(item * vector) for i, item in enumerate(inverse_powers))

    radius = max(contractive_norm(difference) for difference in differences) / (scale - 1)
    bound = int(floor(radius))
    if matrix.is_diagonal():
        ranges = []
        for index in range(matrix.rows):
            cap = max(abs(digit[index]) for digit in difference_set) // (abs(matrix[index, index]) - 1)
            ranges.append(range(-cap, cap + 1))
        states = set(product(*ranges))
    else:
        states = {
            coordinates
            for coordinates in product(range(-bound, bound + 1), repeat=matrix.rows)
            if contractive_norm(Matrix(coordinates)) <= radius
        }

    zero = (0,) * matrix.rows
    visit = [zero]
    reached = {zero}
    for current in visit:
        scaled = matrix * Matrix(current)
        for difference in differences:
            predecessor = tuple(scaled + difference)
            if predecessor in states and predecessor not in reached:
                reached.add(predecessor)
                visit.append(predecessor)
    return states == reached


def source_witness():
    matrix = Matrix.diag(3, 2)
    digits = [(x, int(x == 2) + 3 * b) for x, b in product(range(3), range(2))]
    assert {(x % 3, y % 2) for x, y in digits} == set(product(range(3), range(2)))
    assert Matrix.hstack(Matrix((1, 0)), Matrix((2, 1))).det() == 1
    assert all((y - y2) % 3 == 0 for (x, y), (x2, y2) in product(digits, repeat=2) if x == x2)
    assert not just_touching(matrix, digits)
    assert not carry_check(matrix, digits)
    return matrix, digits


def main():
    matrix, digits = source_witness()
    cases = [(matrix, digits, False)]
    shear = Matrix([[1, 2], [0, 1]])
    sheared = shear * matrix * shear.inv()
    cases.append((sheared, [tuple(shear * Matrix(digit)) for digit in digits], False))
    irreducible = Matrix([[2, 1], [1, 3]])
    cases.extend([
        (irreducible, [(i, 0) for i in range(5)], True),
        (irreducible, [(2 * i, 0) for i in range(5)], False),
        (Matrix.diag(4, 3, 2), list(product(range(4), range(3), range(2))), True),
        (Matrix.diag(4, 3, 2), [(x, y, z * 3) for x, y, z in product(range(4), range(3), range(2))], False),
    ])
    # A primitive system whose obstruction cannot be seen in any 1D subspace.
    mixed = [(s + int(r == 2), r, s) for r, s in product(range(4), range(10))]
    mixed_matrix = Matrix.diag(5, 4, 2)
    assert generated_lattice(mixed_matrix, list(map(Matrix, mixed)), 3) == (3, 1)
    for axis in range(3):
        projection = {digit[:axis] + digit[axis + 1:] for digit in mixed}
        assert len(projection) > len(mixed) // mixed_matrix[axis, axis]
    cases.append((mixed_matrix, mixed, False))
    rng = Random(329981)
    for a, b in [(3, 2), (-3, 2), (4, -2), (5, 2)]:
        for _ in range(12):
            digits = [
                (x + a * rng.randint(-1, 1), y + b * rng.randint(-1, 1)) if (x, y) != (0, 0) else (0, 0)
                for x, y in product(range(abs(a)), range(abs(b)))
            ]
            cases.append((Matrix.diag(a, b), digits, None))
    outcomes = [0, 0]
    for matrix, digits, expected in cases:
        structural = just_touching(matrix, digits)
        assert structural == carry_check(matrix, digits), (matrix, digits)
        assert expected is None or expected == structural
        outcomes[structural] += 1
    print(f"Exact structural and carry tests agree on {len(cases)} examples ({outcomes[1]} yes, {outcomes[0]} no).")


if __name__ == "__main__":
    main()
