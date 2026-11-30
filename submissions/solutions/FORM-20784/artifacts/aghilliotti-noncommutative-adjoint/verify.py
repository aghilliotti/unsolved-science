"""Exact reproduction of the incline identity counterexample."""

from itertools import permutations, product

ZERO = (0, 0, 0)
A = (0, 0, 1)
B = (0, 1, 1)
ONE = (0, 1, 2)
ELEMENTS = (ZERO, A, B, ONE)


def plus(left, right):
    return tuple(max(x, y) for x, y in zip(left, right))


def times(left, right):
    return tuple(left[x] for x in right)


def semiring_sum(values):
    total = ZERO
    for value in values:
        total = plus(total, value)
    return total


def semiring_product(values):
    total = ONE
    for value in values:
        total = times(total, value)
    return total


def matrix_product(left, right):
    order = len(left)
    return [
        [
            semiring_sum(times(left[i][k], right[k][j]) for k in range(order))
            for j in range(order)
        ]
        for i in range(order)
    ]


def adjoint_entry(matrix, i, j):
    rows = [r for r in range(len(matrix)) if r != j]
    columns = [c for c in range(len(matrix)) if c != i]
    return semiring_sum(
        semiring_product(matrix[r][c] for r, c in zip(rows, perm))
        for perm in permutations(columns)
    )


def check_incline():
    assert ZERO != ONE
    for x in ELEMENTS:
        assert plus(x, ZERO) == plus(ZERO, x) == plus(x, x) == x
        assert times(x, ONE) == times(ONE, x) == x
        assert times(x, ZERO) == times(ZERO, x) == ZERO
    for x, y in product(ELEMENTS, repeat=2):
        assert plus(x, y) == plus(y, x) and plus(x, y) in ELEMENTS
        xy = times(x, y)
        assert xy in ELEMENTS and plus(xy, x) == x and plus(xy, y) == y
    for x, y, z in product(ELEMENTS, repeat=3):
        assert plus(plus(x, y), z) == plus(x, plus(y, z))
        assert times(times(x, y), z) == times(x, times(y, z))
        assert times(x, plus(y, z)) == plus(times(x, y), times(x, z))
        assert times(plus(x, y), z) == plus(times(x, z), times(y, z))
    assert times(A, B) == ZERO and times(B, A) == A


def check_matrix(order):
    matrix = [
        [ONE if i == j else ZERO for j in range(order)] for i in range(order)
    ]
    matrix[2][1] = A
    matrix[1][0] = B
    for i, j, k in product(range(order), repeat=3):
        assert plus(matrix[i][i], matrix[j][k]) == matrix[i][i]
    power = matrix
    for _ in range(order - 2):
        power = matrix_product(power, matrix)
    assert power[2][0] == ZERO
    assert adjoint_entry(matrix, 2, 0) == A
    print(f"Order {order}: power (3,1) = {ZERO}; adjoint (3,1) = {A}")


if __name__ == "__main__":
    check_incline()
    for n in range(3, 9):
        check_matrix(n)
