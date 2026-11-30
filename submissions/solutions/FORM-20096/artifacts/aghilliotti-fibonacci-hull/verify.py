"""Exact finite certificate for the all-depth Fibonacci resolvent proof.

A column is an integer bit mask. Bit i of column j is the coefficient at row i.
Linear combinations use XOR, so all operations are over F_2.
"""


def xor_all(values):
    total = 0
    for value in values:
        total ^= value
    return total


def indices(mask):
    while mask:
        lowest = mask & -mask
        yield lowest.bit_length() - 1
        mask ^= lowest


def add(*matrices):
    return [xor_all(entries) for entries in zip(*matrices, strict=True)]


def mul(left, right):
    return [xor_all(left[i] for i in indices(column)) for column in right]


def pivot(number_of_variables, start):
    """The columns of v_start on the square-free monomial basis."""
    columns = []
    for source in range(1 << number_of_variables):
        output = 0
        for j in range(start, number_of_variables):
            inserted = sum(1 << i for i in range(start - 1, j - 1))
            if ((source >> j) & 1) and not (source & inserted):
                target = (source ^ (1 << j)) | inserted
                output ^= 1 << target
        columns.append(output)
    return columns


def u(number_of_variables):
    x = [1 << (source - 1) if source & 1 else 0
         for source in range(1 << number_of_variables)]
    y = pivot(number_of_variables, 1)
    return add(x, y, mul(y, mul(y, mul(x, y))))


def top_split(matrix):
    half = len(matrix) // 2
    mask = (1 << half) - 1
    diagonal = matrix[:half]
    assert all(column <= mask for column in diagonal)
    assert [column >> half for column in matrix[half:]] == diagonal
    upper = [column & mask for column in matrix[half:]]
    return diagonal, upper


def inverse_id_plus_strict_lowering(B):
    assert all(column < (1 << j) for j, column in enumerate(B))
    identity = [1 << j for j in range(len(B))]
    H = identity
    power = B
    for _ in range(len(B)):
        H = add(H, power)
        power = mul(power, B)
    assert power == [0] * len(B)
    assert mul(H, add(identity, B)) == identity
    assert mul(add(identity, B), H) == identity
    return H


def product_multiplier(number_of_variables):
    full = (1 << number_of_variables) - 1
    return [1 << full] + [0] * full


def extreme_transition(number_of_variables):
    size = 1 << number_of_variables
    x = [1 << (column - 1) if column & 1 else 0 for column in range(size)]
    y = pivot(number_of_variables, 1)
    p = product_multiplier(number_of_variables)
    return add(p, mul(p, mul(y, mul(x, y))),
               mul(y, mul(p, mul(x, y))), mul(y, mul(y, mul(x, p))))


def resolvent_at_one(number_of_variables):
    """Evaluate the recursive resolvent from FibonacciCycle.lean at one."""
    if not number_of_variables:
        return [1]
    h = resolvent_at_one(number_of_variables - 1)
    _, transition = top_split(u(number_of_variables))
    off = mul(h, mul(transition, h))
    return h + [z | (diagonal << len(h))
                for z, diagonal in zip(off, h, strict=True)]


def comm(left, right):
    return add(mul(left, right), mul(right, left))


def compress(matrix):
    support = (7, 13, 15)
    assert all(set(indices(column)) <= set(support) for column in matrix)
    return tuple(tuple((matrix[j] >> i) & 1 for j in support) for i in support)


def main():
    B, D = top_split(u(5))
    C = [0] * 16
    C[0] = (1 << 7) | (1 << 15)
    C[3] = C[4] = 1 << 13
    C[6] = C[8] = 1 << 15

    # These are cross-checks of the all-depth four-term calculation in the proof.
    for n in range(5, 10):
        _, upper = top_split(u(n + 1))
        expected = [0] * (1 << n)
        for top in (0, 1 << (n - 1)):
            for low, column in enumerate(C):
                prefix = ((1 << (n - 1)) - 1) ^ 15
                expected[top | low] = xor_all(
                    1 << (top | prefix | row) for row in indices(column)
                )
        assert upper == expected
    assert extreme_transition(4) == C
    H = inverse_id_plus_strict_lowering(B)
    assert resolvent_at_one(4) == H
    first = mul(C, H)
    second = mul(C, mul(H, mul(D, H)))
    third = comm(first, second)
    assert all(any(matrix) for matrix in (first, second, third))
    assert comm(second, third) == first
    assert comm(third, first) == second
    assert compress(first) == ((0, 1, 0), (1, 0, 0), (1, 1, 0))
    assert compress(second) == ((1, 1, 1), (0, 0, 0), (0, 1, 1))
    assert compress(third) == ((0, 0, 0), (1, 1, 1), (1, 0, 1))
    print("PASS: derivative-derived initial blocks and highest-bit rule through 10 variables")
    print("PASS: all five FiniteSeedCheck statements for the Lean derivative witness")
    print("PASS: exact repeating nonzero cycle in 16 and 3 dimensions over F_2")


if __name__ == "__main__":
    main()
