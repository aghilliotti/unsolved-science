"""Exact base-F2 characteristic polynomial examples from the bounded-degree test."""

from itertools import product


def multiply(p, q):
    result = 0
    while q:
        if q & 1:
            result ^= p
        p <<= 1
        q >>= 1
    return result


def divide_exact(p, q):
    quotient = 0
    while p and p.bit_length() >= q.bit_length():
        shift = p.bit_length() - q.bit_length()
        quotient ^= 1 << shift
        p ^= q << shift
    assert p == 0
    return quotient


def characteristic_polynomial(Q, exponents):
    """Use fraction-free Bareiss in F2[T], with bit-coded polynomials."""
    basis = list(product(range(Q), repeat=2))
    index = {e: i for i, e in enumerate(basis)}
    size = len(index)
    a = [[0] * size for _ in basis]
    for col, shifts in enumerate(basis):
        a[col][col] = 0b10
        for exponent in exponents:
            powers = tuple(x+y for x, y in zip(shifts, exponent))
            reduced = tuple(1+(u-1) % (Q-1) if u else 0 for u in powers)
            a[index[reduced]][col] ^= 1
    previous = 1
    for k in range(size-1):
        pivot_row = next(i for i in range(k, size) if a[i][k])
        a[k], a[pivot_row] = a[pivot_row], a[k]
        pivot = a[k][k]
        for i in range(k+1, size):
            for j in range(k+1, size):
                a[i][j] = divide_exact(
                    multiply(a[i][j], pivot) ^ multiply(a[i][k], a[k][j]),
                    previous,
                )
            a[i][k] = 0
        previous = pivot
    return a[-1][-1]


for Q in (2, 4, 8):
    expected = (1 << (Q**2)) ^ (1 << Q)
    assert characteristic_polynomial(Q, [(2, 0), (0, 3)]) == expected
    actual_cube = characteristic_polynomial(Q, [(3, 0)])
    assert (actual_cube == expected) == (Q != 4)
    if Q == 4:
        # 0 occurs four times, and 1 occurs twelve times.
        assert actual_cube == multiply(1 << 4, 0b1_0001_0001_0001)
    print(f"F_{Q}: X^2+Y^3 passes; X^3 {'passes' if Q != 4 else 'fails'}")
