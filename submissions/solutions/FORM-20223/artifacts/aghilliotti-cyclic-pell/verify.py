"""Exercise full solver against direct multiplication in the printed basis."""

from itertools import product
from mpmath import iv
from sympy import Poly, QQ, Symbol, cyclotomic_poly, invert

from solver import InsufficientPrecision, solve, square_root_interval


t = Symbol("t")


def mul_source(n, a, b):
    out = [a[0] * b[0]] + [a[0] * b[j] + a[j] * b[0] for j in range(1, n + 1)]
    for i in range(1, n + 1):
        for j in range(1, n + 1):
            out[(i + j - 1) % n + 1] += a[i] * b[j]
    return out


def source_norm(n, D, x, y):
    return tuple(
        a - b
        for a, b in zip(mul_source(n, x, x), mul_source(n, D, mul_source(n, y, y)))
    )


def as_poly(coefficients):
    return Poly.from_list(list(reversed(coefficients)), t, domain=QQ)


def via_crt(n, orders, values):
    """Independent rational CRT via Bézout, no trace or Ramanujan sums."""
    total = Poly(t**n - 1, t, domain=QQ)
    answer = Poly(0, t, domain=QQ)
    for order, value in zip(orders[1:], values[1:]):
        modulus = Poly(cyclotomic_poly(order, t), t, domain=QQ)
        complement = total.exquo(modulus)
        answer += as_poly(value) * complement * invert(complement, modulus)
    answer = answer.rem(total)
    assert all(c.q == 1 for c in answer.all_coeffs())
    scalar = values[0][0]
    return (
        scalar,
        *(int(answer.nth(j)) for j in range(1, n)),
        int(answer.nth(0)) - scalar,
    )


def instantiate(n, D, pattern, unit_exp, free_value):
    raw = as_poly([D[0] + D[-1], *D[1:-1]])
    x_parts, y_parts = [], []
    for i, (d, item) in enumerate(zip(pattern["orders"], pattern["components"])):
        modulus = Poly(cyclotomic_poly(d, t), t, domain=QQ)
        Di = Poly(D[0], t, domain=QQ) if i == 0 else raw.rem(modulus)
        x, y = map(as_poly, item["base"])
        for generator in item["units"]:
            a, b = map(as_poly, generator)
            if unit_exp < 0:
                b = -b
            for _ in range(abs(unit_exp)):
                x, y = (x * a + Di * y * b).rem(modulus), (x * b + y * a).rem(modulus)
        if item["free"] is not None:
            shift = free_value * (1 if i == 0 else n)
            x += as_poly(item["free"]) * shift
            y += shift
        x_parts.append(tuple(int(x.nth(k)) for k in range(modulus.degree())))
        y_parts.append(tuple(int(y.nth(k)) for k in range(modulus.degree())))
    return via_crt(n, pattern["orders"], x_parts), via_crt(
        n, pattern["orders"], y_parts
    )


def check():
    coarse = iv.mpc(iv.mpf([-1, 100]), iv.mpf([1, 10]))
    try:
        square_root_interval(coarse, False)
    except InsufficientPrecision:
        exact = iv.mpc(10, 4)
        square = square_root_interval(exact, False) ** 2
        assert exact.real in square.real and exact.imag in square.imag
    else:
        raise AssertionError("Coarse enclosure must request more precision")

    # First case is the incompatible pair of individually soluble factors.
    cases = [
        (2, [1, -2, 2], [1, 3, -3], False),
        (2, [1, 0, 4], [1, 0, -6], True),
        (3, [0, 1, 1, 1], [1, 0, 0, 0], True),
        (3, [0, 0, 0, -3], [1, 0, 0, 0], True),
        (3, [0, 0, 0, -3], [0, 0, 0, 0], True),
        (2, [0, 0, 0], [-1, 0, 0], False),
    ]
    for n, D, C, exists in cases:
        families = list(solve(n, D, C))
        assert bool(families) == exists
        for family in families:
            for e, z in [(-1, -1), (0, 0), (1, 2)]:
                x, y = instantiate(n, D, family, e, z)
                assert source_norm(n, D, x, y) == tuple(C)
    n, D, C = 3, [0, 0, 0, -3], [1, 0, 0, 0]
    finite = {instantiate(n, D, family, 0, 0) for family in solve(n, D, C)}
    # For these data the scalar y is arbitrary, but y=0 is its own residue
    # representative. Both actual cyclic factors have relative rank zero.
    choices = list(product(range(-1, 2), repeat=n + 1))
    brute = {
        (x, y)
        for x in choices
        for y in choices
        if y[0] == 0 and source_norm(n, D, x, y) == tuple(C)
    }
    assert brute == {(x, y) for x, y in finite if all(abs(a) <= 1 for a in (*x, *y))}
    print("PASS: six full solver inputs and independent exact reconstruction")
    extra = [
        (3, [0, 1, 0, 1], [1, 0, 0, 0]),
        (5, [1, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0]),
    ]
    for n, D, C in extra:
        families = list(solve(n, D, C))
        assert families and families[0]["components"][-1]["units"]
        # Check deterministic spread of families, including both signs of
        # the relative norm-one exponent in the complex cyclotomic part.
        for i in range(0, len(families), max(1, len(families) // 20)):
            for e in [-1, 1]:
                x, y = instantiate(n, D, families[i], e, 1)
                assert source_norm(n, D, x, y) == tuple(C)
    print("PASS: positive-rank complex quadratic field and split cases")
    print(
        f"PASS: split order-three exhaustive box ({len(choices)**2} coefficient pairs, {len(brute)} matches with scalar y=0)"
    )


if __name__ == "__main__":
    check()
