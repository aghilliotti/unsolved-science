"""Finite Pell parameterizations for the integral cyclic refinement.

Dependencies: Python 3.11+, sympy, and mpmath (outward interval arithmetic).
The returned families specify exact value and generator coordinates in each
cyclotomic power basis. Each finite residue option is explicit.
"""

from itertools import product
from math import gcd, isqrt

from mpmath import iv
from sympy import CRootOf, Poly, QQ, Symbol, cyclotomic_poly, divisors, mobius


class InsufficientPrecision(Exception):
    pass


def upper_integer(interval):
    sign, mantissa, exponent, _ = interval._mpi_[1]
    if sign:
        return 0
    if exponent >= 0:
        return mantissa << exponent
    denominator = 1 << -exponent
    return (mantissa + denominator - 1) // denominator


class CyclotomicOrder:
    def __init__(self, order):
        self.order = order
        self.variable = Symbol("t")
        polynomial = Poly(cyclotomic_poly(order, self.variable), self.variable)
        self.polynomial = polynomial
        self.modulus = tuple(reversed(tuple(map(int, polynomial.all_coeffs()))))
        self.degree = polynomial.degree()
        self.zero = (0,) * self.degree
        self.one = (1,) + (0,) * (self.degree - 1)
        self.places = [k for k in range(order // 2 + 1) if gcd(k, order) == 1]

    def reduce(self, coefficients):
        terms = list(coefficients)
        for k in range(len(terms) - 1, self.degree - 1, -1):
            if terms[k]:
                for j, coefficient in enumerate(self.modulus[:-1]):
                    terms[k - self.degree + j] -= terms[k] * coefficient
        return tuple((terms + list(self.zero))[: self.degree])

    def add(self, x, y):
        return tuple(a + b for a, b in zip(x, y))

    def neg(self, x):
        return tuple(-a for a in x)

    def multiply(self, x, y):
        terms = [0] * (len(x) + len(y) - 1)
        for i, a in enumerate(x):
            for j, b in enumerate(y):
                terms[i + j] += a * b
        return self.reduce(terms)

    def square_roots(self, value):
        """Integral roots, via exact factoring over Q(zeta)."""
        if self.degree == 1:
            a = value[0]
            if a < 0:
                return []
            s = isqrt(a)
            if s * s != a:
                return []
            return [(0,)] if s == 0 else [(s,), (-s,)]
        field = QQ.algebraic_field(CRootOf(self.polynomial, 0))
        c = field.new([QQ(a) for a in reversed(value)])
        y = Symbol("y")
        polynomial = Poly.from_list([field.one, field.zero, -c], y, domain=field)
        roots = []
        for factor, _ in polynomial.factor_list()[1]:
            if factor.degree() != 1:
                continue
            pos, neg = factor.rep.to_list()
            raw = (-neg / pos).to_list()
            assert all(a.denominator == 1 for a in raw)
            roots.append(self.reduce([int(a) for a in reversed(raw)]))
        return roots

    def embed(self, x, k):
        root = self.root_interval(k)
        value = iv.mpc(0, 0)
        for a in reversed(x):
            value = value * root + a
        return value

    def root_interval(self, k):
        if self.order == 1:
            return iv.mpc(1, 0)
        if self.order == 2:
            return iv.mpc(-1, 0)
        angle = 2 * iv.pi * k / self.order
        return iv.mpc(iv.cos(angle), iv.sin(angle))

    def conjugate(self, x):
        answer = [0] * self.order
        for k, a in enumerate(x):
            answer[(-k) % self.order] = a
        return self.reduce(answer)

    def box(self, bound):
        bounds = [bound] * self.degree if isinstance(bound, int) else bound
        return product(*(range(-radius, radius + 1) for radius in bounds))


def norm(ring, D, pair):
    x, y = pair
    return ring.add(
        ring.multiply(x, x), ring.neg(ring.multiply(D, ring.multiply(y, y)))
    )


def multiply(ring, D, first, second):
    x, y = first
    a, b = second
    return (
        ring.add(ring.multiply(x, a), ring.multiply(D, ring.multiply(y, b))),
        ring.add(ring.multiply(x, b), ring.multiply(y, a)),
    )


def reduce_pair(pair, modulus):
    return tuple(tuple(c % modulus for c in element) for element in pair)


def square_root_interval(value, is_real):
    if is_real:
        if value.real.a > 0:
            return iv.mpc(iv.sqrt(value.real), 0)
        if value.real.b < 0:
            return iv.mpc(0, iv.sqrt(-value.real))
        raise InsufficientPrecision
    if value.imag.a > 0:
        sign = 1
    elif value.imag.b < 0:
        sign = -1
    else:
        raise InsufficientPrecision
    # The second formula uses Im(D)=2 Re(sqrt(D)) Im(sqrt(D)).
    # Choosing by sign of Re(D) avoids cancellation in the first square root.
    modulus = abs(value)
    if value.real.a >= 0:
        radicand = (modulus + value.real) / 2
        if radicand.a <= 0:
            raise InsufficientPrecision
        a = iv.sqrt(radicand)
        return iv.mpc(a, value.imag / (2 * a))
    radicand = (modulus - value.real) / 2
    if radicand.a <= 0:
        raise InsufficientPrecision
    b = sign * iv.sqrt(radicand)
    return iv.mpc(value.imag / (2 * b), b)


def log_abs(value):
    magnitude = abs(value)
    if magnitude.a <= 0:
        raise InsufficientPrecision
    return iv.log(magnitude)


def independent(columns):
    rows = [list(row) for row in zip(*columns)]
    for rank in range(len(columns)):
        for j in range(rank, len(rows)):
            if rows[j][rank].a > 0 or rows[j][rank].b < 0:
                break
        else:
            return False
        rows[rank], rows[j] = rows[j], rows[rank]
        for j in range(rank + 1, len(rows)):
            ratio = rows[j][rank] / rows[rank][rank]
            for col in range(rank + 1, len(columns)):
                rows[j][col] -= ratio * rows[rank][col]
    return True


def coefficient_bounds(ring, embedding_bounds):
    """Bound each power-basis coefficient by interval Lagrange interpolation."""
    gains = [iv.mpf(0) for _ in range(ring.degree)]
    for k, bound in embedding_bounds:
        z = ring.root_interval(k)
        quotient = [iv.mpc(1, 0) for _ in range(ring.degree)]
        for j in range(ring.degree - 2, -1, -1):
            quotient[j] = ring.modulus[j + 1] + z * quotient[j + 1]
        derivative = iv.mpc(0, 0)
        for coefficient in reversed(quotient):
            derivative = derivative * z + coefficient
        divisor = abs(derivative)
        if divisor.a <= 0:
            raise InsufficientPrecision
        weight = 1 if ring.order <= 2 else 2
        for j, coefficient in enumerate(quotient):
            gains[j] += weight * bound * abs(coefficient) / divisor
    return tuple(upper_integer(gain) for gain in gains)


def nonzero_norm(ring, D, C, split_root):
    split = split_root is not None
    real_D = D == ring.conjugate(D)

    def places_and_roots():
        places = []
        for k in ring.places:
            value = ring.embed(D, k)
            s = (
                ring.embed(split_root, k)
                if split
                else square_root_interval(value, real_D)
            )
            paired = ring.order > 2 or value.real.a > 0
            places.append((k, s, paired))
        return places

    # Increase precision if a nonzero algebraic value cannot yet be separated.
    iv.dps = 24
    while True:
        try:
            place_data = places_and_roots()
            break
        except InsufficientPrecision:
            iv.dps *= 2
    precision = iv.dps
    paired_indices = [idx for idx, (_, _, paired) in enumerate(place_data) if paired]
    independent_indices = paired_indices[1:] if split else paired_indices

    def unit_logs(pair, data):
        x, y = pair
        return [
            log_abs(ring.embed(x, data[i][0]) + data[i][1] * ring.embed(y, data[i][0]))
            for i in independent_indices
        ]

    selected = []
    radius = 1
    while len(selected) < len(independent_indices):
        iv.dps = precision + radius
        try:
            place_data = places_and_roots()
            accepted = [unit_logs(g, place_data) for g in selected]
            for x in ring.box(radius):
                for y in ring.box(radius):
                    pair = x, y
                    if norm(ring, D, pair) != ring.one or pair in selected:
                        continue
                    try:
                        coords = unit_logs(pair, place_data)
                    except InsufficientPrecision:
                        continue
                    if independent(accepted + [coords]):
                        selected.append(pair)
                        accepted.append(coords)
                        if len(selected) == len(independent_indices):
                            break
                if len(selected) == len(independent_indices):
                    break
        except InsufficientPrecision:
            pass
        radius += 1

    def bounds(data):
        x_embeddings, y_embeddings = [], []
        # Norm(C) is at most ||C||_1^degree. Distributing the first-factor
        # log offset over all places yields the degree-th root of its bound.
        split_factor = iv.sqrt(iv.mpf(sum(map(abs, C)))) if split else iv.mpf(1)
        for k, s, _ in data:
            z = iv.sqrt(abs(ring.embed(C, k))) * split_factor
            if abs(s).a <= 0:
                raise InsufficientPrecision
            for gx, gy in selected:
                a, b = ring.embed(gx, k), ring.embed(gy, k)
                u, v = abs(a + s * b), abs(a - s * b)
                if u.a <= 0 or v.a <= 0:
                    raise InsufficientPrecision
                factor = max(1, upper_integer(u), upper_integer(v))
                z *= factor
            x_embeddings.append((k, z))
            y_embeddings.append((k, z / abs(s)))
        return coefficient_bounds(ring, x_embeddings), coefficient_bounds(
            ring, y_embeddings
        )

    while True:
        try:
            x_bound, y_bound = bounds(places_and_roots())
            break
        except InsufficientPrecision:
            iv.dps *= 2
    squares = {}
    for x in ring.box(x_bound):
        squares.setdefault(ring.multiply(x, x), []).append(x)
    values = []
    for y in ring.box(y_bound):
        square = ring.add(C, ring.multiply(D, ring.multiply(y, y)))
        values.extend((x, y) for x in squares.get(square, ()))
    return values, selected


def mul_power(ring, D, base, exponent):
    if exponent < 0:
        base = base[0], ring.neg(base[1])
        exponent = -exponent
    result = ring.one, ring.zero
    while exponent:
        if exponent % 2:
            result = multiply(ring, D, result, base)
        base = multiply(ring, D, base, base)
        exponent //= 2
    return result


def nonzero_residue_families(ring, D, C, modulus):
    roots = ring.square_roots(D)
    values, units = nonzero_norm(ring, D, C, roots[0] if roots else None)
    identity = reduce_pair((ring.one, ring.zero), modulus)
    order_powers = []
    for unit in units:
        first = reduce_pair(unit, modulus)
        state = first
        order = 1
        while state != identity:
            state = reduce_pair(multiply(ring, D, state, first), modulus)
            order += 1
        order_powers.append(order)
    periodic = [mul_power(ring, D, g, m) for g, m in zip(units, order_powers)]
    shifts = []
    for exponents in product(*(range(m) for m in order_powers)):
        shift = ring.one, ring.zero
        for unit, exp in zip(units, exponents):
            shift = multiply(ring, D, shift, mul_power(ring, D, unit, exp))
        shifts.append(shift)
    for representative in values:
        for shift in shifts:
            yield {
                "base": multiply(ring, D, representative, shift),
                "units": periodic,
                "free": None,
            }


def component_families(ring, D, C, modulus):
    if D == ring.zero:
        for x in ring.square_roots(C):
            for y in product(range(modulus), repeat=ring.degree):
                yield {"base": (x, y), "units": [], "free": ring.zero}
    elif C == ring.zero:
        roots = ring.square_roots(D)
        if not roots:
            yield {"base": (ring.zero, ring.zero), "units": [], "free": None}
        for s in roots:
            for y in product(range(modulus), repeat=ring.degree):
                yield {"base": (ring.multiply(s, y), y), "units": [], "free": s}
    else:
        yield from nonzero_residue_families(ring, D, C, modulus)


def trace_power(order, power):
    return sum(e * int(mobius(order // e)) for e in divisors(gcd(order, power)))


def reconstruction(cycle, orders, values):
    coefficients = []
    for j in range(cycle):
        total = sum(
            a * trace_power(order, k - j)
            for order, value in zip(orders, values)
            for k, a in enumerate(value)
        )
        q, r = divmod(total, cycle)
        if r:
            return None
        coefficients.append(q)
    return coefficients


def solve(cycle, D, C):
    """Yield exact families. Coefficient order is [scalar,I_1,...,I_n].

    `base` gives the component before applying the listed norm-one `units`
    to arbitrary integer powers. If `free` is not None, a component also
    admits (x,y) -> (x + free*n*z,y + n*z) for arbitrary z in its order.
    The outer scalar has no residue condition, so use modulus one there.
    """
    if (
        type(cycle) is not int
        or cycle < 1
        or len(D) != cycle + 1
        or len(C) != cycle + 1
        or any(type(coefficient) is not int for coefficient in (*D, *C))
    ):
        raise ValueError("Expected positive n and n+1 integer coefficients")
    orders = list(map(int, divisors(cycle)))
    scalar = [(CyclotomicOrder(1), (D[0],), (C[0],), 1)]
    dc, cc = ([z[0] + z[-1]] + list(z[1:-1]) for z in (D, C))
    cyclic = []
    for order in orders:
        ring = CyclotomicOrder(order)
        cyclic.append((ring, ring.reduce(dc), ring.reduce(cc), cycle))
    options = [list(component_families(*part)) for part in [*scalar, *cyclic]]
    for pattern in product(*options):
        xx = reconstruction(cycle, orders, [piece["base"][0] for piece in pattern[1:]])
        yy = reconstruction(cycle, orders, [piece["base"][1] for piece in pattern[1:]])
        if xx is None or yy is None:
            continue
        yield {"orders": [1, *orders], "components": pattern}


if __name__ == "__main__":
    import argparse
    import json
    from pathlib import Path

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("instance", type=Path, help="JSON file with cycle, D and C")
    arguments = parser.parse_args()
    data = json.loads(arguments.instance.read_text())
    families = solve(data["cycle"], data["D"], data["C"])
    print(json.dumps(list(families), indent=2))
