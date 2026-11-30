"""Replay the Costas collision reductions with exact integer and field arithmetic."""
from itertools import product
from random import Random


class Field:
    """Polynomial-basis finite field for the fixed irreducible examples below."""

    def __init__(self, p, modulus):
        self.p = p
        self.degree = len(modulus)
        self.modulus = modulus
        self.q = p ** self.degree
        self.digits = tuple(
            tuple(value // p ** i % p for i in range(self.degree))
            for value in range(self.q)
        )
        self.products = tuple(
            tuple(self._multiply(a, b) for b in range(self.q))
            for a in range(self.q)
        )
        self.cycles = {}
        for element in range(1, self.q):
            cycle = [1]
            for _ in range(self.q - 2):
                cycle.append(self.mul(cycle[-1], element))
            if len(set(cycle)) == self.q - 1:
                self.cycles[element] = tuple(cycle)
        assert self.cycles
        self.inverses = {}
        cycle = next(iter(self.cycles.values()))
        for i, a in enumerate(cycle):
            self.inverses[a] = cycle[-i % (self.q - 1)]
        assert all(self.mul(a, self.inverses[a]) == 1 for a in range(1, self.q))

    def _multiply(self, a, b):
        if self.degree == 1:
            return (a * b) % self.p
        coefficients = [0] * (2 * self.degree - 1)
        for i, c in enumerate(self.digits[a]):
            for j, d in enumerate(self.digits[b]):
                coefficients[i + j] += c * d
        for i in range(len(coefficients) - 1, self.degree - 1, -1):
            for j, c in enumerate(self.modulus):
                coefficients[i - self.degree + j] -= coefficients[i] * c
        return sum(c % self.p * self.p ** i
                   for i, c in enumerate(coefficients[:self.degree]))

    def mul(self, a, b):
        return self.products[a][b]

    def add(self, a, b):
        return sum((c + d) % self.p * self.p ** i
                   for i, (c, d) in enumerate(zip(self.digits[a], self.digits[b])))

    def neg(self, a):
        return sum(-c % self.p * self.p ** i for i, c in enumerate(self.digits[a]))

    def div(self, a, b):
        return self.mul(a, self.inverses[b])

    def powers_and_logs(self, generator):
        powers = self.cycles[generator]
        return powers, {x: i for i, x in enumerate(powers)}


def subtract(b, a):
    return tuple(y - x for x, y in zip(a, b))


def canon(diff):
    """Orient a displacement by its horizontal component."""
    assert diff[0] != 0
    return diff if diff[0] > 0 else tuple(-d for d in diff)


def is_costas(points):
    ordered = sorted(points)
    assert [x for x, _ in ordered] == list(range(len(points)))
    width = 2 * len(points) - 1
    seen = set()
    for i, (_, y) in enumerate(ordered):
        for j in range(i):
            key = width * (i - j) + y - ordered[j][1]
            if key in seen:
                return False
            seen.add(key)
    return True


def in_interval(numerator_low, denominator, value, numerator_high):
    return numerator_low <= denominator * value <= numerator_high


def welch_reduction(p, alpha, scale, t):
    m = p - 1
    powers = tuple(pow(alpha, d, p) for d in range(m))
    logs = {x: i for i, x in enumerate(powers)}
    old = tuple((i, (t + scale * a) % p) for i, a in enumerate(powers))
    added = (m, t)
    formula_collision = False
    interval_witnesses = 0
    for d in range(1, m):
        x = powers[d]
        j = logs[-pow(x * (x - 1), -1, p) % p]
        if j + d >= m:
            continue
        q, r, s = old[m - d], old[j], old[j + d]
        target = subtract(added, q)
        matching = subtract(s, r)
        assert tuple(v % p for v in target) == tuple(v % p for v in matching)
        formula_collision |= target == matching
        gamma = scale * pow(x, -1, p) % p
        if 2 * t > p - 1:
            gamma -= p
            right_interval = in_interval(p, 4, r[1], 2 * p)
        else:
            right_interval = in_interval(2 * p, 4, r[1], 3 * p)
        if (16 * d <= m and in_interval(m, 4, j, 2 * m)
                and in_interval(p, 8, abs(gamma), 2 * p) and right_interval):
            assert p >= 16 and target == matching
            interval_witnesses += 1
    # No two pairs through the rightmost dot can share a displacement.
    assert formula_collision == (not is_costas((*old, added)))
    return interval_witnesses


def golomb_reduction(field, alpha, beta, offsets):
    m = field.q - 1
    _, log_alpha = field.powers_and_logs(alpha)
    _, log_beta = field.powers_and_logs(beta)
    t1, t2 = offsets

    def dot(a, b):
        assert field.add(a, b) == 1
        return ((t1 + log_alpha[a]) % m, (t2 + log_beta[b]) % m)

    def signed(value, offset):
        return value if 2 * offset <= m - 1 else value - m

    added = offsets
    old = []
    added_differences = set()
    formula_collision = False
    interval_witnesses = 0
    for a in range(2, field.q):
        b = field.add(1, field.neg(a))
        q = dot(a, b)
        old.append(q)
        target = subtract(added, q)
        key = canon(target)
        # Also detect equal differences from two pairs using the added dot.
        formula_collision |= key in added_differences
        added_differences.add(key)
        z = field.add(field.add(a, a), field.neg(1))
        if z == 0:
            continue
        r = dot(field.div(field.mul(a, a), z),
                field.neg(field.div(field.mul(b, b), z)))
        s = dot(field.div(a, z), field.neg(field.div(b, z)))
        matching = subtract(s, r)
        assert tuple(v % m for v in target) == tuple(v % m for v in matching)
        formula_collision |= target == matching
        x = signed(log_alpha[a], t1)
        y = signed(log_beta[b], t2)
        if not (0 < 32 * abs(x) <= m and 0 < 32 * abs(y) <= m):
            continue
        if field.p == 2:
            assert s == q and target == matching
            interval_witnesses += 1
        else:
            j1 = (t1 - log_alpha[z]) % m
            j2 = (t2 - log_beta[z] + m // 2) % m
            if (in_interval(m, 8, j1, 7 * m)
                    and in_interval(m, 8, j2, 7 * m)):
                assert target == matching
                interval_witnesses += 1

    assert formula_collision == (not is_costas((*old, added)))
    return interval_witnesses


def threshold_check():
    # If 2^b <= q < 2^(b+1), then 2 + log(q) < b + 3.
    # Square the claimed dominating inequality to work with integers.
    b = 100
    assert 2 ** b > 25 * 2 ** 32 * (b + 3) ** 8
    # The ratio (b+4)/(b+3) decreases as b grows. Doubling the left
    # side per step therefore preserves the strict inequality.
    assert 2 * (b + 3) ** 8 > (b + 4) ** 8


def main():
    threshold_check()
    random = Random(415542)
    tested_welch = 0
    tested_golomb = 0
    interval_witnesses = [0, 0, 0]
    for p in (5, 7, 11, 17, 31, 53, 97, 257, 1009):
        generators = [a for a in range(2, p) if
                      len({pow(a, d, p) for d in range(p - 1)}) == p - 1]
        if p < 20:
            cases = product(generators, range(1, p), range(p))
        else:
            cases = [(random.choice(generators), random.randrange(1, p),
                      random.randrange(p)) for _ in range(75)]
        for alpha, scale, offset in cases:
            interval_witnesses[0] += welch_reduction(p, alpha, scale, offset)
            tested_welch += 1

    # Coefficients are constant term first, with implicit monic leading term.
    for p, modulus in (
        (2, (1, 1, 0)), (2, (1, 1, 0, 0)), (2, (1, 0, 1, 0, 0)),
        (2, (1, 1, 0, 0, 0, 0, 0)), (2, (1, 1, 0, 1, 1, 0, 0, 0)),
        (3, (1, 0)), (3, (1, 2, 0)), (3, (2, 1, 0, 0)),
        (5, (2, 0)), (7, (1, 0)), (19, (0,)), (103, (0,)),
        (521, (0,)),
    ):
        field = Field(p, modulus)
        m = field.q - 1
        generators = tuple(field.cycles)
        if field.q <= 11:
            cases = product(generators, generators, range(m), range(m))
        else:
            cases = [(random.choice(generators), random.choice(generators),
                      random.randrange(m), random.randrange(m)) for _ in range(75)]
        for alpha, beta, t1, t2 in cases:
            interval_witnesses[1 if p == 2 else 2] += golomb_reduction(
                field, alpha, beta, (t1, t2)
            )
            tested_golomb += 1

    assert all(interval_witnesses)
    print(f"{tested_welch} Welch and {tested_golomb} Golomb candidates")
    print("Exact geometric interval witnesses (Welch, char 2, odd):", interval_witnesses)
    print("Exact scalar cutoff inequalities verified")


if __name__ == "__main__":
    main()
