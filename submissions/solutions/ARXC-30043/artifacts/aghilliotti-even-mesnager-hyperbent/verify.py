"""Exact Walsh and coefficient checks for the hyper-bent classification."""

from itertools import product
from math import gcd

PRIMITIVE = {4: 0x13, 8: 0x11D, 12: 0x1053}


class Field:
    def __init__(self, degree):
        self.degree = degree
        self.card = 1 << degree
        self.order = self.card - 1
        self.poly = PRIMITIVE[degree]
        self.exp = []
        self.log = [None] * self.card
        value = 1
        for j in range(self.order):
            assert self.log[value] is None
            self.exp.append(value)
            self.log[value] = j
            value <<= 1
            if value & self.card:
                value ^= self.poly
        assert value == 1 and set(self.exp) == set(range(1, self.card))
        self.trace = [self.abs_trace(x) for x in range(self.card)]
        self.dual = [
            sum(self.trace[self.mul(beta, 1 << j)] << j for j in range(self.degree))
            for beta in range(self.card)
        ]
        assert sorted(self.dual) == list(range(self.card))

    def mul(self, x, y):
        if x == 0 or y == 0:
            return 0
        return self.exp[(self.log[x] + self.log[y]) % self.order]

    def power(self, x, exponent):
        if x == 0:
            assert exponent > 0
            return 0
        return self.exp[(self.log[x] * exponent) % self.order]

    def abs_trace(self, x):
        result = 0
        for _ in range(self.degree):
            result ^= x
            x = self.mul(x, x)
        assert result in (0, 1)
        return result

    def signs(self, a, b, r):
        q = 1 << (self.degree // 2)
        values = [1]
        for x in range(1, self.card):
            u = self.mul(a, self.power(x, (q - 1) * r))
            v = self.mul(b, self.power(x, (self.order // 3) * r))
            trace4 = v ^ self.mul(v, v)
            assert trace4 in (0, 1)
            values.append(1 - 2 * (self.trace[u] ^ trace4))
        return values

    def walsh(self, signs):
        data = signs.copy()
        half = 1
        while half < self.card:
            for left in range(0, self.card, 2 * half):
                for j in range(left, left + half):
                    a, b = data[j], data[j + half]
                    data[j], data[j + half] = a + b, a - b
            half *= 2
        return [data[j] for j in self.dual]


class Lift:
    def __init__(self, field):
        self.field = field
        n = field.degree
        self.mod = 1 << (n // 2 + 1)
        self.one = (1,) + (0,) * (n - 1)
        root = self.power((0, 1) + (0,) * (n - 2), field.card)
        self.exp = [self.one]
        for _ in range(1, field.order):
            self.exp.append(self.mul(self.exp[-1], root))
        assert self.mul(self.exp[-1], root) == self.one
        for j, v in enumerate(self.exp):
            assert sum((c & 1) << k for k, c in enumerate(v)) == field.exp[j]

    def mul(self, x, y):
        n = self.field.degree
        data = [0] * (2 * n - 1)
        for i, a in enumerate(x):
            for j, b in enumerate(y):
                data[i + j] += a * b
        for i in range(2 * n - 2, n - 1, -1):
            for j in range(n):
                if (self.field.poly >> j) & 1:
                    data[i - n + j] -= data[i]
        return tuple(c % self.mod for c in data[:n])

    def power(self, x, d):
        result = self.one
        while d:
            if d & 1:
                result = self.mul(result, x)
            x = self.mul(x, x)
            d >>= 1
        return result

    def weighted(self, terms):
        total = [0] * self.field.degree
        for exponent, scale in terms:
            root = self.exp[exponent % self.field.order]
            for j, c in enumerate(root):
                total[j] += scale * c
        return tuple(c % self.mod for c in total)

    @staticmethod
    def divisibility(value):
        return min((x & -x).bit_length() - 1 for x in value if x)


def witness_exponent(q):
    i = (q - 1) // 3
    r = 1 + (q - 1) * (((2 - i) * pow(4, -1, q + 1)) % (q + 1))
    assert r % (q - 1) == 1
    assert (2 * r - i) % (q + 1) == 0
    assert gcd(r, q * q - 1) == 1
    return r


def exam(field, lift, a, b, r):
    q = 1 << (field.degree // 2)
    i = (q - 1) // 3
    gauss = lift.weighted(
        (-i * j, 1 - 2 * field.trace[x]) for j, x in enumerate(field.exp)
    )
    assert lift.divisibility(gauss) == i.bit_count() == field.degree // 4
    signs = field.signs(a, b, r)
    signal = lift.weighted((i * j, signs[x]) for j, x in enumerate(field.exp))
    norm_one = range(0, field.order, q - 1)
    subfield = range(0, field.order, q + 1)
    left = lift.weighted(
        (i * j, 1 - 2 * field.trace[field.mul(a, field.power(field.exp[j], -2 * r))])
        for j in norm_one
    )
    right = lift.weighted(
        (i * j, signs[field.exp[j]]) for j in subfield
    )
    # signs(z) contains the constant first trace Tr_{F/2}(a).  Cancel it.
    const = 1 - 2 * field.trace[a]
    right = tuple((const * c) % lift.mod for c in right)
    assert lift.divisibility(left) == lift.divisibility(right) == 1
    assert signal == lift.mul(left, right)
    transformed = field.walsh(signs)
    expected = lift.mul(gauss, signal)
    actual = lift.weighted((-i * j, transformed[x]) for j, x in enumerate(field.exp))
    assert expected == actual
    assert lift.divisibility(actual) == i.bit_count() + 2
    assert any(abs(c) != q for c in transformed)


def exhaustive(degree):
    field = Field(degree)
    q = 1 << (degree // 2)
    r = witness_exponent(q)
    cube = [field.exp[k * (field.order // 3)] for k in range(3)]
    bent = []
    for a, b in product(range(1, field.card), cube):
        base = field.walsh(field.signs(a, b, 1))
        if all(abs(c) == q for c in base):
            bent.append((a, b))
    if degree == 4:
        assert len(bent) == 15
        assert all(
            abs(c) == q
            for a, b in bent
            for r0 in range(1, field.order)
            if gcd(r0, field.order) == 1
            for c in field.walsh(field.signs(a, b, r0))
        )
        print("m=2: exactly 15 bent pairs, all hyper-bent")
    else:
        assert len(bent) == 204
        assert all(
            any(abs(c) != q for c in field.walsh(field.signs(a, b, r)))
            for a, b in bent
        )
        lift = Lift(field)
        for a, b in bent:
            exam(field, lift, a, b, r)
        print(f"m=4: 204 bent pairs, all defeated by r={r}; exact ring identity checked")


def check_next():
    field = Field(12)
    lift = Lift(field)
    q = 1 << 6
    r = witness_exponent(q)
    count = 0
    for a in range(1, field.card):
        if all(abs(c) == q for c in field.walsh(field.signs(a, 1, 1))):
            exam(field, lift, a, 1, r)
            count += 1
            if count == 5:
                break
    assert count == 5
    print(f"m=6: exact ring identity and nonbentness on five bent controls using r={r}")


if __name__ == "__main__":
    exhaustive(4)
    exhaustive(8)
    check_next()
