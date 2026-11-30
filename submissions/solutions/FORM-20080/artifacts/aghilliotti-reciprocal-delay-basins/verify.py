"""Exact rational checks for finite instances of the delay paths and basin formulas."""
from fractions import Fraction
from itertools import product
from math import gcd


def delay_paths():
    checked = 0
    for a in range(1, 13):
        for b in range(a + 1, 20):
            if gcd(a, b) != 1:
                continue
            for n in range(2*a*b + 1-b, 2*a*b + 1):
                choices = [(e, f) for f in range(a * 2) for e in range(1 + n//a)
                           if e*a + f*b == n]
                assert choices
                if (a + b) % 2:
                    assert { (e+f) % 2 for e, f in choices } == {0, 1}
                checked += 1
    return checked


def arithmetic(alpha, x, y):
    return alpha*x + (1-alpha)*y


def harmonic(alpha, x, y):
    return 1/(alpha/x + (1-alpha)/y)


def exact_defect(alpha, x, y):
    return alpha*(1-alpha)*(x-y)**2/(alpha*y + (1-alpha)*x)


def window(alpha, a, b, seq, n):
    return alpha*sum(seq[n-i] for i in range(a)) + (1-alpha)*sum(seq[n-i] for i in range(b))


def rational_identities():
    checked = 0
    for a, b in ((1, 3), (1, 5), (3, 5), (3, 7), (5, 7)):
        for alpha, variant in product((Fraction(1, 2), Fraction(1, 3), Fraction(2, 3)), range(4)):
            initial = {i: Fraction(9 + (i*i+variant*i+variant) % 7, 10)
                       for i in range(1-b, 1)}
            y = initial.copy()
            u = {i: v if i % 2 == 0 else 1/v for i, v in initial.items()}
            initial_weight = window(alpha, a, b, initial, 0)
            defect_total = Fraction(0)
            for n in range(1, 13):
                lhs, rhs = y[n-a], y[n-b]
                u[n] = alpha/u[n-a] + (1-alpha)/u[n-b]
                if n % 2:
                    y[n] = harmonic(alpha, lhs, rhs)
                    defect_total += exact_defect(alpha, lhs, rhs)
                    assert u[n] == 1/y[n]
                else:
                    y[n] = arithmetic(alpha, lhs, rhs)
                    assert u[n] == y[n]
                assert window(alpha, a, b, y, n) == initial_weight - defect_total
                checked += 1
    return checked


def enclose(value, upward):
    precision = 2**75
    scaled = value * precision
    if upward:
        rounded = -((-scaled.numerator)//scaled.denominator)
    else:
        rounded = scaled.numerator//scaled.denominator
    return Fraction(rounded, precision)


def interval_step(calc, alpha, left, right):
    return tuple(enclose(calc(alpha, left[i], right[i]), i == 1) for i in (0, 1))


def check_enclosures():
    checked = 0
    alpha = Fraction(2, 5)
    for a, b in ((1, 2), (1, 3), (1, 5), (2, 3), (3, 5), (4, 7)):
        history = {i: Fraction(13 + (i*i+i) % 5, 14) for i in range(1-b, 1)}
        h = 2*a*b
        sequences = ({i: (x, x) for i, x in history.items()},)
        if (a+b) % 2:
            sequences += ({i: (1/x, 1/x) for i, x in history.items()},)
        for n in range(1, 8*h+1):
            if len(sequences) == 2:
                first, second = sequences
                first[n] = interval_step(arithmetic, alpha, second[n-a], second[n-b])
                second[n] = interval_step(harmonic, alpha, first[n-a], first[n-b])
            else:
                y, = sequences
                update = arithmetic if n % 2 == 0 else harmonic
                y[n] = interval_step(update, alpha, y[n-a], y[n-b])
        initial = [seq[i] for seq in sequences for i in range(1-b, 1)]
        final = [seq[i] for seq in sequences for i in range(8*h+1-b, 8*h+1)]
        m = min(x[0] for x in initial)
        big = max(x[1] for x in initial)
        delta = min(alpha, 1-alpha)*m/big
        bound = (big-m)*(1-delta**h)**8
        low, high = min(x[0] for x in final), max(x[1] for x in final)
        assert high-low <= bound
        if len(sequences) == 2:
            assert low <= 1 <= high
        else:
            lower = window(alpha, a, b, {i: x[0] for i,x in sequences[0].items()}, 8*h)/(alpha*a+(1-alpha)*b)
            upper = window(alpha, a, b, {i: x[1] for i,x in sequences[0].items()}, 8*h)/(alpha*a+(1-alpha)*b)
            assert low <= lower <= upper <= high
        checked += 1
    return checked


if __name__ == '__main__':
    print('Finite delay-path windows checked:', delay_paths())
    print('Exact recurrence and series identities checked:', rational_identities())
    print('Exact rational interval trajectories checked:', check_enclosures())
