"""Exact reproduction of the parameter sieve for the printed F(a,b,720)."""

from math import gcd, isqrt

SCALE = 720**3 // 36
EXPECTED = {
    (3, 4, 5): 1_728_000,
    (5, 12, 13): 1_382_400,
    (8, 15, 17): 1_555_200,
    (9, 40, 41): 921_600,
}


def divisors(n):
    result = set()
    for d in range(1, isqrt(n) + 1):
        q, r = divmod(n, d)
        if r == 0:
            result.update((d, q))
    return sorted(result)


def smooth5(n):
    if n <= 0:
        return False
    for p in (2, 3, 5):
        while n % p == 0:
            n //= p
    return n == 1


def main():
    integral = {}
    qualifying = {}
    for m in divisors(SCALE):
        for s in divisors(SCALE // m):
            n = s - m
            if not (0 < n < m and s % 2 == 1 and gcd(m, n) == 1):
                continue
            a, b, c = m * m - n * n, 2 * m * n, m * m + n * n
            assert a*a + b*b == c*c and gcd(a, b) == 1
            assert c < m*s <= SCALE
            v, rem = divmod(720**3 * a * b, 18 * (a + b + c)**2)
            assert rem == 0
            assert v == (SCALE // (m*s)) * n * (m-n)
            integral[m, n] = v
            assert smooth5(v) == (smooth5(a) and smooth5(b))
            if smooth5(v):
                assert n == 1 or m-n == 1
                qualifying[min(a, b), max(a, b), c] = v
    assert len(integral) == 29
    assert qualifying == EXPECTED
    print(f'{len(integral)} integral primitive parameter pairs')
    for triple, value in sorted(qualifying.items(), key=lambda item: item[0][2]):
        print(f'{triple}: {value}')


if __name__ == '__main__':
    main()
