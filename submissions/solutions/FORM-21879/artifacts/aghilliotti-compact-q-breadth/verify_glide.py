"""Check finite quotient identities for the pro-2 glide-reflection example."""

from itertools import product


def multiply(x, y, modulus):
    u, v = x
    s, t = y
    return ((u + (-1) ** (v % 2) * s) % modulus,
            (v + (-1) ** (u % 2) * t) % modulus)


def inverse(x, modulus):
    u, v = x
    return ((-(-1) ** (v % 2) * u) % modulus,
            (-(-1) ** (u % 2) * v) % modulus)


def power(x, exponent, modulus):
    result = (0, 0)
    while exponent:
        if exponent % 2:
            result = multiply(result, x, modulus)
        x = multiply(x, x, modulus)
        exponent //= 2
    return result


def generated(generators, modulus):
    # Positive words suffice inside a finite group.
    reached = {(0, 0)}
    frontier = [(0, 0)]
    for x in frontier:
        for y in generators:
            z = multiply(x, y, modulus)
            if z not in reached:
                reached.add(z)
                frontier.append(z)
    return reached


def verify(k):
    modulus = 2**k
    elements = list(product(range(modulus), repeat=2))
    translations = list(product(range(0, modulus, 2), repeat=2))
    for g in elements:
        assert multiply(g, inverse(g, modulus), modulus) == (0, 0)
        assert multiply(inverse(g, modulus), g, modulus) == (0, 0)
        for x in translations:
            conjugate = multiply(multiply(g, x, modulus), inverse(g, modulus), modulus)
            assert conjugate == (((-1) ** (g[1] % 2) * x[0]) % modulus,
                                 ((-1) ** (g[0] % 2) * x[1]) % modulus)
    for m in range(1, k + 1):
        factor = 2**m
        powers = set()
        for u, v in elements:
            result = power((u, v), factor, modulus)
            expected = (factor * u * (1 - v % 2) % modulus,
                        factor * v * (1 - u % 2) % modulus)
            assert result == expected
            powers.add(result)
        subgroup = set(product(range(0, modulus, factor), repeat=2))
        assert powers <= subgroup
        generators = [power((1, 0), factor, modulus), power((0, 1), factor, modulus)]
        assert generated(generators, modulus) == subgroup
        assert len(elements) // len(subgroup) == factor**2
    print(f"k={k}: {len(elements)} elements, all {k} power indices and conjugations pass")


if __name__ == "__main__":
    for k in range(1, 6):
        verify(k)
