"""Construct attaining rational tangential polygons with any n >= 4."""
import argparse
from fractions import Fraction
from itertools import combinations
from math import gcd, lcm


def contact(parameter):
    denominator = 1 + parameter**2
    return (1 - parameter**2) / denominator, 2 * parameter / denominator


def tangents_intersect(a, b):
    x, y = a
    u, v = b
    determinant = x * v - y * u
    return (v - y) / determinant, (x - u) / determinant


def normalized_line(a, b):
    x, y = a
    u, v = b
    rational = y-v, u-x, x*v-u*y
    denominator = lcm(*(c.denominator for c in rational))
    integers = tuple(int(c * denominator) for c in rational)
    common = gcd(*integers)
    sign = 1 if next(c for c in integers if c) > 0 else -1
    return tuple(sign * c // common for c in integers)


def lines(points):
    n = len(points)
    return {
        normalized_line(points[i], points[j])
        for i, j in combinations(range(n), 2)
        if j - i not in (1, n - 1)
    }


def verify(n):
    m = n // 2
    half = [contact(Fraction(i)) for i in range(m)]
    contacts = half + [(-x, -y) for x, y in half]
    if n % 2:
        contacts.insert(1, contact(Fraction(1, 2)))

    assert len(set(contacts)) == n
    assert all(x*x + y*y == 1 for x, y in contacts)
    vertices = [tangents_intersect(contacts[i-1], contacts[i]) for i in range(n)]
    for i, ((x, y), contact_point) in enumerate(zip(vertices, contacts)):
        for j, (u, v) in enumerate(contacts):
            if (i-j) % n in (0, 1):
                assert x*u + y*v == 1
            else:
                assert x*u + y*v < 1
        assert contact_point != vertices[i] and contact_point != vertices[(i+1) % n]
    chords, diagonals = lines(contacts), lines(vertices)
    assert chords.isdisjoint(diagonals)
    center_chords = sum(c == 0 for _, _, c in chords)
    center_diagonals = sum(c == 0 for _, _, c in diagonals)
    assert (center_chords, center_diagonals) == (m, m-(n % 2))
    return center_chords + center_diagonals


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("sizes", nargs="*", type=int, default=list(range(4, 65)))
    args = parser.parse_args()
    for n in args.sizes:
        if n < 4:
            parser.error("all polygon sizes must be at least four")
        print(n, verify(n))


if __name__ == "__main__":
    main()
