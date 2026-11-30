#!/usr/bin/env python3
"""Decide Ibn al-Khawwām's sixth problem for an exact rational target."""

import argparse
from fractions import Fraction
from math import isqrt


def exact_cube_root(value):
    lo, hi = 1, 1 << ((value.bit_length() + 2) // 3)
    while lo <= hi:
        mid = (lo + hi) // 2
        cube = mid**3
        if cube == value:
            return mid
        if cube < value:
            lo = mid + 1
        else:
            hi = mid - 1
    return None


def solve(target):
    twice = 2 * target
    denominator = exact_cube_root(twice.denominator)
    if denominator is None:
        return None
    b = denominator
    lo, hi = isqrt(10 * b * b) + 1, isqrt(20 * b * b)
    while lo <= hi:
        a = (lo + hi) // 2
        actual = 30 * a * b * b - a**3
        if actual == twice.numerator:
            square = 20 * b * b - a * a
            root = isqrt(square)
            if root * root != square:
                return None
            large = Fraction(a + root, 2 * b)
            small = Fraction(a - root, 2 * b)
            assert large * large + small * small == 10
            assert large**3 + small**3 == target
            return small * small, large * large
        if actual > twice.numerator:
            lo = a + 1
        else:
            hi = a - 1
    return None


def verify():
    cases = 0
    for denominator in range(1, 41):
        for numerator in range(-2 * denominator, 0):
            slope = Fraction(numerator, denominator)
            a = (slope * slope - 6 * slope - 1) / (1 + slope * slope)
            b = 3 + slope * (a - 1)
            assert a * a + b * b == 10
            if min(a, b) > 0:
                assert solve(a**3 + b**3) == tuple(sorted((a * a, b * b)))
                cases += 1
    found = {n: solve(Fraction(n)) for n in range(23, 32) if solve(Fraction(n))}
    assert found == {28: (1, 9)}
    assert solve(Fraction(85, 3)) is None
    print(f"Verified {cases} rational chord fixtures and the unique integral target 28.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("target", type=Fraction, nargs="?")
    args = parser.parse_args()
    if args.target is None:
        verify()
    else:
        result = solve(args.target)
        print("No rational solution" if result is None else " + ".join(map(str, result)))
