#!/usr/bin/env python3
"""Exact GF(3) differential rank of the 47-summand quadratic parametrization."""

from random import Random


def sparse_masks(values):
    ones = 0
    twos = 0
    for index, value in enumerate(values):
        residue = value % 3
        if residue == 1:
            ones |= 1 << index
        if residue == 2:
            twos |= 1 << index
    return ones, twos


def add_mod3(left, right):
    a, b = left
    c, d = right
    zero_left = ~(a | b)
    zero_right = ~(c | d)
    return ((zero_left & c) | (a & zero_right) | (b & d),
            (zero_left & d) | (b & zero_right) | (a & c))


def rank(columns):
    pivots = {}
    for col in columns:
        while col[0] or col[1]:
            occupied = col[0] | col[1]
            position = occupied & -occupied
            if position not in pivots:
                pivots[position] = col if col[0] & position else col[::-1]
                break
            pivot = pivots[position]
            col = add_mod3(col, pivot[::-1] if col[0] & position else pivot)
    return len(pivots)


def tangent_columns(seed, summands=47, variables=15, forms=9):
    generator = Random(seed)
    pairs = [(i, j) for i in range(variables) for j in range(i, variables)]
    for _ in range(summands):
        a = [generator.randrange(3) for _ in range(forms)]
        b = [generator.randrange(3) for _ in range(variables)]
        degree_two = [b[i] * b[j] for i, j in pairs]
        for ell in range(forms):
            yield sparse_masks(v if f == ell else 0
                               for f in range(forms) for v in degree_two)
        for ell in range(variables):
            derivative = [(i == ell) * b[j] + (j == ell) * b[i] for i, j in pairs]
            yield sparse_masks(a[f] * v for f in range(forms) for v in derivative)


def main():
    seed = 0
    actual = rank(tangent_columns(seed))
    assert actual == 1080, f"rank is {actual}"
    assert 46 * (9 + 15 - 1) < 9 * 120
    print("GF(3) tangent rank 1080, so the characteristic-zero generic simultaneous rank is 47")


if __name__ == "__main__":
    main()
