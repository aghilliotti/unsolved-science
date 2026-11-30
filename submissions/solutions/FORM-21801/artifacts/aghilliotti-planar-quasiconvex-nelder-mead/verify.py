#!/usr/bin/env python3
"""Check the reflection group and shrink-only counterexample exactly."""

from fractions import Fraction as F


A = ((1, 0), (1, -1))
B = ((-1, 1), (0, 1))
IDENTITY = ((1, 0), (0, 1))


def multiply(left, right):
    return tuple(
        tuple(sum(left[i][k] * right[k][j] for k in range(2)) for j in range(2))
        for i in range(2)
    )


def check_reflection_group():
    product = multiply(A, B)
    assert multiply(A, A) == multiply(B, B) == IDENTITY
    assert multiply(multiply(product, product), product) == IDENTITY
    group = {IDENTITY}
    frontier = {IDENTITY}
    while frontier:
        frontier = {multiply(g, generator) for g in frontier for generator in (A, B)} - group
        group.update(frontier)
    assert len(group) == 6


def value(vertex):
    return int(any(vertex))


def check_shrink_example():
    lower = (F(0), F(0))
    start = ((F(1), F(0)), (F(0), F(1)))
    for step in range(12):
        moving = tuple(tuple(x / (2 ** step) for x in vertex) for vertex in start)
        assert [value(vertex) for vertex in (lower, *moving)] == [0, 1, 1]
        for other, worst in (moving, tuple(reversed(moving))):
            reflected = tuple(x - y for x, y in zip(other, worst))
            inside = tuple(x / 4 + y / 2 for x, y in zip(other, worst))
            assert value(reflected) == value(inside) == value(worst) == 1
            assert tuple(tuple(x / 2 for x in vertex) for vertex in (other, worst)) == tuple(
                tuple(x / (2 ** (step + 1)) for x in vertex)
                for vertex in (start if other == moving[0] else tuple(reversed(start)))
            )


if __name__ == "__main__":
    check_reflection_group()
    check_shrink_example()
    print("Exact check passed: six reflection maps and both shrink tie choices.")
