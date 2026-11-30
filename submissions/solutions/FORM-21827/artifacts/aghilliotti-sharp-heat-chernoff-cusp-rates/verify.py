#!/usr/bin/env python3
"""Verify both scheme moment defects and one elementary cusp coefficient sequence."""

from fractions import Fraction as F
from math import factorial


def check_moments(beta, s_squared, order, defect):
    computed = [
        beta * (-1) ** j * s_squared ** j / factorial(2 * j)
        for j in range(1, order + 2)
    ]
    heat = [F((-1) ** j, factorial(j)) for j in range(1, order + 2)]
    assert computed[:-1] == heat[:-1]
    assert computed[-1] - heat[-1] == defect


def check_sine_cusp():
    # The coefficients of |sin x|, multiplied by π, are 2/(1-4j²).
    current = F(2)
    for j in range(1, 101):
        current *= F(2 * j - 3, 2 * j + 1)
        assert current == F(2, 1 - 4 * j * j)


if __name__ == "__main__":
    check_moments(F(1, 2), 4, 1, F(-1, 6))
    check_moments(F(1, 3), 6, 2, F(1, 15))
    check_sine_cusp()
    print("Verified the exact G and S moment defects and the sine-cusp recurrence.")
