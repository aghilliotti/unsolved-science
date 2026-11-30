"""Exact certificate for the Boltzmann example in the accompanying proof."""

from fractions import Fraction as F
from itertools import product

PART = 8
N = 2 * PART + 1
UNIFORM = F(3, 5)


def distance(i, j):
    if i == j:
        return 0
    if i == N - 1 or j == N - 1:
        return 3
    return 2 if i // PART == j // PART else 1


def log_near_one(x, terms=16):
    """Bound log(x) for 1 <= x <= 2 using rational arithmetic."""
    assert 1 <= x <= 2
    r = (x - 1) / (x + 1)
    total = sum(2 * r**(2 * k + 1) / (2 * k + 1) for k in range(terms))
    remainder = 2 * r**(2 * terms + 1) / ((2 * terms + 1) * (1 - r*r))
    return total, total + remainder


LOG_TWO = log_near_one(F(2))


def xlog(x):
    if x == 0:
        return F(0), F(0)
    assert 0 < x <= 1
    y = x
    shifts = 0
    while y < 1:
        y *= 2
        shifts += 1
    low, high = log_near_one(y)
    return x * (low - shifts * LOG_TWO[1]), x * (high - shifts * LOG_TWO[0])


def information_bounds(P, first):
    second = [1 - x for x in first]
    q = [[sum(P[i][j] * row1[i] * row2[j] for i, j in product(range(N), repeat=2))
          for row2 in (first, second)] for row1 in (first, second)]
    cell_bounds = [xlog(x) for row in q for x in row]
    margin_bounds = [xlog(sum(row)) for row in q]
    lower = sum(low for low, _ in cell_bounds) - 2 * sum(high for _, high in margin_bounds)
    upper = sum(high for _, high in cell_bounds) - 2 * sum(low for low, _ in margin_bounds)
    return lower, upper


def channel(a, b, t):
    return [1]*a + [0]*(PART-a) + [1]*b + [0]*(PART-b) + [t]


if __name__ == '__main__':
    assert all(distance(i, j) == distance(j, i) and ((distance(i, j) == 0) == (i == j))
               for i, j in product(range(N), repeat=2))
    assert all(distance(i, k) <= distance(i, j) + distance(j, k)
               for i, j, k in product(range(N), repeat=3))
    weights = [[UNIFORM**distance(i, j) for j in range(N)] for i in range(N)]
    normalization = sum(sum(row) for row in weights)
    assert normalization == F(17629, 125)
    P = [[x / normalization for x in row] for row in weights]

    # Separate permutations within the two parts give all possible deterministic values.
    hard_upper = max(information_bounds(P, channel(a, b, t))[1]
                     for a, b, t in product(range(PART + 1), range(PART + 1), (0, 1)))
    soft_lower, _ = information_bounds(P, channel(PART, 0, F(1, 2)))
    assert hard_upper < F(974, 100000)
    assert soft_lower > F(1058, 100000)
    print('17-point metric verified. Each of the 162 hard cases is below 0.00974 nats.')
    print('The displayed common stochastic channel exceeds 0.01058 nats.')
