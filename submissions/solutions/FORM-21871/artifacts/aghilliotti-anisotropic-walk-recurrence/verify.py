"""Exact checks for the Fourier identity and the strip capacity bounds."""
from fractions import Fraction as Q
from itertools import product
from random import Random


def fiber_inverse_diag(weights, frequency):
    """Compute H^{-1}_{00} by Schur complements on the two half-strips."""
    middle = len(weights) // 2
    neighbor_terms = 0
    for side in (weights[:middle], weights[middle + 1:][::-1]):
        current = 0
        for weight in side:
            current = 1 / (2 + frequency * weight - current)
        neighbor_terms += current
    return 1 / (2 + frequency * weights[middle] - neighbor_terms)


def solve_inverse_diag(matrix, start):
    """Eliminate the dense Dirichlet operator directly."""
    rhs = [Q(int(i == start)) for i in range(len(matrix))]
    for i, row in enumerate(matrix):
        diagonal = row[i]
        assert diagonal > 0
        for j in range(i + 1, len(matrix)):
            if not matrix[j][i]:
                continue
            factor = matrix[j][i] / diagonal
            for k in range(i + 1, len(matrix)):
                matrix[j][k] -= factor * row[k]
            rhs[j] -= factor * rhs[i]
    solution = [Q(0)] * len(matrix)
    for i in reversed(range(len(matrix))):
        residual = rhs[i] - sum(a * x for a, x in zip(matrix[i][i + 1:], solution[i + 1:]))
        solution[i] = residual / matrix[i][i]
    return solution[start]


def cylinder(weights, width):
    """Build the degree and killed one-step probabilities, then I-P."""
    vertices = list(product(range(len(weights)), range(width)))
    index = {vertex: i for i, vertex in enumerate(vertices)}
    system = [[Q(0) for _ in vertices] for _ in vertices]
    for i, (row, col) in enumerate(vertices):
        vertical = 1 / (2 + 2 * weights[row])
        horizontal = Q(1, 2) - vertical
        system[i][i] = 1
        for step in (-1, 1):
            system[i][index[row, (col + step) % width]] -= horizontal
            if (row + step, col) in index:
                system[i][index[row + step, col]] -= vertical
    return solve_inverse_diag(system, index[len(weights) // 2, 0])


def check_cylinders():
    frequencies = {4: (0, 2, 4, 2), 6: (0, 1, 3, 4, 3, 1)}
    profiles = [
        [1, 1, 1],
        [0, 1, 0],
        [2, 0, 31],
        [0, Q(1, 3), Q(1, 2), 1, 0],
        [63, 0, 0, 0, 0],
    ]
    for profile, width in product(profiles, frequencies):
        weights = list(map(Q, profile))
        degree = 2 + 2 * weights[len(weights) // 2]
        transformed = degree * sum(
            fiber_inverse_diag(weights, Q(t)) for t in frequencies[width]
        ) / width
        assert cylinder(weights, width) == transformed
    print("10 exact Fourier identities checked against directly assembled killed transitions.")


def crossing_radius(weights, frequency):
    middle = len(weights) // 2
    total = weights[middle]
    for radius in range(1, middle + 1):
        total += weights[middle - radius] + weights[middle + radius]
        if radius * frequency * total >= 1:
            return radius
    return None


def check_bounds():
    rng = Random(21871)
    profiles = [
        [Q(1)] * 65,
        [Q(int(j == 0)) for j in range(-32, 33)],
        [Q(int(j == -13) * 1000) for j in range(-32, 33)],
        [Q((abs(j) + 1).bit_length() ** 2) for j in range(-32, 33)],
    ]
    for _ in range(16):
        profiles.append([
            Q(rng.choice((0, 0, 1, 3, 12, 51)), rng.choice((1, 2, 5)))
            for _ in range(65)
        ])
    total = 0
    for profile, denominator in product(profiles, range(1, 41)):
        frequency = Q(1, denominator)
        radius = crossing_radius(profile, frequency)
        if radius is None:
            continue
        green = fiber_inverse_diag(profile, frequency)
        assert green <= 4 * radius
        if radius >= 2:
            assert green >= Q(radius, 6)
        total += 1
    print(f"{total} exact energy comparisons checked, including distant spikes and zero rows.")


if __name__ == "__main__":
    check_cylinders()
    check_bounds()
