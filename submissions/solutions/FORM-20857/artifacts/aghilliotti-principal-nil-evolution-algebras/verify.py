#!/usr/bin/env python3
"""Check path-length and principal-nil indices for small evolution algebras."""

from functools import cache
from itertools import product


def longest_path(matrix):
    size = len(matrix)
    adjacency = [[j for j, entry in enumerate(row) if entry] for row in matrix]
    active = set()

    @cache
    def depth(i):
        if i in active:
            raise ValueError("cycle")
        active.add(i)
        bound = max((1 + depth(j) for j in adjacency[i]), default=0)
        active.remove(i)
        return bound

    try:
        return max(depth(i) for i in range(size))
    except ValueError:
        return None


def power_index(matrix, x, modulus):
    size = len(matrix)
    value = x
    for exponent in range(1, size + 2):
        if not any(value):
            return exponent
        value = tuple(
            sum(value[i] * x[i] * matrix[i][j] for i in range(size)) % modulus
            for j in range(size)
        )
    return None


def check_small():
    total = 0
    for modulus in (2, 3):
        for size in range(1, 4):
            vectors = tuple(product(range(modulus), repeat=size))
            for matrix in product(vectors, repeat=size):
                length = longest_path(matrix)
                if length is None:
                    assert any(power_index(matrix, x, modulus) is None for x in vectors)
                else:
                    assert max(power_index(matrix, x, modulus) for x in vectors) == length + 2
                total += 1
    return total


def check_paths_and_shortcuts():
    for size in range(2, 13):
        for shortcuts in (False, True):
            matrix = tuple(
                tuple(int(i < j if shortcuts else j == i + 1) for j in range(size))
                for i in range(size)
            )
            assert longest_path(matrix) == size - 1
            assert power_index(matrix, (1,) * size, 2) == size + 1


if __name__ == "__main__":
    total = check_small()
    check_paths_and_shortcuts()
    print(f"Verified {total} weighted graphs and the path and shortcut families exactly.")
