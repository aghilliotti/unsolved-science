"""Exact replay of the finite polynomial witness and the clone correspondence."""

import json
from itertools import combinations, product
from math import comb, isqrt
from pathlib import Path


def common_neighbors(rows, group):
    return set.intersection(*(rows[i] for i in group))


def count_bicliques(rows, a, b):
    return sum(comb(len(common_neighbors(rows, group)), b)
               for group in combinations(range(len(rows)), a))


def check_small_blowups():
    checks = 0
    for mask in range(1 << 6):
        rows = [{j for j in range(3) if (mask >> (3 * i + j)) & 1} for i in range(2)]
        for s, capacity in product((1, 2), repeat=2):
            balanced_size = s * capacity
            blown = [{j * s + h for j in row for h in range(s)}
                     for row in rows for _ in range(capacity)]
            base_forbidden = (count_bicliques(rows, s, capacity + 1)
                              + count_bicliques(rows, s + 1, capacity))
            blown_forbidden = (count_bicliques(blown, balanced_size, balanced_size + 1)
                               + count_bicliques(blown, balanced_size + 1, balanced_size))
            assert bool(base_forbidden) == bool(blown_forbidden)
            if not base_forbidden:
                assert count_bicliques(rows, s, capacity) == count_bicliques(
                    blown, balanced_size, balanced_size
                )
            checks += 1
    return checks


def check_polynomial_graph():
    data = json.loads(Path(__file__).with_name('example-31.json').read_text())
    p = data['prime']
    assert p >= 2 and all(p % j for j in range(2, isqrt(p) + 1))
    assert data['s'] == data['degree'] == 2
    coeffs = data['polynomials']
    assert len(coeffs) == p**2
    assert all(len(row) == 6 and all(0 <= a < p for a in row) for row in coeffs)
    grid = tuple(product(range(p), repeat=2))
    monomials = [(1, x, y, x*x, x*y, y*y) for x, y in grid]
    rows = [sum(1 << j for j, term in enumerate(monomials)
                if sum(a * b for a, b in zip(row, term)) % p == 0)
            for row in coeffs]
    saturated = set()
    for left, right in combinations(rows, 2):
        intersection = left & right
        size = intersection.bit_count()
        assert size <= 4
        if size == 4:
            # Sharing these four points among three polynomials would register
            # this same four-point mask from more than one pair.
            assert intersection not in saturated
            saturated.add(intersection)
    assert len(saturated) == data['saturated'] == 16450
    return 6*p**2, len(saturated)


def main():
    tests = check_small_blowups()
    order, count = check_polynomial_graph()
    print(f'{tests} small exact blowup checks passed.')
    print(f'Finite example: {order} vertices, exactly {count} copies of K_8,8, no K_8,9.')


if __name__ == '__main__':
    main()
