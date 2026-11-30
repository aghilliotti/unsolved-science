"""Construct the grid colorings and verify the row-pair certificates."""

from collections import defaultdict
from fractions import Fraction
from itertools import combinations, islice, product
from math import comb, isqrt


def row_matchings(n):
    even = n + n % 2
    modulus = even - 1
    for k in range(modulus):
        pairs = [(modulus, k)]
        pairs.extend(((k-i) % modulus, (k+i) % modulus) for i in range(1, even//2))
        yield tuple((a, b) for a, b in pairs if a < n and b < n)


def construct_columns(c, r):
    n = c + r
    for pairs in row_matchings(n):
        h = len(pairs)
        stream = ((i, (i+k) % c) for k in range(c) for i in range(h))
        for _ in range(h*c//r):
            group = tuple(islice(stream, r))
            column = [-1] * n
            used = set()
            for edge, color in group:
                assert color not in used
                used.add(color)
                a, b = pairs[edge]
                assert column[a] == column[b] == -1
                column[a] = column[b] = color
            spare_colors = iter(color for color in range(c) if color not in used)
            for i, current in enumerate(column):
                if current == -1:
                    column[i] = next(spare_colors)
            yield tuple(column)


def audit_coloring(c, r):
    n = c + r
    matchings = list(row_matchings(n))
    all_pairs = [tuple(sorted(pair)) for matching in matchings for pair in matching]
    assert len(all_pairs) == len(set(all_pairs)) == comb(n, 2)
    seen = set()
    width = 0
    for column in construct_columns(c, r):
        by_color = defaultdict(list)
        for row, color in enumerate(column):
            by_color[color].append(row)
        assert set(by_color) == set(range(c))
        old_count = len(seen)
        for color, rows in by_color.items():
            for a, b in combinations(rows, 2):
                key = (a, b, color)
                assert key not in seen
                seen.add(key)
        assert len(seen) - old_count == r
        width += 1
    count = n - 1 + n % 2
    assert width == count*(c*(n//2)//r)
    assert width*r <= c*comb(n, 2)
    return width


def audit_thresholds(c):
    for r in range(2, c//2 + 1):
        n = c + r - 1
        count = n - 1 + n % 2
        lower_at_previous = count*(c*(n//2)//(r-1))
        upper = Fraction(c*comb(n+1, 2), r)
        assert lower_at_previous > upper
        assert Fraction(c*comb(n, 2), r-1) - upper > Fraction(3*c, 2)
    return max(0, c//2 - 1)


def audit_affine_square(q):
    points = list(product(range(q), repeat=2))
    seen = set()
    for x, y in points:
        by_color = defaultdict(list)
        for row, (a, b) in enumerate(points):
            by_color[(a*x + b + y) % q].append(row)
        assert len(by_color) == q
        for color, rows in by_color.items():
            for a, b in combinations(rows, 2):
                slot = (a, b, color)
                assert slot not in seen
                seen.add(slot)
    return len(seen)


def audit_column_caps():
    cases = 0
    for c in range(2, 81):
        for n in range(c + 1, 5*c + 1):
            base, extra = divmod(n, c)
            # At fixed sum, moving one unit from a class at least two
            # larger than another decreases the sum of pair counts.
            minimum_pairs = (c-extra)*comb(base, 2) + extra*comb(base+1, 2)
            assert 2*c*minimum_pairs >= n*(n-c)
            cap = c*comb(n, 2)//minimum_pairs
            assert cap <= c*c + c*c*(c-1)//(n-c)
            cases += 1
    return cases


def audit_interval(c, q):
    area = c*c*(c-1)
    split = isqrt(area-1) + 1
    for d in (1, c, max(1, split-1), split, split+1):
        max_side = c*c + area//d + 1
        small_sides = len(range(c + 1, c + d))
        large_sides = len(range(q*q + 1, max_side + 1))
        assert 2*(small_sides + large_sides) == 2*(c*c - q*q + d + area//d)
        # Check both sides of the rounded cap, including its +1 after deletion.
        assert (max_side-1)*d <= c*c*(c+d-1) < max_side*d
    assert (split-1)**2 < area <= split**2
    finite_bound = 2*(split + area//split)
    assert (finite_bound - 2)**2 <= 16*area
    return 5


def main():
    total_columns = 0
    count = 0
    for c in range(2, 24):
        for r in range(1, c + 1):
            total_columns += audit_coloring(c, r)
            count += 1
    checked = sum(audit_thresholds(c) for c in range(2, 1_001))
    print(f"Verified {total_columns:,} columns in {count} constructed grids.")
    print(f"Verified {checked:,} strict threshold comparisons through 1,000 colors.")
    primes = (2, 3, 5, 7, 11, 13)
    affine_slots = sum(audit_affine_square(q) for q in primes)
    print(f"Verified {affine_slots:,} occupied pair slots in {len(primes)} affine squares.")
    print(f"Verified {audit_column_caps():,} balanced column caps.")
    interval_checks = sum(audit_interval(c, q) for c in range(2, 1001)
                          for q in primes if q <= c)
    print(f"Verified {interval_checks:,} integer cap and interval endpoints.")


if __name__ == "__main__":
    main()
