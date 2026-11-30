"""Construct the grid colorings and verify the row-pair certificates."""

from collections import defaultdict
from fractions import Fraction
from itertools import combinations, islice
from math import comb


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


if __name__ == "__main__":
    main()
