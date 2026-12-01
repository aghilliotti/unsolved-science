"""Check the finite four-leaf witnesses by enumerating the edges of each clique."""

from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import comb


def verify(m):
    center = range(3 * m)
    leaves = [range(j * m, (j + 1) * m) for j in range(3, 7)]
    blocks = [tuple(center) + tuple(leaf) for leaf in leaves]
    edges = set().union(*(set(combinations(block, 2)) for block in blocks))

    # The witnesses are mutually incompatible in a covering clique.
    witness_edges = [(0, leaf.start) for leaf in leaves]
    assert all(edge in edges for edge in witness_edges)
    assert all((left[1], right[1]) not in edges
               for left, right in combinations(witness_edges, 2))

    patterns = {
        (2, 1): Fraction(3 * m * m + 15 * m, 2),
        (2, 2): Fraction(3 * m * m + 3 * m, 2),
        (3, 2): Fraction(m * m - 7 * m, 2),
    }
    loads = dict.fromkeys(edges, Fraction(0))
    for (inner, outer), total in patterns.items():
        assert total >= 0
        if not total:
            continue
        multiplicity = Counter()
        for leaf in leaves:
            leaf_choices = list(combinations(leaf, outer))
            for head in combinations(center, inner):
                for tail in leaf_choices:
                    multiplicity.update(combinations(head + tail, 2))
        copies = len(leaves) * comb(len(center), inner) * comb(m, outer)
        for edge, count in multiplicity.items():
            loads[edge] += Fraction(count, copies) * total

    assert all(load == 1 for load in loads.values())
    partition_bound = sum(patterns.values())
    assert partition_bound == Fraction(7 * m * m + 11 * m, 2)
    assert partition_bound / 4 > Fraction((7 * m) ** 2, 56)
    print(f"m={m}: four-clique cover certificate, {len(edges)} edges of weight one")


if __name__ == "__main__":
    for leaf_size in (7, 8):
        verify(leaf_size)
