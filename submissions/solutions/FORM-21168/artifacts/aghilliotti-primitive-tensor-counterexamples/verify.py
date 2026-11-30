#!/usr/bin/env python3
"""Exact tensor-support verification."""
from itertools import combinations


def image(rules, indices):
    return {output for first, second, output in rules
            if first in indices and second in indices}


def local_degree(rules, root, board):
    support = {root}
    history = set()
    while frozenset(support) not in history:
        history.add(frozenset(support))
        support = image(rules, support)
        if support == board:
            return len(history)
    return None


def gap_rules(n):
    return ([(j, j, i) for j in range(n - 1) for i in (0, 1)]
            + [(n - 1, n - 1, i) for i in range(n)]
            + [(0, i - 1, i) for i in range(2, n)])


def main():
    for n in range(4, 65):
        board = set(range(n))
        rules = gap_rules(n)
        assert [local_degree(rules, j, board) for j in sorted(board)] == (
            [n - 1] * (n - 1) + [1]
        )

    board = {0, 1, 2}
    rules = [(0, 0, i) for i in board] + [(1, 1, 2), (2, 2, 1), (1, 2, 0)]
    for size in (1, 2):
        for values in combinations(sorted(board), size):
            indices = set(values)
            assert image(rules, indices) - indices
    assert [local_degree(rules, j, board) for j in sorted(board)] == [1, None, None]
    print("gap family checked at dimensions 4–64; irreducible cycle checked")


if __name__ == "__main__":
    main()
