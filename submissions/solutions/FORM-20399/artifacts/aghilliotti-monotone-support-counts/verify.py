#!/usr/bin/env python3
"""Exhaustive small graph and formula controls, plus a late witness."""
from itertools import combinations, product
from math import lcm

from matrix_monotonicity import (
    congruence_gadget, from_edges, pair_congruences, power, recognize, sizes, unsat_classes,
)


def enumerate_powers(rows):
    n = len(rows)
    neighborhoods = [{j for j in range(n) if (row >> j) & 1} for row in rows]
    state = tuple(frozenset(row) for row in neighborhoods)
    seen = set()
    counts = []
    while True:
        counts.append(sum(map(len, state)))
        if state in seen:
            return (all(a <= b for a, b in zip(counts, counts[1:])),
                    all(a >= b for a, b in zip(counts, counts[1:])))
        seen.add(state)
        state = tuple(frozenset(v for u in row for v in neighborhoods[u]) for row in state)


def verify_graphs():
    checked = 0
    for n in range(4):
        for mask in range(1 << (n*n)):
            rows = tuple((mask >> (n*i)) & ((1 << n) - 1) for i in range(n))
            assert (recognize(rows), recognize(rows, False)) == enumerate_powers(rows)
            threshold = max(1, 6*n*n)
            residue_classes = pair_congruences(rows)
            for k in range(threshold, threshold + lcm(*range(1, n+1))):
                for i, row in enumerate(power(rows, k)):
                    for j in range(n):
                        assert bool(row & (1 << j)) == any(
                            k % modulus == residue for residue, modulus in residue_classes[n*i+j])
            checked += 1
    print(f"{checked} Boolean sign patterns, every ordered-pair tail residue and both monotonicities")


def satisfied(number, formula):
    return any(all(any(values[abs(x)-1] == (x > 0) for x in clause)
                   for clause in formula)
               for values in product((False, True), repeat=number))


def verify_formulas():
    checked = 0
    clauses = [(1,), (-1,), (2,), (-2,), (1, 2), (-1, 2), (1, -2), (-1, -2)]
    for n, formulas in (
        (0, [[], [()]]),
        (1, [[(1, -1)], [(1,), (-1,)]]),
        (2, [formula for size in range(0, 5) for formula in combinations(clauses, size)]),
        (3, [[(1, 1, -2), (2, -3), (3,)], [(1,), (-1,), (2, 3)], [(1, 2, 3), ()]]),
    ):
        for formula in formulas:
            expect_unsat = not satisfied(n, formula)
            classes = unsat_classes(n, formula)
            for increasing in (True, False):
                graph = congruence_gadget(classes, first_present=not increasing)
                assert recognize(graph, increasing) == expect_unsat, (graph, n, formula)
            checked += 1
    print(f"{checked} CNF reductions checked in both directions by independent truth tables")


def verify_boundary():
    # Last residue in each component is forbidden. The uncovered lengths
    # first occur when every residue is simultaneously -1.
    primes = (2, 3, 5, 7, 11, 13, 17)
    classes = [(r, p) for p in primes for r in range(p-1)]
    graph = congruence_gadget(classes)
    period = lcm(*primes)
    cutoff = 6*len(graph)**2
    assert period > cutoff
    counts = {k: sizes(power(graph, k)) for k in (1, 2, cutoff, period, period+1, period+2)}
    baseline = counts[1]
    assert counts == {1: baseline, 2: baseline+1, cutoff: baseline+1,
                      period: baseline+1, period+1: baseline, period+2: baseline+1}
    assert enumerate_powers(from_edges(2, [(0,1)])) == (False, True)
    assert enumerate_powers(congruence_gadget([(0,1)])) == (True, False)
    print(f"{len(graph)}-vertex late obstruction verified by exact powers at k={period}, {period+1}")


if __name__ == '__main__':
    verify_graphs()
    verify_formulas()
    verify_boundary()
