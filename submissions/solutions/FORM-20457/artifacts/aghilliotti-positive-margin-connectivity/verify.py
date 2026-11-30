#!/usr/bin/env python3
"""Exact positive-margin tests for allowed-cell patterns in two-way tables."""

import argparse
from collections import defaultdict
from itertools import combinations, combinations_with_replacement, product


def basic_moves(rows, cols, edges):
    index = {e: i for i, e in enumerate(edges)}
    for r, s in combinations(range(rows), 2):
        for c, d in combinations(range(cols), 2):
            rectangle = ((r, c), (s, d), (r, d), (s, c))
            if all(e in index for e in rectangle):
                a, b, p, q = (index[e] for e in rectangle)
                yield (a, b), (p, q)
                yield (p, q), (a, b)


def long_induced_cycles(rows, cols, edges):
    """Yield (vertices, first alternating matching, second matching)."""
    for k in range(3, min(rows, cols) + 1):
        for rs in combinations(range(rows), k):
            for cs in combinations(range(cols), k):
                neighbors = {v: [] for v in (*rs, *(rows + c for c in cs))}
                for i, (r, c) in enumerate(edges):
                    if r in rs and c in cs:
                        neighbors[r].append((rows + c, i))
                        neighbors[rows + c].append((r, i))
                if any(len(nbrs) != 2 for nbrs in neighbors.values()):
                    continue
                start = rs[0]
                previous, current = start, neighbors[start][0][0]
                tour = [neighbors[start][0][1]]
                while current != start:
                    nxt, edge = next((v, e) for v, e in neighbors[current] if v != previous)
                    tour.append(edge)
                    previous, current = current, nxt
                if len(tour) == 2 * k:
                    yield frozenset(neighbors), tuple(tour[::2]), tuple(tour[1::2])


def minimal_covers(outside, rows, edges):
    incident = [tuple(i for i, (r, c) in enumerate(edges) if v in (r, rows + c))
                for v in outside]
    covers = {frozenset(choices) for choices in product(*incident)}
    for cover in sorted(covers, key=lambda s: (len(s), tuple(sorted(s)))):
        if all(any(set(options) & cover == {i} for options in incident) for i in cover):
            yield cover


def table(size, matching, padding=()):
    out = [0] * size
    for i in (*matching, *padding):
        out[i] += 1
    return tuple(out)


def neighbors(a, moves):
    for minus, plus in moves:
        if not all(a[i] for i in minus):
            continue
        out = list(a)
        for i in minus:
            out[i] -= 1
        for i in plus:
            out[i] += 1
        yield tuple(out)


def component(start, moves):
    seen = {start}
    pending = [start]
    while pending:
        a = pending.pop()
        yield a
        for b in neighbors(a, moves):
            if b not in seen:
                seen.add(b)
                pending.append(b)


def reachable(start, target, moves):
    return any(a == target for a in component(start, moves))


def obstruction(rows, cols, edges):
    """Return a padded alternating-cycle pair that the basic moves cannot connect."""
    vertices = frozenset(range(rows + cols))
    moves = tuple(basic_moves(rows, cols, edges))
    for cycle, first, second in long_induced_cycles(rows, cols, edges):
        for pad in minimal_covers(vertices - cycle, rows, edges):
            a = table(len(edges), first, pad)
            b = table(len(edges), second, pad)
            if not reachable(a, b, moves):
                assert sum(a) == sum(b) <= rows + cols - 3
                return a, b
    return None


def margins(rows, cols, edges, t):
    totals = [0] * (rows + cols)
    for (r, c), value in zip(edges, t):
        totals[r] += value
        totals[rows + c] += value
    return tuple(totals)


def exhaustive_failure(rows, cols, edges, states):
    """Independent test based on every state, grouped by margins."""
    fibers = defaultdict(set)
    for t in states:
        m = margins(rows, cols, edges, t)
        if all(m):
            fibers[m].add(t)
    for fiber in fibers.values():
        remaining = fiber.copy()
        queue = [remaining.pop()]
        while queue and remaining:
            before = queue.pop()
            adjacent = []
            for after in remaining:
                diffs = [b - a for a, b in zip(before, after) if a != b]
                if sorted(diffs) == [-1, -1, 1, 1]:
                    adjacent.append(after)
            remaining.difference_update(adjacent)
            queue.extend(adjacent)
        if remaining:
            return True
    return False


def unbounded_states(num_edges, rows, cols):
    for n in range(max(rows, cols), rows + cols - 2):
        for entries in combinations_with_replacement(range(num_edges), n):
            yield table(num_edges, entries)


def has_isolate(rows, cols, edges):
    return not all(margins(rows, cols, edges, (1,) * len(edges)))


def verify():
    counts = []
    for rows, cols in ((3, 3), (3, 4)):
        grid = tuple(product(range(rows), range(cols)))
        count = 0
        for mask in range(1 << len(grid)):
            edges = tuple(e for i, e in enumerate(grid) if mask >> i & 1)
            predicted = obstruction(rows, cols, edges) is not None
            brute = exhaustive_failure(rows, cols, edges,
                                       unbounded_states(len(edges), rows, cols))
            assert predicted == brute
            bounded = exhaustive_failure(rows, cols, edges, product(range(2), repeat=len(edges)))
            assert bounded == (not has_isolate(rows, cols, edges)
                               and bool(list(long_induced_cycles(rows, cols, edges))))
            count += 1
        counts.append(count)
    print(f"Exhaustive comparisons: {counts[0]} 3×3 patterns and {counts[1]} 3×4 patterns.")

    edges = tuple((r, c) for r in range(4) for c in range(4) if r != c)
    assert len(list(long_induced_cycles(4, 4, edges))) == 4
    assert obstruction(4, 4, edges) is None
    assert exhaustive_failure(4, 4, edges, product(range(2), repeat=len(edges)))
    print("4×4 with forbidden diagonal passes unbounded testing and fails at unit bounds.")

    cycle_edges = ((0, 0), (0, 1), (1, 1), (1, 2), (2, 0), (2, 2))
    assert has_isolate(4, 3, cycle_edges)
    assert not exhaustive_failure(4, 3, cycle_edges,
                                  product(range(2), repeat=len(cycle_edges)))
    attached_edges = cycle_edges + ((3, 0), (3, 1))
    capacities = (1, 2, 3, 1, 2, 1, 2, 3)
    assert exhaustive_failure(4, 3, attached_edges,
                              product(*(range(c + 1) for c in capacities)))
    print("Isolated rows give no positive fibers. Unequal finite capacities can freeze attachments.")

    for rows, cols in ((3, 3), (3, 7), (6, 4), (8, 9)):
        six = {(0, 0), (0, 1), (1, 1), (1, 2), (2, 2), (2, 0)}
        edges = tuple(sorted(six | {(r, 0) for r in range(3, rows)}
                             | {(0, c) for c in range(3, cols)}))
        a, b = obstruction(rows, cols, edges)
        assert sum(a) == sum(b) == rows + cols - 3
        assert not list(basic_moves(rows, cols, edges))
    print("C6 with attached leaves hits the sharp cutoff.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--verify", action="store_true", help="run the finite census")
    mode.add_argument("--pattern", nargs="+", metavar="ROW",
                      help="allowed-cell pattern as equal-length strings of 0s and 1s")
    args = parser.parse_args()
    if args.verify:
        verify()
        return
    rows, cols = len(args.pattern), len(args.pattern[0])
    if cols == 0 or any(len(row) != cols or set(row) - {"0", "1"} for row in args.pattern):
        parser.error("each row must have the same positive length and contain only 0s or 1s")
    edges = tuple((r, c) for r, row in enumerate(args.pattern)
                  for c, cell in enumerate(row) if cell == "1")
    if has_isolate(rows, cols, edges):
        print("The pattern has no positive-margin fiber.")
        return
    cycle = next(long_induced_cycles(rows, cols, edges), None)
    print("All bounded positive-margin fibers connected:", cycle is None)
    failure = obstruction(rows, cols, edges)
    print("All unbounded positive-margin fibers connected:", failure is None)
    if failure is not None:
        print("Allowed cells (zero-based indices):", edges)
        print("Disconnected tables:", failure[0], "and", failure[1])


if __name__ == "__main__":
    main()
