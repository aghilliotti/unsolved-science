#!/usr/bin/env python3
"""Exact frontier computation for bounded-height rectangular islands."""
from argparse import ArgumentParser
from itertools import product


def layers(column, height):
    """Get (level, first row, last row) for each maximal vertical run."""
    intervals = {}
    for level in range(1, height + 1):
        start = None
        for row, value in enumerate((*column, 0)):
            if value >= level:
                if start is None:
                    start = row
            elif start is not None:
                intervals[level, start, row - 1] = level in column[start:row]
                start = None
    return intervals


def compatible(left, right):
    """Distinct runs of the same level cannot meet diagonally or by a side."""
    for level, left_start, left_end in left:
        for other_level, right_start, right_end in right:
            touches = left_start <= right_end + 1 and right_start <= left_end + 1
            if level == other_level and touches and (left_start, left_end) != (right_start, right_end):
                return False
    return True


def transfer_system(rows, height):
    profiles = tuple(product(range(1, height + 1), repeat=rows))
    profile_layers = [layers(profile, height) for profile in profiles]
    transitions = []
    for left in profile_layers:
        transitions.append([
            (j, frozenset(left.keys() - right.keys()), frozenset(run for run, active in right.items() if active))
            for j, right in enumerate(profile_layers) if compatible(left, right)
        ])
    scores = {
        (j, frozenset(run for run, active in runs.items() if active)): 0
        for j, runs in enumerate(profile_layers)
    }
    return transitions, scores


def advance(transitions, scores, count):
    for _ in range(count):
        next_scores = {}
        for (i, active), score in scores.items():
            for j, ended, now_active in transitions[i]:
                key = (j, active.difference(ended).union(now_active))
                candidate = score + len(active.intersection(ended))
                next_scores[key] = max(next_scores.get(key, -1), candidate)
        scores = next_scores
    return scores


def finish(scores):
    return max(score + len(active) for (_, active), score in scores.items())


def maximum_islands(rows, columns, height):
    """Return the maximum island count on a nonempty grid of height range [1,h]."""
    if min(rows, columns, height) < 1:
        raise ValueError("rows, columns, and height need to be positive")
    rows, columns = sorted((rows, columns))
    height = min(height, rows + columns - 1)
    transitions, start = transfer_system(rows, height)
    return finish(advance(transitions, start, columns - 1))


def verify_period(rows, step, initial, residue_values, support_size):
    """Certify all lengths from 4 onward by monotonicity of four transitions."""
    transitions, start = transfer_system(rows, 3)
    assert tuple(finish(advance(transitions, start, n - 1)) for n in (1, 2, 3)) == initial
    at_four = advance(transitions, start, 3)
    at_eight = advance(transitions, at_four, 4)
    assert all(key in at_four and score <= at_four[key] + step for key, score in at_eight.items())
    for residue, expected in enumerate(residue_values):
        upper = advance(transitions, at_four, residue)
        lower = upper
        while lower:
            later = advance(transitions, lower, 4)
            retained = {
                key: score for key, score in lower.items()
                if later.get(key, -1) >= score + step
            }
            if len(retained) == len(lower):
                break
            lower = retained
        assert len(lower) == support_size
        assert finish(upper) == finish(lower) == expected


def exhaustive(rows, columns, height):
    """Independent direct test of the island definition on tiny boards."""
    rectangles = []
    for top in range(rows):
        for bottom in range(top, rows):
            for left in range(columns):
                for right in range(left, columns):
                    inside, boundary = [], []
                    for row in range(max(top - 1, 0), min(bottom + 2, rows)):
                        for col in range(max(left - 1, 0), min(right + 2, columns)):
                            cell = row * columns + col
                            if top <= row <= bottom and left <= col <= right:
                                inside.append(cell)
                            else:
                                boundary.append(cell)
                    rectangles.append((inside, boundary))
    return max(
        sum(min(values[i] for i in inside) > max((values[i] for i in boundary), default=0)
            for inside, boundary in rectangles)
        for values in product(range(1, height + 1), repeat=rows * columns)
    )


def verify():
    small = [(1, 5, 3), (2, 3, 4), (2, 4, 3), (3, 3, 3), (3, 4, 2), (4, 4, 2)]
    for shape in small:
        assert maximum_islands(*shape) == exhaustive(*shape), shape
    assert maximum_islands(4, 4, 3) == 9
    assert maximum_islands(4, 5, 3) == 11
    verify_period(4, 7, (4, 5, 8), (9, 11, 12, 15), 120)
    verify_period(5, 9, (5, 7, 10), (11, 14, 16, 19), 380)
    print("All exact island-count checks passed.")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("rows", nargs="?", type=int)
    parser.add_argument("columns", nargs="?", type=int)
    parser.add_argument("height", nargs="?", type=int)
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    if args.verify:
        verify()
    elif None in (args.rows, args.columns, args.height):
        parser.error("provide rows, columns, height, or --verify")
    else:
        print(maximum_islands(args.rows, args.columns, args.height))
