"""Classify the finitely many saturated-degree templates by leading index terms."""
from collections import Counter
from itertools import combinations, combinations_with_replacement

from exact import coefficients_sum, compare, radical

def partitions(total, parts):
    if total == 0:
        yield (0,) * parts
    elif parts:
        for active in range(1, min(total, parts)+1):
            for sizes in combinations_with_replacement(range(1,total+1),active):
                if sum(sizes) == total:
                    yield (0,)*(parts-active) + sizes

def all_candidates(gamma, r):
    for z in range(r+1):
        for units in partitions(r-z,gamma-1):
            outsiders = [[-i-1, list(range(sum(units[:i])+i, sum(units[:i+1])+i+1))]
                         for i in range(gamma-1)]
            mandatory = sum(len(group) for _, group in outsiders)
            neighbor_count = mandatory + 2*z
            extra_options = tuple(combinations(range(neighbor_count),2))
            for edges_at_root in combinations(extra_options,z):
                elsewhere = [
                    *((u,v) for u, group in outsiders for v in group),
                    *edges_at_root,
                ]
                counts = Counter(v for e in elsewhere for v in e)
                degrees = {v:counts[v] + (v >= 0) for v in counts}
                roots = Counter(degrees[v] for v in degrees if v>=0)
                constant2 = coefficients_sum(((1,sum(c*(t-1) for t,c in roots.items())),), *(
                    tuple((rad, 2*coefficient) for rad,coefficient in radical(degrees[a], degrees[b]))
                    for a,b in elsewhere))
                yield constant2, edges_at_root, outsiders


def is_claimed_winner(edges, outsiders, gamma, r):
    if len(edges) != r or any(len(group) != 1 for _, group in outsiders):
        return False
    support = {group[0] for _, group in outsiders}
    incidence = Counter(v for edge in edges for v in edge)
    if len(set(incidence) & support) != min(gamma - 1, r + 1):
        return False
    if r == 1:
        return True
    centers = [v for v, degree in incidence.items() if degree == 2]
    return bool(centers) and (gamma == 1 or centers[0] in support)


def check():
    for r in (1, 2):
        for gamma in range(1, 6):
            rows = list(all_candidates(gamma, r))
            good = [constant2 for constant2, edges, groups in rows
                    if is_claimed_winner(edges, groups, gamma, r)]
            assert good and len(set(good)) == 1
            target = good[0]
            for constant2, edges, groups in rows:
                if not is_claimed_winner(edges, groups, gamma, r):
                    # Leading comparison value is constant2/2; gap is >1.
                    assert compare(target, coefficients_sum(constant2, ((1, 2),))) > 0
            print(r, gamma, len(rows), len(good), target)


if __name__ == '__main__':
    check()
