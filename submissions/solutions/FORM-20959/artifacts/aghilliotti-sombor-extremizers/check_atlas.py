"""Independent exact controls with nauty's geng and labelg."""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from functools import cmp_to_key
from itertools import combinations
from math import isqrt
from pathlib import Path
import subprocess

from exact import all_optima, graph_labels


def order_pairs(n):
    return [(i, j) for j in range(n) for i in range(j)]


def decode(g6):
    n = ord(g6[0]) - 63
    bits = ''.join(f'{ord(x)-63:06b}' for x in g6[1:])
    return tuple(sorted(pair for pair, bit in zip(order_pairs(n), bits) if bit == '1'))


def encode(n, edges):
    bits = ''.join('1' if pair in edges else '0' for pair in order_pairs(n))
    bits += '0' * (-len(bits) % 6)
    return chr(n+63) + ''.join(chr(63+int(bits[i:i+6],2)) for i in range(0,len(bits),6))


def canonical_graphs(nauty, n, collection):
    data = ''.join(encode(n, frozenset(edges))+'\n' for edges in collection)
    run = subprocess.run([nauty/'labelg', '-q'], input=data, text=True, check=True, capture_output=True)
    return set(run.stdout.splitlines())


def domination(n, edges):
    balls = [{v} for v in range(n)]
    for a, b in edges:
        balls[a].add(b)
        balls[b].add(a)
    for size in range(1, n + 1):
        if any(len(set().union(*(balls[i] for i in S))) == n
               for S in combinations(range(n), size)):
            return size


def terms(n, edges):
    counts = Counter()
    degree = Counter(i for edge in edges for i in edge)
    for a, b in edges:
        p, q = degree[a], degree[b]
        value = p*p + p*q + q*q
        r, multiplier, trial = value, 1, 2
        while trial * trial <= r:
            while r % (trial * trial) == 0:
                r //= trial * trial
                multiplier *= trial
            trial += 1
        counts[r] += multiplier
    return tuple(sorted(counts.items()))


def compare_fixed_precision(left, right):
    if left == right:
        return 0
    def interval(cost):
        floors = [(c, isqrt(r << 160)) for r, c in cost]
        return sum(c*f for c, f in floors), sum(c*(f+1) for c, f in floors)
    a, b = interval(left)
    c, d = interval(right)
    if a > d:
        return 1
    if c > b:
        return -1
    raise ArithmeticError('Independent comparison interval is inconclusive')


def check(nauty, max_n):
    groups = graphs_checked = 0
    for n in range(3, max_n+1):
        for excess in (1, 2):
            computed = all_optima(n, excess)
            if n + excess - 1 > n*(n-1)//2:
                assert not computed
                continue
            run = subprocess.run([nauty/'geng','-cq',str(n),str(n+excess-1)],
                                 text=True, capture_output=True, check=True)
            buckets = defaultdict(list)
            for data in run.stdout.splitlines():
                edges = decode(data)
                buckets[domination(n, edges)].append((terms(n, edges), edges))
            for gamma in range(1, n+1):
                expected = buckets.get(gamma)
                actual = computed.get(gamma)
                if expected is None:
                    assert actual is None
                    continue
                assert actual is not None
                for opt, goal in zip(actual, (min, max)):
                    target = goal((cost for cost, _ in expected), key=cmp_to_key(compare_fixed_precision))
                    assert opt.cost == target, ((n, gamma, excess), opt.cost, target)
                    expected_graphs = canonical_graphs(nauty,n,(e for c,e in expected if c == target))
                    actual_graphs = canonical_graphs(nauty,n,graph_labels(opt))
                    assert expected_graphs == actual_graphs, (n, gamma, excess, expected_graphs, actual_graphs)
                groups += 1
                graphs_checked += len(expected)
                print(n, gamma, excess, len(expected), flush=True)
    print(groups, "parameter classes and", graphs_checked, "unlabeled graphs passed.")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("nauty_dir", type=Path)
    parser.add_argument("--max-n", default=7, type=int)
    args = parser.parse_args()
    check(args.nauty_dir, args.max_n)
