"""Check the explicit embedding and layer certificates by exact pair counts."""
from collections import Counter
from itertools import combinations, product
from pathlib import Path

ROOT = Path(__file__).resolve().parent


def local_target(n, s, index, extra_edges):
    target = Counter({e: index for e in combinations(range(n + s), 2) if e[0] < n})
    target.update(extra_edges)
    return target


def pairs(blocks):
    result = Counter()
    for block in blocks:
        assert len(set(block)) == 3
        result.update(combinations(sorted(block), 2))
    return result


def patch(n):
    blocks = [tuple(map(int, line.split())) for line in (ROOT / f"patch{n}.txt").read_text().splitlines()]
    star = ((n, n + 1), (n, n + 2), (n, n + 3), (n + 1, n + 4), (n + 1, n + 5))
    assert pairs(blocks) == local_target(n, 6, 1, star)
    return blocks


def six_points(n):
    relabelings = [range(6), (4, 2, 5, 0, 3, 1), (5, 3, 2, 0, 4, 1)]
    result = []
    for i, order in enumerate(relabelings):
        ids = list(range(i * n, (i + 1) * n)) + [3 * n + j for j in order]
        result.extend(tuple(ids[p] for p in triple) for triple in patch(n))
    return result


def fano():
    return [tuple((j + i) % 7 for j in (0, 1, 3)) for i in range(7)]


def hamilton_cycle(step, color):
    return [(i, (i + step) % 5, color) for i in range(5)]


def index_six_without_extra_pair():
    return 3 * hamilton_cycle(1, 5) + 3 * hamilton_cycle(2, 6) + list(combinations(range(5), 3))


def affine_plane():
    return [
        tuple(3 * x + (slope * x + offset) % 3 for x in range(3))
        for slope, offset in product(range(3), repeat=2)
    ] + [tuple(3 * x + y for y in range(3)) for x in range(3)]


def factors(order):
    half = order // 2
    modulus = order - 1
    for center in range(modulus):
        yield [(modulus, center)] + [
            ((center - step) % modulus, (center + step) % modulus)
            for step in range(1, half)
        ]


def eight_points():
    n = 11
    result = []
    # Double the STS(9) formed by the eight extra points and one old point.
    distinguished_lines = [line for line in affine_plane() if 0 in line]
    leave_matching = [tuple(p for p in line if p != 0) for line in distinguished_lines]
    local = distinguished_lines.copy()
    for point, matching in enumerate(factors(10)):
        local.extend((point, 9 + a, 9 + b) for a, b in matching)
    for group, matching in enumerate(factors(8)):
        ids = {0: group * n}
        for (a, b), (c, d) in zip(leave_matching, matching):
            ids[a] = 7 * n + c
            ids[b] = 7 * n + d
        ids.update({9 + i: group * n + i + 1 for i in range(10)})
        result.extend(tuple(ids[p] for p in triple) for triple in local)
    return result


def star_patch():
    old_then_extra = [2, 4, 5, 7, 8, 1, 0, 3, 6]
    rename = {point: i for i, point in enumerate(old_then_extra)}
    return [
        tuple(rename[p] for p in triple)
        for triple in affine_plane()
        if set(triple) != {0, 3, 6}
    ]


def index_two_without_extra_pairs():
    return sum((hamilton_cycle(1 + (color >= 7), color) for color in range(5, 9)), [])


def embed_local(blocks, n, old_group, extra_labels):
    ids = list(range(old_group * n, (old_group + 1) * n)) + extra_labels
    return [tuple(ids[p] for p in triple) for triple in blocks]


def two_points(group_count, index):
    result = []
    residue = index % 6
    layers = (index - residue) // 6
    extra_pairs = (index - group_count * residue) // 6
    assert group_count % 6 == 1 and residue in (1, 5) and 0 <= extra_pairs <= layers
    for group in range(group_count):
        use_pair = extra_pairs if group == 0 else 0
        local = (residue + 6 * use_pair) * fano() + (layers - use_pair) * index_six_without_extra_pair()
        result.extend(embed_local(local, 5, group, [5 * group_count, 5 * group_count + 1]))
    return result


def four_points(group_count, index):
    floor = max(0, (group_count - index) // 2)
    centers = [floor] * 4
    centers[0] += group_count - sum(centers)
    assert min(centers) >= floor
    extras = list(range(5 * group_count, 5 * group_count + 4))
    group = 0
    result = []
    local = star_patch() + ((index - 1) // 2) * index_two_without_extra_pairs()
    for center, count in enumerate(centers):
        order = [extras[center]] + [point for i, point in enumerate(extras) if i != center]
        for _ in range(count):
            result.extend(embed_local(local, 5, group, order))
            group += 1
    for i, count in enumerate(centers):
        triangle = tuple(point for j, point in enumerate(extras) if i != j)
        result.extend([triangle] * (count + (index - group_count) // 2))
    return result


def check_embedding(m, n, s, index, new_blocks):
    target = Counter({
        (a, b): index
        for a, b in combinations(range(m * n + s), 2)
        if b >= m * n or a // n == b // n
    })
    assert pairs(new_blocks) == target
    input_gdd = []
    group_blocks = [(0, 1, 2)] if m == 3 else fano()
    for a, b, c in group_blocks:
        input_gdd.extend((a * n + i, b * n + j, c * n + ((i + j) % n)) for i, j in product(range(n), repeat=2))
    completed = input_gdd * index + new_blocks
    assert pairs(completed) == Counter({pair: index for pair in combinations(range(m * n + s), 2)})
    print(f"m={m}, n={n}, lambda={index}, s={s}: exact pair coverage on {len(completed)} triples")


if __name__ == "__main__":
    assert pairs(fano()) == local_target(5, 2, 1, [(5, 6)])
    assert pairs(index_six_without_extra_pair()) == local_target(5, 2, 6, [])
    assert pairs(star_patch()) == local_target(5, 4, 1, [(5, 6), (5, 7), (5, 8)])
    assert pairs(index_two_without_extra_pairs()) == local_target(5, 4, 2, [])
    check_embedding(3, 5, 6, 1, six_points(5))
    check_embedding(3, 11, 6, 1, six_points(11))
    check_embedding(7, 5, 2, 7, two_points(7, 7))
    check_embedding(7, 5, 2, 13, two_points(7, 13))
    check_embedding(7, 5, 4, 5, four_points(7, 5))
    check_embedding(7, 11, 8, 1, eight_points())
