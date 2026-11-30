"""Construct and check ordered subwalks and the sharpness examples."""

from collections import defaultdict
from itertools import product
from math import lcm
from random import Random


def selected_walk(vertices, indices):
    current = vertices[0]
    previous = -1
    for i in indices:
        assert previous < i < len(vertices) - 1
        assert current == vertices[i]
        current = vertices[i + 1]
        previous = i
    assert current == vertices[-1]


def cycle_groups(vertices, n):
    groups = defaultdict(list)
    for start in range(0, len(vertices) - n, n):
        length = next(
            length
            for length in range(1, n + 1)
            if any(
                vertices[i] == vertices[i + length]
                for i in range(start, start + n + 1 - length)
            )
        )
        a = next(
            i
            for i in range(start, start + n + 1 - length)
            if vertices[i] == vertices[i + length]
        )
        cycle = tuple(vertices[a : a + length])
        assert len(set(cycle)) == length
        groups[cycle, a % length].append(a)
    return groups


def shortest_profiles(vertices, edge_indices, cycle_length, reverse=False):
    boundary = vertices[-1 if reverse else 0]
    routes = {(boundary, 0): ()}
    for i in edge_indices:
        u, v = vertices[i : i + 2]
        if reverse:
            u, v = v, u
        updates = {}
        for phase in range(cycle_length):
            old = routes.get((u, phase))
            if old is not None:
                key = (v, (phase + 1) % cycle_length)
                new = old + (i,)
                if key not in routes or len(new) < len(routes[key]):
                    updates[key] = new
        routes.update(updates)
    return routes


def upper_witness(vertices, n):
    target = n * (n - 1)
    length = len(vertices) - 1
    assert length > target and (length - target) % lcm(*range(1, n + 1)) == 0
    matching = [
        (cycle, starts)
        for (cycle, _), starts in cycle_groups(vertices, n).items()
        if len(starts) >= 2 * (target // len(cycle)) + 2
    ]
    if not matching:
        raise ValueError("walk does not yet have enough matched copies")
    cycle, starts = max(matching, key=lambda item: len(item[0]))
    size = len(cycle)
    left = shortest_profiles(vertices, range(starts[0] + size), size)
    right = shortest_profiles(vertices, range(length - 1, starts[-1] - 1, -1), size, True)
    options = [
        (left[v, phase], tuple(reversed(right[v, (length - phase) % size])), j)
        for j, v in enumerate(cycle)
        for phase in range(size)
        if (v, phase) in left and (v, (length - phase) % size) in right
    ]
    prefix, suffix, rotation = min(options, key=lambda option: len(option[0]) + len(option[1]))
    used = len(prefix) + len(suffix)
    assert used + 1 <= 2 * (n - size) * size + size * size
    assert (target - used) % size == 0 and used <= target
    middle = []
    for i in range((target - used) // size):
        first, second = starts[1 + 2 * i : 3 + 2 * i]
        middle.extend(range(first + rotation, first + size))
        middle.extend(range(second, second + rotation))
    result = prefix + tuple(middle) + suffix
    assert len(result) == target
    selected_walk(vertices, result)
    return size


def lower_witness(n, difference):
    target = n * (n - 1) - 1
    vertices = [0]
    if difference % n == 0:
        for loop in range(n - 1, 0, -1):
            for _ in range(n - 1):
                vertices.append((vertices[-1] + 1) % n)
            assert vertices[-1] == loop
            vertices.append(loop)
    while len(vertices) - 1 < target + difference:
        vertices.append((vertices[-1] + 1) % n)
    return vertices


def has_ordered_subwalk(vertices, target, n):
    reachable = [0] * n
    reachable[vertices[0]] = 1
    keep = (1 << (target + 1)) - 1
    for u, v in zip(vertices, vertices[1:]):
        reachable[v] |= (reachable[u] << 1) & keep
    return bool(reachable[vertices[-1]] & (1 << target))


def exercise_upper():
    rng = Random(20781)
    cases = 0
    used = set()
    for n in range(2, 11):
        target = n * (n - 1)
        period = lcm(*range(1, n + 1))
        length = target + ((100_000 + period - 1) // period) * period
        for cycle_size in range(1, n + 1):
            for _ in range(2):
                cycle = rng.sample(range(n), cycle_size)
                rotations = rng.randrange(cycle_size)
                core = cycle[rotations:] + cycle[:rotations]
                a = [rng.randrange(n) for _ in range(rng.randrange(30))]
                b = [rng.randrange(n) for _ in range(rng.randrange(30))]
                core_length = length + 1 - len(a) - len(b)
                vertices = a + [core[i % cycle_size] for i in range(core_length)] + b
                used.add(upper_witness(vertices, n))
                cases += 1
    assert used == set(range(1, 11))
    return cases


def exercise_small():
    cases = 0
    for n, target, length in ((2, 2, 4), (3, 6, 12)):
        for suffix in product(range(n), repeat=length):
            assert has_ordered_subwalk((0,) + suffix, target, n)
            cases += 1
    return cases


if __name__ == "__main__":
    lower_count = 0
    for n in range(2, 37):
        for difference in range(1, 3 * n + 1):
            witness = lower_witness(n, difference)
            target = n * (n - 1) - 1
            assert len(witness) - 1 == target + difference
            assert not has_ordered_subwalk(witness, target, n)
            lower_count += 1
    print(f"{lower_count} exact lower-bound word checks")
    print(f"{exercise_small()} exhaustive small-order upper-bound checks")
    print(f"{exercise_upper()} long explicit upper-bound constructions, all cycle lengths 1–10")
