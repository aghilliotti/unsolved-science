"""Compare the overlap formula with full joint-frame inversion over the rationals."""

from collections import defaultdict
from fractions import Fraction
from itertools import combinations, product
from random import Random


def subsets(frame):
    frame = tuple(frame)
    for size in range(len(frame) + 1):
        for points in combinations(frame, size):
            yield frozenset(points)


def overlap(points, index):
    return frozenset(point[index] for point in points)


def restrict(points, shared, index):
    return frozenset(point for point in points if point[index] in shared)


def join(a, b):
    return frozenset((x, y, z) for x, y in a for v, z in b if y == v)


def direct(left, right, frame):
    def q(qset, masses):
        return sum(value for collection, value in masses.items() if qset <= collection)

    commonality = {}
    for collection in subsets(frame):
        a = frozenset((x, y) for x, y, _ in collection)
        b = frozenset((y, z) for _, y, z in collection)
        S = overlap(a, 1)
        denominator = sum(value for right_set, value in right.items() if S <= overlap(right_set, 0))
        commonality[collection] = q(a, left) * q(b, right) / denominator if denominator > 0 else 0
    return {k: sum((-1)**(len(B) - len(k)) * mass for B, mass in commonality.items() if k <= B)
            for k in commonality if k}


def local(left, right, right_frame):
    result = defaultdict(Fraction)
    covers = {U: sum(value for b, value in right.items() if U <= overlap(b, 0))
              for U in subsets(overlap(right_frame, 0))}
    for a0, left_mass in left.items():
        S0 = overlap(a0, 1)
        for S in subsets(S0):
            if not S:
                continue
            a = restrict(a0, S, 1)
            for new_part in subsets(S0 - S):
                U=S | new_part
                if covers[U] <= 0:
                    continue
                coefficient = (-1)**len(new_part) * left_mass / covers[U]
                for b0, right_mass in right.items():
                    if U <= overlap(b0, 0):
                        b = restrict(b0, S, 0)
                        result[join(a,b)] += coefficient * right_mass
    return result


def normalized(assignments):
    total = sum(assignments.values())
    assert total != 0
    return {focal: mass/total for focal, mass in assignments.items() if mass}


def f_composition(left, right, right_frame):
    output = defaultdict(Fraction)
    for a, left_weight in left.items():
        S = overlap(a, 1)
        exact = {b: mass for b, mass in right.items() if overlap(b, 0) == S}
        right_total = sum(exact.values())
        if right_total > 0:
            for b, weight in exact.items():
                output[join(a, b)] += left_weight * weight / right_total
        elif right_total == 0:
            output[join(a, restrict(right_frame, S, 0))] += left_weight
    return output


def examples():
    x = y = z = range(2)
    right_frame = frozenset(product(y, z))
    right = {frozenset(focal): Fraction(1, 3) for focal in (
        [(0, 0), (0, 1)], [(1, 1)], [(0, 0), (0, 1), (1, 0)]
    )}

    # The vacuous full overlap exposes the intermediate right conditional.
    conditional = local({frozenset(product(range(1), y)): Fraction(1)}, right, right_frame)
    assert normalized(conditional)[frozenset({(0, 1, 0)})] == -Fraction(1, 2)

    zero_fiber = {frozenset(product(x, [0])): Fraction(1)}
    equal = normalized(local(zero_fiber, right, right_frame))
    assert equal == f_composition(zero_fiber, right, right_frame)
    assert equal == {frozenset(product(x, [0], z)): Fraction(1)}

    one_fiber = {frozenset(product(x, [1])): Fraction(1)}
    unequal_d = normalized(local(one_fiber, right, right_frame))
    unequal_f = f_composition(one_fiber, right, right_frame)
    assert unequal_d == {frozenset(product(x, [1], [value])): Fraction(1, 2) for value in z}
    assert unequal_f == {frozenset(product(x, [1], [1])): Fraction(1)}
    print('Signed intermediate conditional and both proper output examples checked.')


def random_mass(frame, rng, signed):
    nonempty = list(subsets(frame))[1:]
    support = rng.sample(nonempty, rng.randint(1, len(nonempty)))
    coins = [rng.randint(-9 if signed else 1, 11) for _ in support]
    while sum(coins) == 0:
        coins[-1] = rng.randint(1, 11)
    return {k: Fraction(v, sum(coins)) for k,v in zip(support, coins) if v}


if __name__ == '__main__':
    examples()
    rng = Random(20261130)
    for dims in ((2, 2, 2), (2, 3, 1), (1, 3, 2), (2, 1, 2), (1, 2, 3)):
        X, Y, Z = map(range, dims)
        left_frame=list(product(X, Y))
        right_frame=list(product(Y, Z))
        frame=list(product(X, Y, Z))
        for i in range(50):
            m0=random_mass(left_frame,rng,i>=25)
            m1=random_mass(right_frame,rng,i>=25)
            a=direct(m0,m1,frame)
            b=local(m0,m1,right_frame)
            assert {k: v for k, v in a.items() if v} == {k: v for k, v in b.items() if v}, (dims, i)
        print(dims, '50 raw mass checks passed')
