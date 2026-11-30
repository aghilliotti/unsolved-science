"""Reproduce the signed-cactus counterexample and bouquet comparisons."""

from collections import Counter
from fractions import Fraction
from itertools import combinations_with_replacement, product
from math import isqrt
from random import Random


def leading_minors(matrix):
    matrix = [list(row) for row in matrix]
    previous = 1
    minors = []
    for k, row in enumerate(matrix):
        pivot = row[k]
        minors.append(pivot)
        if k == len(matrix) - 1:
            break
        assert pivot != 0
        for j in range(k + 1, len(matrix)):
            for i in range(k + 1, len(matrix)):
                numerator = pivot*matrix[j][i] - matrix[j][k]*row[i]
                matrix[j][i], remainder = divmod(numerator, previous)
                assert remainder == 0
        previous = pivot
    return minors


def four_triangles(signs):
    matrix = [[0]*9 for _ in range(9)]
    for i, (center, sign) in enumerate(zip((0, 0, 2, 1), signs)):
        left, right = 2*i+1, 2*i+2
        matrix[center][left] = matrix[left][center] = 1
        matrix[center][right] = matrix[right][center] = 1
        matrix[left][right] = matrix[right][left] = sign
    return matrix


def audit_cactus():
    checked = 0
    for signs in product((1, -1), repeat=3):
        adjacency = four_triangles((1,) + signs)
        certs = {}
        for side in (-1, 1):
            shifted = [
                [8*(i == j) + side*3*entry for j, entry in enumerate(row)]
                for i, row in enumerate(adjacency)
            ]
            certs[side] = leading_minors(shifted)
        if signs == (-1, -1, -1):
            assert all(pivot > 0 for cert in certs.values() for pivot in cert)
        else:
            assert min(certs[-1]) < 0
        if signs.count(1) == 1:
            assert (certs[-1][-1], certs[1][-1]) == (-4985200, 6776000)
        checked += 1
    return checked


def path_weights(lengths, lam):
    determinants = [Fraction(1), lam]
    while len(determinants) < max(lengths):
        determinants.append(lam*determinants[-1] - determinants[-2])
    assert all(det > 0 for det in determinants)
    return {length: 1/determinants[length-1] for length in lengths}


def objective(signs, weights):
    even = sum((s*w for s, (l, w) in zip(signs, weights) if l % 2 == 0), Fraction(0))
    odd = sum((s*w for s, (l, w) in zip(signs, weights) if l % 2 == 1), Fraction(0))
    return even + abs(odd)


def is_predicted(lengths, signs, odd_counts):
    if any(s == 1 and length % 2 == 0 for length, s in zip(lengths, signs)):
        return False
    imbalance = Counter()
    for length, sign in zip(lengths, signs):
        if length % 2 == 1:
            imbalance[length] += sign
    first_odd = next((length for length in sorted(odd_counts)
                      if odd_counts[length] % 2), None)
    if first_odd is None:
        return all(d == 0 for d in imbalance.values())
    excess = imbalance[first_odd]
    return abs(excess) == 1 and all(
        imbalance[length] == (0 if length < first_odd else -excess*odd_counts[length])
        for length in odd_counts if length != first_odd
    )


def audit_small_bouquets():
    all_signs = 0
    all_shapes = 0
    for size in range(2, 6):
        for lengths in combinations_with_replacement(range(3, 10), size):
            lam = Fraction(isqrt(200*size - 1) + 1, 10)
            weights = path_weights(lengths, lam)
            with_weights = [(length, weights[length]) for length in lengths]
            odd_counts = Counter(length for length in lengths if length % 2)
            scores = [(signs, objective(signs, with_weights))
                      for signs in product((1, -1), repeat=size)]
            minimum = min(score for _, score in scores)
            for signs, score in scores:
                assert (score == minimum) == is_predicted(lengths, signs, odd_counts)
            all_signs += len(scores)
            all_shapes += 1
    return all_shapes, all_signs


def audit_decay():
    random = Random(327)
    comparisons = 0
    for size in range(3, 41):
        lengths = sorted(set(random.randrange(3, 80, 2) for _ in range(size)))
        lam = Fraction(isqrt(20_000*size - 1) + 1, 100)
        weights = path_weights(lengths, lam)
        for left, right in zip(lengths, lengths[1:]):
            assert weights[left] > size*weights[right]
            comparisons += 1
    return comparisons


def main():
    print(f"Verified {audit_cactus()} normalized nine-vertex signings by integer minors.")
    shapes, signs = audit_small_bouquets()
    print(f"Verified all {signs:,} signatures on {shapes:,} bouquet shapes.")
    print(f"Verified {audit_decay():,} weight comparisons on larger bouquets.")


if __name__ == "__main__":
    main()
