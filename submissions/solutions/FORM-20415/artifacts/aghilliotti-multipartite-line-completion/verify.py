"""Exact enumeration for multipartite line-completion formulas."""

from itertools import combinations, combinations_with_replacement, product


def edge_count(parts):
    return sum(a * b for a, b in combinations(parts, 2))


def balanced(total, parts):
    small, large_count = divmod(total, parts)
    return [small] * (parts - large_count) + [small + 1] * large_count


def beta(parts):
    return max(
        min(edge_count(a), edge_count(b - x for x, b in zip(a, parts)))
        for a in product(*(range(b + 1) for b in parts))
    )


def direct_line_completion(parts):
    labels = [index for index, size in enumerate(parts) for _ in range(size)]
    edges = [
        (a, b) for a, b in combinations(range(len(labels)), 2) if labels[a] != labels[b]
    ]
    incident = [
        sum(1 << j for j, f in enumerate(edges) if i != j and set(e).intersection(f))
        for i, e in enumerate(edges)
    ]
    for p in range(1, len(edges) + 1):
        vertices = []
        for edge_set in combinations(range(len(edges)), p):
            support = sum(1 << i for i in edge_set)
            neighborhood = 0
            for i in edge_set:
                neighborhood |= incident[i]
            vertices.append((support, neighborhood))
        if all(x & neighbors for (x, _), (_, neighbors) in combinations(vertices, 2)):
            return p
    raise AssertionError("The last super line graph has one vertex.")


def conjectured_triples(k):
    return [
        ((2*k, 2*k, 2*k), (k, k, k), 3*k*k),
        ((2*k, 2*k, 2*k+1), (k, k, k), 3*k*k),
        ((2*k, 2*k+1, 2*k+2), (k, k, k+1), 3*k*k+2*k),
        ((2*k, 2*k+1, 2*k+1), (k, k, k+1), 3*k*k+2*k),
        ((2*k+1, 2*k+2, 2*k+2), (k, k+1, k+1), 3*k*k+4*k+1),
        ((2*k+1, 2*k+2, 2*k+3), (k, k+1, k+2), 3*k*k+6*k+2),
        ((2*k+1, 2*k+1, 2*k+2), (k, k+1, k+1), 3*k*k+4*k+1),
        ((2*k+1, 2*k+1, 2*k+1), (k, k, k+1), 3*k*k+2*k),
    ]


def main():
    for k in range(1, 13):
        for sizes, side, claimed in conjectured_triples(k):
            assert min(edge_count(side), edge_count(n - x for n, x in zip(sizes, side))) == claimed
            assert beta(sizes) == claimed
    even_count = 0
    for r in range(2, 7):
        for halves in combinations_with_replacement(range(1, 4), r):
            assert beta(tuple(2 * x for x in halves)) == edge_count(halves)
            even_count += 1
    odd_count = 0
    for r in range(2, 7):
        for k in range(3):
            sizes = (2*k + 1,) * r
            assert beta(sizes) == edge_count(balanced(sum(sizes) // 2, r))
            odd_count += 1
    direct_count = 0
    for r in range(2, 7):
        for sizes in combinations_with_replacement(range(1, 6), r):
            if sum(sizes) <= 6:
                assert direct_line_completion(sizes) == beta(sizes) + 1
                direct_count += 1
    print(f"Verified 96 tripartite, {even_count} all-even and {odd_count} equal-odd formulas.")
    print(f"Verified the super line graph interpretation on {direct_count} small graphs.")


if __name__ == "__main__":
    main()
