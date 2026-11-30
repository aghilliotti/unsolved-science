"""Generate the endpoint-swap graphs, with exact orbit and parity checks."""

from collections import deque
from itertools import combinations
from math import factorial


def words(n):
    counts = [2] * n
    word = []

    def gen():
        if len(word) == 2*n:
            yield tuple(word)
            return
        for color, available in enumerate(counts):
            if available:
                counts[color] -= 1
                word.append(color)
                yield from gen()
                word.pop()
                counts[color] += 1

    yield from gen()


def rotations(word):
    return [word[i:] + word[:i] for i in range(len(word))]


def inversion_parity(word):
    return sum(a > b for a, b in combinations(word, 2)) % 2


def crossing_parity(word, n):
    locations = [[] for _ in range(n)]
    for i, a in enumerate(word):
        locations[a].append(i)
    total = 0
    for (a, b), (c, d) in combinations(locations, 2):
        total += (a < c < b) != (a < d < b)
    return total % 2


def star(word):
    n = len(word) // 2
    return word[:n] == word[n:]


def graphs(n):
    rotational_orbits = {}
    for word in words(n):
        if word not in rotational_orbits:
            for representative in rotations(word):
                rotational_orbits[representative] = word

    def reflect(word):
        return min(word, rotational_orbits[word[::-1]])

    vertices = set(rotational_orbits.values())
    for can in [lambda word: word, reflect]:
        graph = {can(word): set() for word in vertices}
        for word in graph:
            for i in range(2*n):
                j = (i+1) % (2*n)
                if word[i] != word[j]:
                    other = list(word)
                    other[i], other[j] = other[j], other[i]
                    graph[word].add(can(rotational_orbits[tuple(other)]))
        yield graph, lambda word: can(rotational_orbits[word])


def expected(n, reflected, drop_stars):
    linear = factorial(2*n) // 2**n
    sign = (-1)**(n*(n-1)//2)
    if reflected:
        v = (linear + (2*n+1)*factorial(n)) // (4*n)
        delta = factorial(n)*(1+sign+n*(1+(-1)**(n-1))) // (4*n)
    else:
        v = (linear + factorial(n)) // (2*n)
        delta = factorial(n)*(1+sign) // (2*n)
    if drop_stars:
        deleted = factorial(n-1) // (2 if reflected and n >= 3 else 1)
        v -= deleted
        delta -= sign*deleted
    return v, delta


def traverse(graph):
    start = next(iter(graph))
    seen = {start}
    frontier = deque([start])
    while frontier:
        for out in graph[frontier.popleft()]:
            if out not in seen:
                seen.add(out)
                frontier.append(out)
    return seen


def main():
    incidences = 0
    for n in range(2, 6):
        for reflected, (graph, canonical) in enumerate(graphs(n)):
            for drop_stars in [False, True]:
                retained = {word for word in graph if not drop_stars or not star(word)}
                chosen = {word: graph[word] & retained for word in retained}
                assert traverse(chosen) == retained
                edge_total = sum(map(len, chosen.values())) // 2
                maximum = max(map(len, chosen.values()))
                if n == 2:
                    expected_maximum = 0 if drop_stars else 1
                elif n == 3:
                    expected_maximum = 6 if not reflected and not drop_stars else 5
                else:
                    expected_maximum = 2*n
                assert maximum == expected_maximum
                if n == 4:
                    assert len(chosen[canonical((0, 1, 0, 1, 2, 3, 2, 3))]) == 8
                cases = {
                    (3, 0, False): (16, 36),
                    (3, 0, True): (14, 30),
                    (4, 1, False): (171, 534),
                    (4, 1, True): (168, 522),
                }
                if (n, reflected, drop_stars) in cases:
                    assert (len(chosen), edge_total) == cases[n, reflected, drop_stars]
                    assert edge_total > 2*len(chosen)-4
                if (n, reflected, drop_stars) == (3, 1, False):
                    labels = {str_key: tuple(map(int, str_key)) for str_key in (
                        "001212", "010122", "011202", "012012", "001122", "010212",
                        "012021", "012102", "001221", "002112", "011022",
                    )}
                    b, e, h, i = (labels[key] for key in ("001212", "010122", "011202", "012012"))
                    attachments = {
                        "001122": {b, e, h}, "010212": {b, e, i},
                        "012021": {e, h, i}, "012102": {b, h, i},
                        "001221": {b, e}, "002112": {b, h}, "011022": {e, h},
                    }
                    assert len(chosen) == 11 and edge_total == 18
                    assert all(chosen[labels[key]] == adj for key, adj in attachments.items())
                signs = {word: inversion_parity(word) for word in chosen}
                delta = len(chosen) - 2*sum(signs.values())
                assert (len(chosen), delta) == expected(n, reflected, drop_stars)
                for word, adj in chosen.items():
                    assert signs[word] == crossing_parity(word, n)
                    assert all(word in chosen[out] and signs[word] != signs[out] for out in adj)
                    incidences += len(adj)
                if n == 2:
                    assert len(chosen) == (1 if drop_stars else 2)
                    assert set(map(len, chosen.values())) == ({0} if drop_stars else {1})
                else:
                    if n % 2:
                        witness = tuple(i for i in range(n) for _ in range(2))
                        degree = n
                    else:
                        witness = (0, 1, 1, 0) + tuple(i for i in range(2, n) for _ in range(2))
                        degree = n+1
                    assert len(chosen[canonical(witness)]) == degree
    print(f"Verified 16 graphs and {incidences:,} directed adjacency incidences.")


if __name__ == "__main__":
    main()
