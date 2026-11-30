"""Exact implementation and independent finite checks for Problem 37."""

from itertools import product


def words(alphabet, bound):
    return (
        "".join(letters)
        for length in range(bound + 1)
        for letters in product(alphabet, repeat=length)
    )


def rotations(word):
    if not word:
        yield word
    for cut in range(len(word)):
        yield word[cut:] + word[:cut]


def necklace(word):
    return min(rotations(word))


def linear_steps(word, rules):
    for left, right in rules:
        for pos in range(len(word) - len(left) + 1):
            if word.startswith(left, pos):
                yield word[:pos] + right + word[pos + len(left):]


def cyclic_steps(word, rules):
    """Scan each starting position in the doubled word, with one lap maximum."""
    doubled = word + word
    for left, right in rules:
        if len(left) > len(word):
            continue
        for start in range(len(word)):
            if doubled.startswith(left, start):
                tail = doubled[start + len(left):start + len(word)]
                yield necklace(right + tail)


def components(vertices, edges):
    graph = {vertex: set() for vertex in vertices}
    for start, end in edges:
        graph[start].add(end)
        graph[end].add(start)
    keys = {}
    for vertex in graph:
        if vertex in keys:
            continue
        stack = [vertex]
        keys[vertex] = vertex
        while stack:
            for neighbor in graph[stack.pop()]:
                if neighbor not in keys:
                    keys[neighbor] = vertex
                    stack.append(neighbor)
    return keys


def word_alphabet(alphabet, rules):
    alphabet = tuple(sorted(set(alphabet)))
    if any(len(letter) != 1 for letter in alphabet):
        raise ValueError("The alphabet must contain single-character symbols.")
    if any(
        not len(right) < len(left) or set(left + right).difference(alphabet)
        for left, right in rules
    ):
        raise ValueError("Each rule must be strictly length reducing over the alphabet.")
    return alphabet


def decision_keys(alphabet, rules):
    """Return a key function for a finite complete length-reducing system.

    Confluence is a premise of the theorem, not checked by this function.
    """
    rules = tuple(rules)
    alphabet = word_alphabet(alphabet, rules)
    bound = max(0, 2 * max((len(left) for left, _ in rules), default=0) - 2)
    short = sorted({necklace(word) for word in words(alphabet, bound)})
    keys = components(
        short,
        ((word, out) for word in short for out in cyclic_steps(word, rules)),
    )

    def key(word):
        if set(word).difference(alphabet):
            raise ValueError("Input word contains a symbol outside the alphabet.")
        word = necklace(word)
        while len(word) > bound:
            successor = next(cyclic_steps(word, rules), None)
            if successor is None:
                return ("long", word)
            word = successor
        return ("short", keys[word])

    return key


def audit_keys(alphabet, rules, bound):
    """Compare with the linear-word graph with explicit rotation edges."""
    vertices = list(words(alphabet, bound))
    edges = (
        (word, out)
        for word in vertices
        for out in [word[1:] + word[:1], *linear_steps(word, rules)]
    )
    reference = components(vertices, edges)
    key = decision_keys(alphabet, rules)
    forward = {}
    backward = {}
    for word in vertices:
        actual, expected = key(word), reference[word]
        assert forward.setdefault(actual, expected) == expected
        assert backward.setdefault(expected, actual) == actual
    return len(vertices)


def audit_linear_confluence(alphabet, rules):
    """Newman's criterion over every possibly overlapping linear fork."""
    limit = 2 * max((len(left) for left, _ in rules), default=0) - 1

    def normal_form(word):
        while (out := next(linear_steps(word, rules), None)) is not None:
            word = out
        return word

    for word in words(alphabet, limit):
        target = normal_form(word)
        assert all(normal_form(out) == target for out in linear_steps(word, rules))


def table_fixture():
    alphabet = "abcdxyz0"
    identity = ""
    nonzero = {("a", "b"): "x", ("b", "a"): "y", ("c", "d"): "y", ("d", "c"): "z"}

    def mul(a, b):
        if a == identity:
            return b
        if b == identity:
            return a
        return nonzero.get((a, b), "0")

    monoid = [identity, *alphabet]
    for a, b, c in product(monoid, repeat=3):
        assert mul(mul(a, b), c) == mul(a, mul(b, c))
    rules = tuple((a + b, mul(a, b)) for a, b in product(alphabet, repeat=2))
    transpositions = {(mul(a, b), mul(b, a)) for a, b in product(monoid, repeat=2)}
    assert ("x", "y") in transpositions
    assert ("y", "z") in transpositions
    assert ("x", "z") not in transpositions
    assert not list(cyclic_steps("x", rules)) and not list(cyclic_steps("z", rules))
    assert decision_keys(alphabet, rules)("x") == decision_keys(alphabet, rules)("z")
    return alphabet, rules


def main():
    weak = (("abc", "uv"), ("ab", "p"), ("pc", ""), ("uv", "q"), ("q", ""))
    assert set(linear_steps("abc", weak)) == {"uv", "pc"}
    assert set(linear_steps("uv", weak)) == {"q"}
    assert set(linear_steps("pc", weak)) == {""}
    assert set(linear_steps("q", weak)) == {""}
    table_alphabet, table_rules = table_fixture()
    fixtures = [
        ("ab", (), 8),
        ("ab", (("ab", ""),), 8),
        ("abcpquv", weak, 5),
        (table_alphabet, table_rules, 5),
    ]
    total = 0
    for alphabet, rules, limit in fixtures:
        audit_linear_confluence(alphabet, rules)
        total += audit_keys(alphabet, rules, limit)
    print(f"Verified key partitions for {total:,} linear words in four systems.")
    print("Verified exact single-step versus two-transposition distinction.")


if __name__ == "__main__":
    main()
