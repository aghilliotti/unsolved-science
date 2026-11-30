"""Check specific reflection paths and odd-word fixed points by free reduction."""

from itertools import product


def multiply(*words):
    result = []
    for word in words:
        for letter in word:
            if result and result[-1] == letter.swapcase():
                result.pop()
            else:
                result.append(letter)
    return "".join(result)


def inverse(word):
    return word[::-1].swapcase()


def power(word, exponent):
    return multiply((word if exponent >= 0 else inverse(word)) * abs(exponent))


def reflect(center, word):
    return multiply(center, inverse(word), center)


def follow(word, centers):
    vertices = [word]
    for center in centers:
        word = reflect(center, word)
        vertices.append(word)
    return vertices


def square_root(word):
    if not word:
        return ""
    left, right = 0, len(word)
    while right - left >= 2 and word[left] == word[right - 1].swapcase():
        left += 1
        right -= 1
    core = word[left:right]
    half = len(core) // 2
    if len(core) % 2 or core[:half] != core[half:]:
        return None
    prefix = word[:left]
    return multiply(prefix, core[:half], inverse(prefix))


def reduced_words(maximum):
    all_words = [""]
    layer = [""]
    for _ in range(maximum):
        layer = [word + c for word in layer for c in "aAbB"
                 if not word or word[-1] != c.swapcase()]
        all_words.extend(layer)
    return all_words


def upper_checks():
    a, b, ab = ("", "a"), ("", "b"), ("", "ab")
    # Each tuple is applied in chronological order.
    right_c = ab[::-1] + b + a
    left_c = (("",) + right_c + ("",))[::-1]
    left_d = a[::-1] + left_c + a
    c = "BAba"
    d = multiply("a", c, "A")
    assert len(multiply(c, d)) == 8 and len(multiply(d, c)) == 6
    macros = (
        (right_c, lambda x: multiply(x, c)),
        (right_c[::-1], lambda x: multiply(x, inverse(c))),
        (left_c, lambda x: multiply(c, x)),
        (left_d, lambda x: multiply(d, x)),
        (left_d[::-1], lambda x: multiply(inverse(d), x)),
    )
    for macro, operation in macros:
        assert len(macro) % 2 == 0
        for x in reduced_words(4):
            path = follow(x, macro)
            assert path[-1] == operation(x)
    minimum = 0
    for n in range(1, 101):
        path = follow(power(c, n),
                      left_d * n + right_c[::-1] * (2 * n) + left_d[::-1] * n)
        assert (len(path) - 1) % 2 == 0
        assert path[-1] == power(c, -n)
        assert reflect("", path[-1]) == path[0]
        minimum = min(map(len, path))
        assert minimum == 4 * n
    return len(macros) * len(reduced_words(4)), minimum


def odd_labels(maximum):
    layer = [(i,) for i in range(3)]
    for length in range(2, maximum + 1):
        layer = [word + (i,) for word in layer for i in range(3)
                 if i != word[-1]]
        if length % 2:
            yield from (word for word in layer if word[0] != word[-1])


def left_component(labels):
    result = ""
    for label in labels:
        result = multiply(("", "a", "b")[label], result.swapcase())
    return result


def substitute(word, u, v):
    alphabet = {"a": u, "A": inverse(u), "b": v, "B": inverse(v)}
    return multiply(*(alphabet[c] for c in word))


def lower_checks():
    fixed = 0
    count = 0
    simple = set()
    center_words = reduced_words(2)[1:]
    labels = tuple(odd_labels(9))
    for u, v in product(center_words, repeat=2):
        if multiply(u, v) == multiply(v, u):
            continue
        for order in labels:
            word = left_component(order)
            w = substitute(word, u, v)
            phi_w = substitute(word.swapcase(), u, v)
            square = multiply(w, phi_w)
            assert square
            z = square_root(square)
            if z is not None:
                assert multiply(z, z) == square
                x = multiply(z, inverse(phi_w))
                path = follow(x, [("", u, v)[i] for i in order])
                assert path[-1] == x
                assert multiply(w, inverse(x), inverse(phi_w)) == x
                fixed += 1
                if len(set(path[:-1])) == len(path) - 1:
                    simple.add((u, v, x))
            count += 1
    return count, fixed, len(simple)


def main():
    macros, min_length = upper_checks()
    odd_words, fixed, simple = lower_checks()
    print(f"Verified {macros} macro actions and 100 even paths. "
          f"The last path has minimum ambient length {min_length}.")
    print(f"Checked {odd_words} odd words for fixed points. Found {fixed} closures "
          f"and {simple} distinct center-pair/vertex triples on simple odd cycles.")


if __name__ == "__main__":
    main()
