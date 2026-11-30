"""Audit the concrete recognizer and local replay operations exactly."""

from itertools import product

ALPHABET = "ac#"
TRANSLUCENT = {
    "start": "c",
    "first_c": "a",
    "next_a": "c",
    "next_c": "a#",
    "finish": "",
}
TRANSITION = {
    ("start", "a"): "first_c",
    ("first_c", "c"): "next_a",
    ("next_a", "a"): "next_c",
    ("next_c", "c"): "next_a",
    ("next_a", "#"): "finish",
}


def step(word, invisible):
    for index, symbol in enumerate(word):
        if symbol not in invisible:
            return symbol, word[:index] + word[index + 1:]
    return None, word


def recognizes(word):
    state = "start"
    while True:
        symbol, word = step(word, TRANSLUCENT[state])
        if symbol is None:
            return state == "finish"
        state = TRANSITION.get((state, symbol))
        if state is None:
            return False


def definition(word):
    left, delimiter, right = word.partition("#")
    return (bool(delimiter) and "#" not in right and "a" not in right
            and "c" in left and word.count("a") == word.count("c") > 0)


def audit_replay():
    sets = ["".join(symbol for symbol, keep in zip(ALPHABET, flags) if keep)
            for flags in product((False, True), repeat=len(ALPHABET))]
    pair_checks = 0
    move_checks = 0
    shortening_checks = 0
    for prefix in range(32):
        for a_count in range(1, 33):
            left = "c"*prefix
            tail = "a"*a_count
            original = left + "#c" + tail
            swapped = left + "c#" + tail
            moved = left + "a#c" + tail[1:]
            for invisible in sets:
                symbol, remainder = step(original, invisible)
                swap_symbol, swap_remainder = step(swapped, invisible)
                move_symbol, move_remainder = step(moved, invisible)
                if symbol == "#" and "c" not in invisible:
                    assert prefix == 0
                else:
                    assert symbol == swap_symbol
                    if symbol is None or remainder != swap_remainder:
                        next_left = "c"*(prefix - (symbol == "c" and prefix > 0))
                        next_tail = tail[1:] if symbol == "a" else tail
                        assert remainder == next_left + "#c" + next_tail
                        assert swap_remainder == next_left + "c#" + next_tail
                    pair_checks += 1
                if symbol == "a":
                    assert "#" in invisible and "c" in invisible
                    assert (symbol, remainder) == (move_symbol, move_remainder)
                    move_checks += 1
                elif symbol == "c" and prefix > 0 and "c" not in invisible:
                    assert move_symbol == "c"
                    assert move_remainder == left[1:] + "a#c" + tail[1:]
                for removed in range(prefix + 1):
                    shorter = left[removed:] + "#c" + tail
                    if symbol is None:
                        assert step(shorter, invisible) == (None, shorter)
                        shortening_checks += 1
                    elif symbol == "c" and prefix > removed:
                        assert step(shorter, invisible) == ("c", shorter[1:])
                        shortening_checks += 1
    return pair_checks, move_checks, shortening_checks


def main():
    words = 0
    for length in range(12):
        for letters in product(ALPHABET, repeat=length):
            word = "".join(letters)
            assert recognizes(word) == definition(word), word
            words += 1
    pair, move, shorter = audit_replay()
    print(f"Verified {words:,} complete language membership cases.")
    print(f"Verified {pair:,} adjacent swaps, {move:,} a-movements, and "
          f"{shorter:,} unary shortening steps.")


if __name__ == "__main__":
    main()
