"""Exact certificate arithmetic for the defective chromatic sequence obstruction."""

from fractions import Fraction


def level(index, r):
    if index < r:
        return 4
    if index < 3 * r:
        return 2
    return 1


def main():
    r = 64
    stay = Fraction(5, 6)
    move = 1 - stay
    tilt = Fraction(5, 2)
    moment_ratio = (stay + move * tilt) ** 3 / tilt
    assert moment_ratio == Fraction(25, 32)
    assert 0 < moment_ratio <= stay < 1

    event_bound = stay ** (r + 1) + move * moment_ratio ** r
    degree_bound = (3 * r) ** 2
    lll_bound = 3 * (degree_bound + 1) * event_bound
    assert lll_bound == Fraction(
        3 * 36865 * (5 ** 65 * 32 ** 64 + 25 ** 64 * 6 ** 64),
        6 ** 65 * 32 ** 64,
    )
    assert lll_bound < 1
    step_ratio = Fraction(r + 1, r) ** 2 * stay
    assert step_ratio == Fraction(21125, 24576) < 1

    assert level(r - 1, r) == 4 and level(r, r) == 2
    assert all(level(i, r) > 1 for i in range(3 * r))
    assert level(3 * r, r) == 1
    pairs = 0
    for j in range(3 * r + 1):
        for i in range(j):
            x_i, x_j = level(i, r), level(j, r)
            ceiling = (j + i + 1) // (i + 1)
            assert x_j <= x_i <= x_j * ceiling
            pairs += 1
    print(f"Exact local-lemma inequalities and {pairs} prefix pairs passed.")


if __name__ == "__main__":
    main()
