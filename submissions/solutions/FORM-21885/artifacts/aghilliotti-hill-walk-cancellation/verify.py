"""Cross-check the three-negative-step coefficient by two exact methods."""

from fractions import Fraction
from itertools import combinations
from math import factorial


def closed_form(m):
    # (1/2)_m = (2m)! / (4^m m!).
    return Fraction(
        192 * (m + 2) ** 2 * 4**m * factorial(m),
        16 ** (m + 4)
        * m**2
        * (m + 1) ** 2
        * (2 * m - 1)
        * (2 * m + 3)
        * factorial(m + 2)
        * factorial(2 * m),
    )


def enumerate_walks(m):
    n = 2 * m + 1
    steps = m + 5
    total = Fraction()
    for negative_steps in combinations(range(steps), 3):
        vertex = -n
        denominator = 1
        for step in range(steps):
            vertex += -2 if step in negative_steps else 4
            if step < steps - 1:
                if abs(vertex) == n:
                    break
                denominator *= n**2 - vertex**2
        else:
            assert vertex == n
            total += Fraction(1, denominator)
    return total


def dynamic_walk_sum(m):
    n = 2 * m + 1
    states = {(-n, 0): Fraction(1)}
    for step in range(m + 5):
        next_states = {}
        last_step = step == m + 4
        for (vertex, negatives), weight in states.items():
            for increment in (-2, 4):
                count = negatives + (increment == -2)
                if count > 3:
                    continue
                destination = vertex + increment
                if last_step:
                    if destination != n or count != 3:
                        continue
                    contribution = weight
                else:
                    if abs(destination) == n:
                        continue
                    contribution = weight / (n**2 - destination**2)
                key = (destination, count)
                next_states[key] = next_states.get(key, 0) + contribution
        states = next_states
    return states.get((n, 3), Fraction())


def main():
    for m in range(2, 15):
        predicted = closed_form(m)
        walked = enumerate_walks(m)
        if walked != predicted:
            raise AssertionError(f"direct enumeration disagrees at m={m} ({walked} vs {predicted})")
    for m in range(2, 90):
        predicted = closed_form(m)
        walked = dynamic_walk_sum(m)
        if walked != predicted:
            raise AssertionError(f"dynamic program disagrees at m={m} ({walked} vs {predicted})")
    print("Direct enumeration matches the closed form for m=2–14.")
    print("Rational dynamic program matches the closed form for m=2–89.")
    print(f"B3(5) = {closed_form(2)}")
    print(f"B3(7) = {closed_form(3)}")


if __name__ == "__main__":
    main()
