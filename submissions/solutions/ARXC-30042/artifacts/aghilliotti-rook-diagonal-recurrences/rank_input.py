from math import factorial
from verify import DEGREES, transition
import argparse


def values(d, count):
    modulus = 4093
    state = [factorial(d - j) % modulus for j in (0, *range(2, d + 1))]
    yield state[0]
    for n in range(1, count):
        matrix, denominator = transition(d, n)
        reciprocal = pow(denominator, -1, modulus)
        state = [sum(s * entry for s, entry in zip(state, row)) * reciprocal % modulus for row in matrix]
        yield state[0]


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('dimensions', nargs='*', type=int, default=list(range(4, 13)))
    args = parser.parse_args()
    for d in args.dimensions:
        degree = DEGREES[d]
        n = (d + 1) * (degree + 1) - 1
        print(d, degree, *values(d, n + d), flush=True)
        transition.cache_clear()
