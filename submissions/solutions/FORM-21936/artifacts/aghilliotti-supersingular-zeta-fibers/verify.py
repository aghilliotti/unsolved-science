"""Check the explicit genus-16 pair with finite-field and integer arithmetic."""
from fractions import Fraction
from functools import lru_cache


def remainder(value, modulus):
    while value.bit_length() >= modulus.bit_length():
        value ^= modulus << (value.bit_length() - modulus.bit_length())
    return value


def polynomial_gcd(left, right):
    while right:
        left, right = right, remainder(left, right)
    return left


def square(value, modulus):
    result = 0
    i = 0
    while value:
        result |= (value & 1) << i
        i += 2
        value >>= 1
    return remainder(result, modulus)


@lru_cache
def field_modulus(degree):
    for modulus in range((1 << degree) | 1, 1 << (degree + 1), 2):
        x = remainder(2, modulus)
        frobenius = x
        viable = True
        for i in range(1, degree + 1):
            frobenius = square(frobenius, modulus)
            # Every reducible monic polynomial has a factor of degree at most half.
            if i <= degree // 2 and polynomial_gcd(frobenius ^ x, modulus) != 1:
                viable = False
                break
        if viable and frobenius == x:
            return modulus
    raise ValueError(f"No irreducible found at degree {degree}.")


def multiply(left, right, modulus):
    result = 0
    while right:
        if right & 1:
            result ^= left
        right >>= 1
        left <<= 1
        if left.bit_length() == modulus.bit_length():
            left ^= modulus
    return result


def trace_mask(degree, modulus):
    result = 0
    for j in range(degree):
        term = 1 << j
        trace = 0
        for _ in range(degree):
            trace ^= term
            term = square(term, modulus)
        assert trace in (0, 1)
        result |= trace << j
    return result


def point_counts(degree):
    modulus = field_modulus(degree)
    size = 1 << degree
    mask = trace_mask(degree, modulus)
    squares = [square(x, modulus) for x in range(size)]
    counts = [1, 1]  # The single point at infinity.
    for x in range(size):
        higher_power = x
        for _ in range(5):
            higher_power = squares[higher_power]
        leading = multiply(x, higher_power, modulus)
        cubic = multiply(x, squares[x], modulus)
        # y^2 + y = z has two solutions exactly when the absolute trace of z is 0.
        counts[0] += 2 * ((leading & mask).bit_count() % 2 == 0)
        counts[1] += 2 * (((leading ^ cubic) & mask).bit_count() % 2 == 0)
    return counts


def numerator(point_totals, genus):
    powers = [1 + 2**k - value for k, value in enumerate(point_totals, start=1)]
    coeff = [1]
    for i in range(1, genus + 1):
        value, rest = divmod(-sum(coeff[j] * powers[i - j - 1] for j in range(i)), i)
        assert not rest
        coeff.append(value)
    coeff.extend(2**i * coeff[genus - i] for i in range(1, genus + 1))
    return coeff


def product(left, right):
    result = [0] * (len(left) + len(right) - 1)
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            result[i + j] += a * b
    return result


def divides(divisor, polynomial):
    work = [Fraction(x) for x in polynomial]
    for i in reversed(range(len(divisor) - 1, len(work))):
        multiple = work[i] / divisor[-1]
        for j, value in enumerate(reversed(divisor)):
            work[i - j] -= multiple * value
    return not any(work)


def check():
    point_totals = [[], []]
    for degree in range(1, 17):
        for totals, count in zip(point_totals, point_counts(degree)):
            totals.append(count)

    quadratic = (1, 0, 2)
    factors = [
        [(quadratic, 4), ((1, 0, -2, 0, 4, 0, -8, 0, 16), 3)],
        [
            (quadratic, 2),
            ((1, -2, 2), 3),
            ((1, 2, 2), 3),
            ((1, -2, 2, -4, 4), 1),
            ((1, 0, -2, 0, 4), 1),
            ((1, 2, 2, 4, 4), 2),
        ],
    ]
    extension_polynomial = [-1] + [0] * 119 + [2**60]
    for totals, factorization in zip(point_totals, factors):
        expanded = [1]
        for factor, multiplicity in factorization:
            assert divides(factor, extension_polynomial)
            for _ in range(multiplicity):
                expanded = product(expanded, factor)
        assert expanded == numerator(totals, genus=16)
        print("Verified point counts:", totals)
    print("Both extension numerators over F_(2^120) are (1 - 2^60 T)^32.")


if __name__ == "__main__":
    check()
