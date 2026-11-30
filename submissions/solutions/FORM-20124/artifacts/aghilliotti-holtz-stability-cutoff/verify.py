"""Verify the stability threshold in Holtz–Schneider Problem 3a(i).

Run: python -m pip install python-flint==0.9.0
     python verify.py
All polynomial coefficients and determinants are integers.
"""
from fractions import Fraction

from flint import fmpz, fmpz_mat, fmpz_poly

ZERO = fmpz_poly()
ONE = fmpz_poly([1])
T = fmpz_poly([0, 1])


def characteristic_coefficients(n, k):
    """Return descending x-coefficients of det(x I + A_{n,k,t}) in Z[t]."""
    leading = [T ** max(0, j - k - 1) for j in range(n + 1)]
    signed_row = [ONE]
    for offset in range(1, n):
        lower_terms = sum(
            (signed_row[i] * leading[offset - i] for i in range(offset)), ZERO
        )
        signed_row.append(leading[offset + 1] - lower_terms)
    characteristic = [[ONE]]
    for m in range(1, n + 1):
        coefficients = [ZERO] * (m + 1)
        for power, item in enumerate(characteristic[m - 1]):
            coefficients[power] += item
            coefficients[power + 1] += item
        for offset in range(1, m):
            for power, item in enumerate(characteristic[m - offset - 1]):
                coefficients[power] += signed_row[offset] * item
        characteristic.append(coefficients)
    return characteristic[n][::-1]


def hurwitz_entries(coefficients, zero):
    n = len(coefficients) - 1
    return [
        [
            coefficients[2 * j - i + 1] if 0 <= 2 * j - i + 1 <= n else zero
            for j in range(n)
        ]
        for i in range(n)
    ]


def leading_minors(matrix):
    previous = ONE
    n = len(matrix)
    for k in range(n):
        pivot = matrix[k][k]
        yield pivot
        assert pivot
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                value = pivot * matrix[i][j] - matrix[i][k] * matrix[k][j]
                quotient, remainder = divmod(value, previous)
                assert not remainder
                matrix[i][j] = quotient
        previous = pivot


def projective_transform(p):
    """Return (1+u)^deg(p) p(u/(1+u)) as a polynomial in u."""
    result = ZERO
    u_power = ONE
    for coefficient in p.coeffs():
        result = (ONE + T) * result + coefficient * u_power
        u_power = T * u_power
    return result


def verify_all_stable():
    checked_pairs = checked_minors = 0
    for n in range(3, 28):
        for k in range(1, n - 1):
            coefficients = characteristic_coefficients(n, k)
            assert coefficients[-1] == T ** (n - k - 1)
            for order, determinant in enumerate(leading_minors(hurwitz_entries(coefficients, ZERO)), 1):
                transformed = projective_transform(determinant)
                assert transformed and all(c >= 0 for c in transformed.coeffs()), (n, k, order)
                checked_minors += 1
            checked_pairs += 1
    print(f"All {checked_minors:,} Hurwitz determinants are positive on (0,1) for {checked_pairs} pairs.")
    print("Remaining small orders and k >= n-1 are unit lower triangular.")


def verify_instability():
    n, k, denominator = 28, 11, 100
    parameter = Fraction(1, denominator)
    # Direct characteristic polynomial of a positive integer scaling of
    # the concrete matrix, independent of the symbolic polynomial program.
    leading = [parameter ** max(0, j - k - 1) for j in range(n + 1)]
    first_row = [Fraction(1)]
    for j in range(1, n):
        earlier = sum((-1) ** i * first_row[i] * leading[j - i] for i in range(j))
        first_row.append((-1) ** j * (leading[j + 1] - earlier))
    scale = denominator ** n
    scaled_row = [a * scale for a in first_row]
    assert all(a.denominator == 1 for a in scaled_row)
    entries = [
        [
            int(scaled_row[j - i]) if j >= i else scale if i == j + 1 else 0
            for j in range(n)
        ]
        for i in range(n)
    ]
    minus_B = -fmpz_mat(entries)
    coefficients = minus_B.charpoly().coeffs()[::-1]
    matrix = hurwitz_entries(coefficients, fmpz(0))
    determinant = fmpz_mat([row[:25] for row in matrix[:25]]).det()
    assert determinant < 0
    print("Order 28 at k=11, t=1/100: 25th leading Hurwitz minor is negative.")


if __name__ == "__main__":
    verify_all_stable()
    verify_instability()
