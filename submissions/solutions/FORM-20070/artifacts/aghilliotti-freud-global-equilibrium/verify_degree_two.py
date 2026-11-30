"""Exact polynomial identities for the degree-two local stability threshold."""

from sympy import Rational, diff, factor, symbols

x, t, a = symbols("x t a", positive=True)
b = (a - t) + (Rational(3, 4) - a * a) / (a - t)
c = t * (1 - 4 * a * t) / (a - t)
q = 4 * x**4 + 4 * b * x**2 - c

# Differentiate the logarithmic field by its rational first derivative.
dv = 2 * x**3 + diff(q, x) / (2 * q) - 1 / x

def at_positive_zero(expression):
    return factor(expression.subs(x, t**Rational(1, 2)))

def equal(lhs, rhs):
    assert factor(lhs - rhs) == 0

equal(at_positive_zero(q), 2 * t / (a - t))
equal(at_positive_zero(dv), 1 / (2 * t**Rational(1, 2)))
translation_hessian = 8 * a * t - 8 * t**4 + 8 * t**2 - 2
equal(t * at_positive_zero(diff(dv, x)), translation_hessian)

# At its zero, the test of fourth order is in the unrestricted translation
# direction. The pair interaction is constant along this line.
a_on_threshold = (1 + 4 * t**4 - 4 * t**2) / (4 * t)
fourth = at_positive_zero(diff(dv, x, 3)).subs(a, a_on_threshold)
u = symbols("u", positive=True)
fourth_poly = 256 * u**4 - 896 * u**3 + 544 * u**2 - 176 * u + 1
equal(t**2 * fourth, Rational(3, 2) * fourth_poly.subs(u, t**2))

# For 1/36 < u < 1/4, both added terms are nonpositive and 1-40u<0.
equal(fourth_poly, (1 - 40 * u) + 544 * u * (u - Rational(1, 4))
      + 256 * u**3 * (u - Rational(7, 2)))
assert 1 - 40 * Rational(1, 36) < 0
# F(1/6) < 0 for a < 1; its dependence on a is increasing.
assert translation_hessian.subs({t: Rational(1, 6), a: 1}) < 0
print("PASS: degree-two stationary, second- and fourth-order identities")
