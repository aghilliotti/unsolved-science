"""Exact Clifford lifting checks, using SymPy 1.14 and rational coordinates."""

from itertools import product
from random import Random

from sympy import Matrix, eye, zeros


class Clifford:
    def __init__(self, signs, *, central_null=False):
        self.signs = tuple(signs)
        self.d = 1 << len(self.signs)
        self.central_null = central_null
        self.basis = [eye(self.d)[:, index] for index in range(self.d)]
        self.zero = zeros(self.d, 1)

    def blade_product(self, left, right, with_null=False):
        """Return coefficient and index for ordered Clifford basis blades."""
        null_bit = self.d
        if with_null and left & right & null_bit:
            return 0, 0
        sign = 1
        if with_null and left & null_bit and not self.central_null:
            if (right & (null_bit - 1)).bit_count() % 2:
                sign = -sign
        for index, square in enumerate(self.signs):
            bit = 1 << index
            if left & bit:
                if (right & (bit - 1)).bit_count() % 2:
                    sign = -sign
                if right & bit:
                    sign *= square
        return sign, left ^ right

    def mul(self, left, right, *, with_null=False):
        dim = self.d * (2 if with_null else 1)
        output = zeros(dim, 1)
        for i, a in enumerate(left):
            if a:
                for j, b in enumerate(right):
                    if b:
                        sign, blade = self.blade_product(i, j, with_null)
                        output[blade] += sign * a * b
        return output

    def sigma(self, value):
        if self.central_null:
            return value
        return Matrix([(-1) ** i.bit_count() * x for i, x in enumerate(value)])

    def polynomial_mul(self, left, right, *, with_null=False):
        output = [zeros(len(left[0]), 1) for _ in range(len(left) + len(right) - 1)]
        for i, a in enumerate(left):
            for j, b in enumerate(right):
                output[i + j] += self.mul(a, b, with_null=with_null)
        return output

    def polynomial(self, roots):
        output = [self.basis[0]]
        for root in roots:
            output = self.polynomial_mul(output, [-root, self.basis[0]])
        return output

    def right_eval(self, coefficients, node):
        value = self.zero
        for coefficient in reversed(coefficients):
            value = self.mul(value, node) + coefficient
        return value

    def right_division(self, coefficients, node):
        remainder = list(coefficients)
        for i in range(len(remainder) - 1, 0, -1):
            remainder[i - 1] = remainder[i - 1] + self.mul(remainder[i], node)
        return remainder[1:], remainder[0]

    def variation(self, roots, corrections):
        # The sign convention here is t−root+epsilonCorrection.
        output = [Matrix.vstack(self.basis[0], self.zero)]
        for root, change in zip(roots, corrections, strict=True):
            factor = [Matrix.vstack(-root, change), Matrix.vstack(self.basis[0], self.zero)]
            output = self.polynomial_mul(output, factor, with_null=True)
        return [value[self.d :, :] for value in output[:-1]]

    def flat(self, coefficients):
        return Matrix.vstack(*reversed(coefficients)) if coefficients else zeros(0, 1)

    def determinant_steps(self, roots):
        # Columns in each block correspond to the ordered Clifford basis.
        determinant = 1
        last = eye(self.d)
        for j, root in enumerate(roots):
            node = self.sigma(root)
            last = eye(self.d)
            for previous in roots[:j]:
                op = Matrix.hstack(*(self.mul(b, node) - self.mul(previous, b) for b in self.basis))
                determinant *= op.det()
                last *= op
        return determinant, last

    def direct_matrix(self, roots):
        columns = [
            self.flat(self.variation(roots, [basis if j == i else self.zero for j in range(len(roots))]))
            for i, basis in product(range(len(roots)), self.basis)
        ]
        return Matrix.hstack(*columns) if columns else zeros(0, 0)

    def inject_constant(self, polynomial, constant):
        return [self.mul(coefficient, constant) for coefficient in polynomial]

    def image_witness(self, roots, coefficients):
        """Solve the recursive quotient/remainder compatibility system exactly."""
        n = len(roots)
        if n == 0:
            return []
        quotient, remainder = self.right_division(coefficients, self.sigma(roots[-1]))
        assert self.right_eval(coefficients, self.sigma(roots[-1])) == remainder
        old = self.direct_matrix(roots[:-1])
        prefix = self.polynomial(roots[:-1])
        change_quotients = []
        for basis in self.basis:
            q_change, _ = self.right_division(self.inject_constant(prefix, basis), self.sigma(roots[-1]))
            change_quotients.append(self.flat(q_change))
        _, last = self.determinant_steps(roots)
        annihilators = old.T.nullspace()
        obstruction = Matrix.vstack(*(vector.T for vector in annihilators)) if annihilators else zeros(0, old.rows)
        jq = Matrix.hstack(*change_quotients)
        rhs = Matrix.vstack(remainder, obstruction * self.flat(quotient))
        test = Matrix.vstack(last, obstruction * jq)
        try:
            result, parameters = test.gauss_jordan_solve(rhs)
        except ValueError:
            return None
        final = result.subs({parameter: 0 for parameter in parameters})
        altered = [a - b for a, b in zip(coefficients, self.inject_constant(prefix, final), strict=True)]
        new_quotient, new_remainder = self.right_division(altered, self.sigma(roots[-1]))
        assert new_remainder == self.zero
        earlier = self.image_witness(roots[:-1], new_quotient)
        assert earlier is not None
        return earlier + [final]


def verify():
    random = Random(20261130)
    checked = unique = singular = inconsistent = 0
    for signs, central in [((), False), ((1,), False), ((-1,), False), ((1, -1), False),
                           ((-1, -1), False), ((-1, -1), True), ((1, -1, -1), False)]:
        algebra = Clifford(signs, central_null=central)
        def random_value():
            return Matrix([random.randint(-2, 2) for _ in range(algebra.d)])
        for count in range(1, 5):
            for repeat in (False, True):
                roots = [random_value() for _ in range(count)]
                if repeat:
                    # Equal to the image of the final root under the twist.
                    roots[0] = algebra.sigma(roots[-1])
                direct = algebra.direct_matrix(roots)
                det, _ = algebra.determinant_steps(roots)
                assert det == direct.det()
                if det:
                    unique += 1
                else:
                    singular += 1
                corrections = [random_value() for _ in roots]
                given = algebra.variation(roots, corrections)
                recovered = algebra.image_witness(roots, given)
                assert recovered is not None and algebra.variation(roots, recovered) == given
                candidate = [random_value() for _ in roots]
                recovered = algebra.image_witness(roots, candidate)
                # An independent full-system rank check is used for the arbitrary datum.
                solvable = direct.row_join(algebra.flat(candidate)).rank() == direct.rank()
                assert (recovered is not None) == solvable
                if recovered is None:
                    inconsistent += 1
                else:
                    assert algebra.variation(roots, recovered) == candidate
                checked += 1

    h = Clifford((-1, -1), central_null=True)
    one, i, j, k = h.basis
    double_root = [i, i]
    assert h.image_witness(double_root, [one, h.zero]) is None
    assert h.variation(double_root, [j, -j]) == [2*k, h.zero]
    assert h.variation(double_root, [j+one+i, -j-one-i]) == [2*k, h.zero]
    assert len(h.direct_matrix(double_root).nullspace()) == 2
    real_block = [h.zero, h.zero, i]
    assert h.image_witness(real_block, [one, h.zero, h.zero]) is None
    example = [h.zero, j, i]
    lifts = h.image_witness(real_block, example)
    assert lifts is not None and h.variation(real_block, lifts) == example
    # The final evaluation alone can pass while the earlier image fails.
    triple_root = [h.zero, h.zero, h.zero]
    bad = [h.zero, one, h.zero]
    assert h.right_eval(bad, h.zero) == h.zero
    assert h.image_witness(triple_root, bad) is None

    twisted = Clifford((1,))
    one, e = twisted.basis
    assert twisted.direct_matrix([e, e]).det() == -4
    assert twisted.direct_matrix([e, -e]).rank() == 2
    assert twisted.image_witness([e, -e], [one, twisted.zero]) is None
    b = twisted.image_witness([e, -e], [-e, one])
    assert b is not None and twisted.variation([e, -e], b) == [-e, one]

    print(f"{checked} determinant and compatibility cases: {unique} invertible, "
          f"{singular} singular, {inconsistent} incompatible arbitrary dual parts")
    print("All five targeted repeated-root and grade-twist fixtures passed.")


if __name__ == "__main__":
    verify()
