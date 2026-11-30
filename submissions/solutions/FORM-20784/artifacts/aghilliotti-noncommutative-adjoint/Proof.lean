import Std

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

namespace InclineAdjoint

/-- The elements 0, a, b, 1 in increasing order. -/
abbrev R := Fin 4

def zero : R := 0
def one : R := 3
def a : R := 1
def b : R := 2

def add (x y : R) : R := if x.val ≤ y.val then y else x

/-- Composition of the four maps (0,0,0), (0,0,1), (0,1,1), (0,1,2). -/
def mul (x y : R) : R :=
  if x = one then y
  else if y = one then x
  else if x = b then y
  else zero

/-- The induced order comes from the idempotent sum. -/
def le (x y : R) : Prop := add x y = y

instance (x y : R) : Decidable (le x y) :=
  inferInstanceAs (Decidable (add x y = y))

theorem incline_axioms :
    (zero ≠ one) ∧
    (∀ x y z, add (add x y) z = add x (add y z)) ∧
    (∀ x y, add x y = add y x) ∧
    (∀ x, add zero x = x ∧ add x zero = x ∧ add x x = x) ∧
    (∀ x y z, mul (mul x y) z = mul x (mul y z)) ∧
    (∀ x, mul one x = x ∧ mul x one = x ∧ mul zero x = zero ∧ mul x zero = zero) ∧
    (∀ x y z, mul x (add y z) = add (mul x y) (mul x z)) ∧
    (∀ x y z, mul (add x y) z = add (mul x z) (mul y z)) ∧
    (∀ x y, le (mul x y) x ∧ le (mul x y) y) := by decide

abbrev Matrix3 := Fin 3 → Fin 3 → R

def matrix : Matrix3 := fun i j =>
  if i = j then one
  else if i = 2 ∧ j = 1 then a
  else if i = 1 ∧ j = 0 then b
  else zero

def square (M : Matrix3) : Matrix3 := fun i j =>
  add (mul (M i 0) (M 0 j)) (add (mul (M i 1) (M 1 j)) (mul (M i 2) (M 2 j)))

/-- Position (3,1) in the transposed permanent matrix removes row 1
    and column 3. Both minor products use increasing row order. -/
def adjoint31 (M : Matrix3) : R :=
  add (mul (M 1 0) (M 2 1)) (mul (M 1 1) (M 2 0))

theorem counterexample :
    (∀ i j k, le (matrix j k) (matrix i i)) ∧
    square matrix 2 0 = zero ∧
    adjoint31 matrix = a ∧
    square matrix 2 0 ≠ adjoint31 matrix := by decide

#print axioms incline_axioms
#print axioms counterexample

end InclineAdjoint
