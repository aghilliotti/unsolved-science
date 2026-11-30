import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Push
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Ring.GeomSum

set_option maxHeartbeats 1800000
set_option maxRecDepth 2200

namespace FibonacciActual

abbrev F := ZMod 2

/-- Square-free monomials, split into the absent and present highest variable. -/
def Word : ℕ → Type
  | 0 => Unit
  | n + 1 => Sum (Word n) (Word n)

instance wordFintype : (n : ℕ) → Fintype (Word n)
  | 0 => (inferInstance : Fintype Unit)
  | n+1 =>
    letI := wordFintype n
    (inferInstance : Fintype (Sum (Word n) (Word n)))

instance wordDecEq : (n : ℕ) → DecidableEq (Word n)
  | 0 => (inferInstance : DecidableEq Unit)
  | n+1 =>
    letI := wordDecEq n
    (inferInstance : DecidableEq (Sum (Word n) (Word n)))

abbrev Mat (R : Type) (n : ℕ) := Matrix (Word n) (Word n) R
abbrev M := Mat F

def block {R : Type} {n : ℕ} (A B C D : Mat R n) : Mat R (n+1) := Matrix.fromBlocks A B C D

theorem block_mul {R : Type} [Semiring R] {n : ℕ} (A B C D A' B' C' D' : Mat R n) :
    block A B C D * block A' B' C' D' =
      block (A*A' + B*C') (A*B' + B*D') (C*A' + D*C') (C*B' + D*D') :=
  Matrix.fromBlocks_multiply A B C D A' B' C' D'

theorem block_add {R : Type} [Add R] {n : ℕ} (A B C D A' B' C' D' : Mat R n) :
    block A B C D + block A' B' C' D' = block (A+A') (B+B') (C+C') (D+D') :=
  Matrix.fromBlocks_add A B C D A' B' C' D'

theorem block_zero {R : Type} [Zero R] {n : ℕ} : block (0 : Mat R n) 0 0 0 = 0 :=
  Matrix.fromBlocks_zero

def diag {R : Type} [Zero R] {n : ℕ} (A : Mat R n) : Mat R (n+1) := block A 0 0 A

def low {R : Type} [Zero R] {n : ℕ} (A : Mat R n) : Mat R (n+1) := block 0 0 A 0

def up {R : Type} [Zero R] {n : ℕ} (A B : Mat R n) : Mat R (n+1) := block A B 0 A

/-- Multiplication by the product of all variables through the current level. -/
def prodAll : (n : ℕ) → M n
  | 0 => 1
  | n+1 => low (prodAll n)

/-- The coefficient of the highest-variable term in the Fibonacci derivation. -/
def prodExceptLast : (n : ℕ) → M n
  | 0 => 1
  | n+1 => diag (prodAll n)

/-- The partial derivative with respect to the lowest variable. -/
def deriv0 : (n : ℕ) → M n
  | 0 => 0
  | 1 => block (0 : M 0) 1 0 0
  | n+2 => diag (deriv0 (n+1))

/-- The sum of the Fibonacci derivative terms beginning with the derivative of
the variable of index 1. Adding a variable appends one term, the derivative of
that variable multiplied by the product of variables below the old last one. -/
def fibDeriv : (n : ℕ) → M n
  | 0 => 0
  | 1 => 0
  | n+2 => up (fibDeriv (n+1)) (prodExceptLast (n+1))

def witness (n : ℕ) : M n :=
  deriv0 n + fibDeriv n + fibDeriv n * fibDeriv n * deriv0 n * fibDeriv n

/-- The off-diagonal block when one appends a highest variable. -/
def transition (n : ℕ) : M n :=
  let x := deriv0 n
  let y := fibDeriv n
  let d := prodExceptLast n
  d + d*y*x*y + y*d*x*y + y*y*x*d

def extremeTransition (n : ℕ) : M n :=
  let x := deriv0 n
  let y := fibDeriv n
  let p := prodAll n
  p + p*y*x*y + y*p*x*y + y*y*x*p

theorem witness_succ (n : ℕ) :
    witness (n+2) = up (witness (n+1)) (transition (n+1)) := by
  simp only [witness,transition,deriv0,fibDeriv,diag,up, block_mul,
    block_add, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
  congr 1
  noncomm_ring


theorem all_sq (n : ℕ) : prodAll (n+1) * prodAll (n+1) = 0 := by
  change low (prodAll n) * low (prodAll n) = 0
  simp [low, block_mul, block_zero]

theorem all_except (n : ℕ) :
    prodAll (n+2) * prodExceptLast (n+2) = 0 ∧
    prodExceptLast (n+2) * prodAll (n+2) = 0 := by
  change low (prodAll (n+1)) * diag (prodAll (n+1)) = 0 ∧
    diag (prodAll (n+1)) * low (prodAll (n+1)) = 0
  simp [low, diag, block_mul, block_zero, all_sq]

theorem all_x_all (n : ℕ) :
    prodAll (n+2) * deriv0 (n+2) * prodAll (n+2) = 0 := by
  change low (prodAll (n+1)) * diag (deriv0 (n+1)) * low (prodAll (n+1)) = 0
  simp [low, diag, block_mul, block_zero]

theorem all_x_except (n : ℕ) :
    prodAll (n+3) * deriv0 (n+3) * prodExceptLast (n+3) = 0 ∧
    prodExceptLast (n+3) * deriv0 (n+3) * prodAll (n+3) = 0 := by
  change low (prodAll (n+2)) * diag (deriv0 (n+2)) * diag (prodAll (n+2)) = 0 ∧
    diag (prodAll (n+2)) * diag (deriv0 (n+2)) * low (prodAll (n+2)) = 0
  simp [low, diag, block_mul, block_zero, all_x_all]

theorem all_y_x_all (n : ℕ) :
    prodAll (n+3) * fibDeriv (n+3) * deriv0 (n+3) * prodAll (n+3) = 0 := by
  change low (prodAll (n+2)) * up (fibDeriv (n+2)) (prodExceptLast (n+2)) *
    diag (deriv0 (n+2)) * low (prodAll (n+2)) = 0
  simp [low, diag, up, block_mul, block_zero, (all_except n).1]

theorem all_y_x_except (n : ℕ) :
    prodAll (n+4) * fibDeriv (n+4) * deriv0 (n+4) * prodExceptLast (n+4) = 0 ∧
    prodExceptLast (n+4) * fibDeriv (n+4) * deriv0 (n+4) * prodAll (n+4) = 0 := by
  change low (prodAll (n+3)) * up (fibDeriv (n+3)) (prodExceptLast (n+3)) *
      diag (deriv0 (n+3)) * diag (prodAll (n+3)) = 0 ∧
    diag (prodAll (n+3)) * up (fibDeriv (n+3)) (prodExceptLast (n+3)) *
      diag (deriv0 (n+3)) * low (prodAll (n+3)) = 0
  simp [low, diag, up, block_mul, block_zero, (all_except (n+1)).1, all_y_x_all]

theorem transition_diag (n : ℕ) :
    transition (n+5) = diag (extremeTransition (n+4)) := by
  let p := prodAll (n+4)
  let d := prodExceptLast (n+4)
  let x := deriv0 (n+4)
  let y := fibDeriv (n+4)
  have hpd : p*d = 0 := (all_except (n+2)).1
  have hdp : d*p = 0 := (all_except (n+2)).2
  have hpxd : p*x*d = 0 := (all_x_except (n+1)).1
  have hdxp : d*x*p = 0 := (all_x_except (n+1)).2
  have hpyxd : p*y*x*d = 0 := (all_y_x_except n).1
  have hdyxp : d*y*x*p = 0 := (all_y_x_except n).2
  change diag p + diag p * up y d * diag x * up y d +
      up y d * diag p * diag x * up y d +
      up y d * up y d * diag x * diag p = diag (p + p*y*x*y + y*p*x*y + y*y*x*p)
  simp only [diag, up, block_mul, block_add, Matrix.zero_mul, Matrix.mul_zero,
    add_zero, zero_add, add_mul, hpd, hdp, hpyxd, hdyxp]
  congr 1
  noncomm_ring [hpxd, hdxp, hdyxp]

theorem extreme_succ (n : ℕ) :
    extremeTransition (n+5) = low (extremeTransition (n+4)) := by
  let p := prodAll (n+4)
  let d := prodExceptLast (n+4)
  let x := deriv0 (n+4)
  let y := fibDeriv (n+4)
  have hpd : p*d = 0 := (all_except (n+2)).1
  have hdp : d*p = 0 := (all_except (n+2)).2
  have hpxd : p*x*d = 0 := (all_x_except (n+1)).1
  have hdxp : d*x*p = 0 := (all_x_except (n+1)).2
  have hpyxd : p*y*x*d = 0 := (all_y_x_except n).1
  have hdyxp : d*y*x*p = 0 := (all_y_x_except n).2
  change low p + low p * up y d * diag x * up y d +
      up y d * low p * diag x * up y d +
      up y d * up y d * diag x * low p = low (p + p*y*x*y + y*p*x*y + y*y*x*p)
  simp only [low, diag, up, block_mul, block_add, Matrix.zero_mul, Matrix.mul_zero,
    add_zero, zero_add, add_mul, hpd, hdp, hpyxd, hdyxp]
  congr 1
  noncomm_ring [hpxd, hdxp, hdyxp]



theorem witness_next (n : ℕ) :
    witness (n+1) = up (witness n) (transition n) := by
  cases n with
  | zero => simp [witness, transition, deriv0, fibDeriv, up, prodExceptLast]
  | succ n => exact witness_succ n

abbrev P := Polynomial F
open Polynomial

noncomputable section

def liftCoeff {n : ℕ} (A : M n) : Mat P n := A.map Polynomial.C

def resolvent : (n : ℕ) → Mat P n
  | 0 => 1
  | n+1 => up (resolvent n)
    ((X : P) • (resolvent n * liftCoeff (transition n) * resolvent n))

theorem block_one {R : Type} [Zero R] [One R] {n : ℕ} :
    block (1 : Mat R n) 0 0 1 = 1 := by
  exact Matrix.fromBlocks_one

theorem block_sub {R : Type} [Sub R] {n : ℕ} (A B C D A' B' C' D' : Mat R n) :
    block A B C D - block A' B' C' D' =
      block (A-A') (B-B') (C-C') (D-D') := by
  ext (i|i) (j|j) <;> rfl

theorem block_smul {R S : Type} [SMul S R] {n : ℕ} (x : S) (A B C D : Mat R n) :
    x • block A B C D = block (x • A) (x • B) (x • C) (x • D) := by
  exact Matrix.fromBlocks_smul x A B C D

theorem lift_block {n : ℕ} (A B C D : M n) :
    liftCoeff (block A B C D) =
      block (liftCoeff A) (liftCoeff B) (liftCoeff C) (liftCoeff D) := by
  ext (i|i) (j|j) <;> rfl

theorem lift_zero {n : ℕ} : liftCoeff (0 : M n) = 0 := by simp [liftCoeff]

theorem resolvent_right (n : ℕ) :
    (1 - (X : P) • liftCoeff (witness n)) * resolvent n = 1 := by
  induction n with
  | zero => simp [resolvent, witness, deriv0, fibDeriv, lift_zero]
  | succ n ih =>
    rw [witness_next, resolvent]
    unfold up
    rw [lift_block, lift_zero, block_smul, smul_zero, ← block_one, block_sub]
    simp only [sub_zero, zero_sub, block_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      ih]
    congr 1
    rw [Matrix.mul_smul, ← mul_assoc, ← mul_assoc, ih, one_mul, neg_mul, Matrix.smul_mul, add_neg_cancel]

def block00 {R : Type} {n : ℕ} (A : Mat R (n+1)) : Mat R n :=
  A.submatrix Sum.inl Sum.inl
def block01 {R : Type} {n : ℕ} (A : Mat R (n+1)) : Mat R n :=
  A.submatrix Sum.inl Sum.inr
def block10 {R : Type} {n : ℕ} (A : Mat R (n+1)) : Mat R n :=
  A.submatrix Sum.inr Sum.inl
def block11 {R : Type} {n : ℕ} (A : Mat R (n+1)) : Mat R n :=
  A.submatrix Sum.inr Sum.inr

theorem block_eta {R : Type} {n : ℕ} (A : Mat R (n+1)) :
    block (block00 A) (block01 A) (block10 A) (block11 A) = A := by
  ext (i|i) (j|j) <;> rfl

theorem block01_sandwich_low {R : Type} [Semiring R] {n : ℕ}
    (A B : Mat R (n+1)) (C : Mat R n) :
    block01 (A * low C * B) = block01 A * C * block01 B := by
  conv_lhs =>
    rw [← block_eta A, ← block_eta B]
  simp only [low, block_mul, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
  rfl

def lowerTower {R : Type} [Zero R] (C : Mat R 4) : (n : ℕ) → Mat R (n+4)
  | 0 => C
  | n+1 => low (lowerTower C n)

def lowerCorner {R : Type} : (n : ℕ) → Mat R (n+4) → Mat R 4
  | 0, A => A
  | n+1, A => lowerCorner n (block01 A)

theorem lowerCorner_add {R : Type} [Add R] (n : ℕ) (A B : Mat R (n+4)) :
    lowerCorner n (A+B) = lowerCorner n A + lowerCorner n B := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change lowerCorner n (block01 A + block01 B) = _
    exact ih _ _

theorem lowerCorner_smul {R S : Type} [SMul S R] (n : ℕ) (s : S) (A : Mat R (n+4)) :
    lowerCorner n (s • A) = s • lowerCorner n A := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change lowerCorner n (s • block01 A) = _
    exact ih _

theorem lowerTower_transition (n : ℕ) :
    extremeTransition (n+4) = lowerTower (extremeTransition 4) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change extremeTransition (n+5) = low (lowerTower (extremeTransition 4) n)
    rw [extreme_succ, ih]

theorem lift_lowerTower (C : M 4) (n : ℕ) :
    liftCoeff (lowerTower C n) = lowerTower (liftCoeff C) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [lowerTower, low, lift_block, lift_zero, ih]

theorem lowerCorner_sandwich_tower {R : Type} [Semiring R]
    (C : Mat R 4) (n : ℕ) (A B : Mat R (n+4)) :
    lowerCorner n (A * lowerTower C n * B) =
      lowerCorner n A * C * lowerCorner n B := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change lowerCorner n (block01 (A * low (lowerTower C n) * B)) = _
    rw [block01_sandwich_low]
    exact ih _ _

def cornerSeries (n : ℕ) : Mat P 4 := lowerCorner n (resolvent (n+4))
def boundaryBlock : Mat P 4 := liftCoeff (extremeTransition 4)

theorem cornerSeries_recurrence (n : ℕ) :
    cornerSeries (n+2) =
    (X : P) • (cornerSeries n * boundaryBlock * cornerSeries (n+1) +
      cornerSeries (n+1) * boundaryBlock * cornerSeries n) := by
  let R := resolvent (n+4)
  let U := (X : P) • (R * liftCoeff (transition (n+4)) * R)
  let E := lowerTower boundaryBlock n
  have hE : liftCoeff (transition (n+5)) = diag E := by
    rw [transition_diag, lowerTower_transition]
    simp [diag, lift_block, lift_zero, E, boundaryBlock, lift_lowerTower]
  have heq : resolvent (n+5) = up R U := rfl
  have hCn : cornerSeries n = lowerCorner n R := rfl
  have hCnext : cornerSeries (n+1) = lowerCorner n U := rfl
  change lowerCorner (n+1)
    ((X : P) • (resolvent (n+5) * liftCoeff (transition (n+5)) * resolvent (n+5))) = _
  rw [heq, hE, lowerCorner_smul]
  change (X : P) • lowerCorner n (block01 (up R U * diag E * up R U)) = _
  have hb : block01 (up R U * diag E * up R U) = R*E*U + U*E*R := by
    simp only [up, diag, block_mul, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
    rfl
  rw [hb, lowerCorner_add]
  simp only [E, lowerCorner_sandwich_tower, hCn, hCnext]


def criticalSeries (n : ℕ) : Mat P 4 := (X : P) • (boundaryBlock * cornerSeries n)

theorem criticalSeries_recurrence (n : ℕ) :
    criticalSeries (n+2) = criticalSeries n * criticalSeries (n+1) +
      criticalSeries (n+1) * criticalSeries n := by
  unfold criticalSeries
  rw [cornerSeries_recurrence]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_add, mul_assoc, ← smul_add]

def atOne {n : ℕ} (A : Mat P n) : M n :=
  A.map (Polynomial.evalRingHom 1)

theorem atOne_add {n : ℕ} (A B : Mat P n) : atOne (A+B) = atOne A+atOne B :=
by
  ext i j
  exact map_add (Polynomial.evalRingHom 1) _ _

theorem atOne_mul {n : ℕ} (A B : Mat P n) : atOne (A*B) = atOne A*atOne B :=
  Matrix.map_mul

theorem atOne_zero {n : ℕ} : atOne (0 : Mat P n) = 0 := by simp [atOne]

theorem one_recurrence (n : ℕ) :
    atOne (criticalSeries (n+2)) =
      atOne (criticalSeries n) * atOne (criticalSeries (n+1)) +
      atOne (criticalSeries (n+1)) * atOne (criticalSeries n) := by
  rw [criticalSeries_recurrence, atOne_add, atOne_mul, atOne_mul]

/-- Only these finite matrix equalities need to be checked for the seed. -/
def SeedCheck : Prop :=
  atOne (criticalSeries 0) ≠ 0 ∧
  atOne (criticalSeries 1) ≠ 0 ∧
  atOne (criticalSeries 2) ≠ 0 ∧
  atOne (criticalSeries 3) = atOne (criticalSeries 0) ∧
  atOne (criticalSeries 4) = atOne (criticalSeries 1)

theorem one_period (h : SeedCheck) :
    ∀ n, atOne (criticalSeries (n+3)) = atOne (criticalSeries n)
  | 0 => h.2.2.2.1
  | 1 => h.2.2.2.2
  | n+2 => by
    rw [show (n+2)+3 = (n+3)+2 by omega, one_recurrence (n+3), one_recurrence n,
      one_period h n, show n+3+1 = (n+1)+3 by omega, one_period h (n+1)]

theorem one_ne_zero (h : SeedCheck) : ∀ n, atOne (criticalSeries n) ≠ 0
  | 0 => h.1
  | 1 => h.2.1
  | 2 => h.2.2.1
  | n+3 => by rw [one_period h n]; exact one_ne_zero h n

def MatrixFactor (r : ℕ) (A : Mat P 4) : Prop :=
  ∃ B : Mat P 4, A = (X : P)^r • B

theorem matrixFactor_addMul {p q : ℕ} {A B : Mat P 4}
    (hA : MatrixFactor p A) (hB : MatrixFactor q B) :
    MatrixFactor (p+q) (A*B+B*A) := by
  obtain ⟨A0,rfl⟩ := hA
  obtain ⟨B0,rfl⟩ := hB
  refine ⟨A0*B0+B0*A0, ?_⟩
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [mul_comm ((X : P)^q) ((X : P)^p), ← pow_add, smul_add]

theorem matrixFactor_down {p q : ℕ} (hpq : p ≤ q) {A : Mat P 4}
    (hA : MatrixFactor q A) : MatrixFactor p A := by
  obtain ⟨B, rfl⟩ := hA
  refine ⟨(X : P)^(q-p) • B, ?_⟩
  rw [smul_smul, ← pow_add, Nat.add_sub_of_le hpq]

theorem criticalSeries_factor : ∀ n, MatrixFactor (n+1) (criticalSeries n)
  | 0 => ⟨boundaryBlock * cornerSeries 0, by simp [criticalSeries]⟩
  | 1 => by
    have h : cornerSeries 1 =
        (X : P) • (resolvent 4 * liftCoeff (transition 4) * resolvent 4) := rfl
    refine ⟨boundaryBlock * (resolvent 4 * liftCoeff (transition 4) * resolvent 4), ?_⟩
    rw [criticalSeries, h, Matrix.mul_smul, smul_smul, pow_two]
  | n+2 => by
    rw [criticalSeries_recurrence]
    apply matrixFactor_down (q := (n+1)+(n+2)) (by omega)
    exact matrixFactor_addMul (criticalSeries_factor n) (criticalSeries_factor (n+1))

theorem criticalSeries_large (h : SeedCheck) (n : ℕ) :
    ∃ i j : Word 4, n+1 ≤ (criticalSeries n i j).natDegree := by
  obtain ⟨i,j,hij⟩ : ∃ i j : Word 4, atOne (criticalSeries n) i j ≠ 0 := by
    by_contra! H
    exact one_ne_zero h n (by ext i j; exact H i j)
  have hne : criticalSeries n i j ≠ 0 := by
    intro hh
    apply hij
    simp [atOne, hh]
  obtain ⟨A,hA⟩ := criticalSeries_factor n
  have hdvd : (X : P)^(n+1) ∣ criticalSeries n i j := by
    exact ⟨A i j, by rw [hA]; rfl⟩
  refine ⟨i,j,?_⟩
  simpa using (monic_X_pow (n+1) : ((X : P)^(n+1)).Monic).natDegree_le_of_dvd hne hdvd


theorem lift_pow {n : ℕ} (A : M n) (r : ℕ) : liftCoeff (A^r) = liftCoeff A^r :=
  Matrix.map_pow A (Polynomial.C : F →+* P) r

theorem resolvent_if_killed {n m : ℕ} (h : witness n ^ m = 0) :
    resolvent n = ∑ j ∈ Finset.range m, ((X : P) • liftCoeff (witness n))^j := by
  let A := (X : P) • liftCoeff (witness n)
  let S := ∑ j ∈ Finset.range m, A^j
  have he : A^m=0 := by
    dsimp [A]
    rw [smul_pow, ← lift_pow, h, lift_zero, smul_zero]
  have hleft : S * (1-A)=1 := by
    dsimp [S]
    rw [geom_sum_mul_neg, he, sub_zero]
  have hright : (1-A)*resolvent n=1 := resolvent_right n
  calc
    resolvent n = (S * (1-A))*resolvent n := by rw [hleft, one_mul]
    _ = S*((1-A)*resolvent n) := mul_assoc _ _ _
    _ = S := by rw [hright, mul_one]

theorem resolvent_degree {n m : ℕ} (h : witness n ^ m = 0) (i j : Word n) :
    (resolvent n i j).natDegree ≤ m-1 := by
  rw [resolvent_if_killed h, Matrix.sum_apply]
  apply natDegree_sum_le_of_forall_le
  intro k hk
  simp only [smul_pow, ← lift_pow]
  change (((X : P)^k) * C ((witness n ^ k) i j)).natDegree ≤ m-1
  have hh := natDegree_mul_le (p := (X : P)^k) (q := C ((witness n ^ k) i j))
  rw [natDegree_X_pow, natDegree_C, add_zero] at hh
  exact hh.trans (by have := Finset.mem_range.mp hk; omega)

theorem lowerCorner_degree (n d : ℕ) (A : Mat P (n+4))
    (h : ∀ i j, (A i j).natDegree ≤ d) (i j : Word 4) :
    (lowerCorner n A i j).natDegree ≤ d := by
  induction n with
  | zero => exact h _ _
  | succ n ih => exact ih _ (fun i j => h (Sum.inl i) (Sum.inr j))

theorem criticalSeries_degree {n m : ℕ} (h : witness (n+4)^m = 0) (i j : Word 4) :
    (criticalSeries n i j).natDegree ≤ 1+(m-1) := by
  have hg (a b : Word 4) : (cornerSeries n a b).natDegree ≤ m-1 :=
    lowerCorner_degree n (m-1) _ (resolvent_degree h) a b
  change (((X : P) * (boundaryBlock * cornerSeries n) i j)).natDegree ≤ 1+(m-1)
  apply natDegree_mul_le.trans
  rw [natDegree_X]
  gcongr
  rw [Matrix.mul_apply]
  apply natDegree_sum_le_of_forall_le
  intro k _
  apply natDegree_mul_le.trans
  change (C (extremeTransition 4 i k)).natDegree + (cornerSeries n k j).natDegree ≤ m-1
  rw [natDegree_C, zero_add]
  exact hg k j

/-- For arbitrary powers, the actual truncated derivative matrices have a
nonzero power in some finite dimension, given only the exact finite seed. -/
theorem witness_not_nilpotent (seed : SeedCheck) (m : ℕ) :
    ∃ n, witness n ^ m ≠ 0 := by
  refine ⟨m+5, ?_⟩
  intro h
  have hh : witness ((m+1)+4)^m=0 := h
  obtain ⟨i,j,hb⟩ := criticalSeries_large seed (m+1)
  have := criticalSeries_degree hh i j
  omega


def atOneResolvent : (n : ℕ) → M n
  | 0 => 1
  | n+1 => up (atOneResolvent n) (atOneResolvent n * transition n * atOneResolvent n)

theorem atOne_liftCoeff {n : ℕ} (A : M n) : atOne (liftCoeff A) = A := by
  ext i j
  exact eval_C

theorem atOne_X_smul {n : ℕ} (A : Mat P n) : atOne ((X : P) • A) = atOne A := by
  ext i j
  change eval 1 (X * A i j) = eval 1 (A i j)
  rw [eval_mul, eval_X, one_mul]

theorem atOne_up {n : ℕ} (A B : Mat P n) : atOne (up A B) = up (atOne A) (atOne B) := by
  ext (i|i) (j|j)
  · rfl
  · rfl
  · exact eval_zero (x := (1 : F))
  · rfl

theorem atOne_resolvent (n : ℕ) : atOne (resolvent n) = atOneResolvent n := by
  induction n with
  | zero =>
    change (1 : Mat P 0).map _ = 1
    exact Matrix.map_one _ (map_zero _) (map_one _)
  | succ n ih =>
    rw [resolvent, atOneResolvent, atOne_up, atOne_X_smul, atOne_mul, atOne_mul,
      atOne_liftCoeff, ih]

/-- The two initial matrices, computed using at most five square-free variables. -/
def seed0 : M 4 := extremeTransition 4 * atOneResolvent 4
def seed1 : M 4 := extremeTransition 4 *
  (atOneResolvent 4 * transition 4 * atOneResolvent 4)

def combine {R : Type} [Semiring R] (A B : Mat R 4) : Mat R 4 := A*B+B*A

def FiniteSeedCheck : Prop :=
  seed0 ≠ 0 ∧ seed1 ≠ 0 ∧ combine seed0 seed1 ≠ 0 ∧
  combine seed1 (combine seed0 seed1) = seed0 ∧
  combine (combine seed0 seed1) seed0 = seed1

theorem seed0_eq : atOne (criticalSeries 0) = seed0 := by
  change atOne ((X : P) • (liftCoeff (extremeTransition 4) * resolvent 4)) = _
  rw [atOne_X_smul, atOne_mul, atOne_liftCoeff, atOne_resolvent]
  rfl

theorem seed1_eq : atOne (criticalSeries 1) = seed1 := by
  change atOne ((X : P) • (liftCoeff (extremeTransition 4) *
    ((X : P) • (resolvent 4 * liftCoeff (transition 4) * resolvent 4)))) = _
  rw [atOne_X_smul, atOne_mul, atOne_liftCoeff, atOne_X_smul, atOne_mul, atOne_mul,
    atOne_liftCoeff, atOne_resolvent]
  rfl

theorem seed_from_finite (h : FiniteSeedCheck) : SeedCheck := by
  have h2 : atOne (criticalSeries 2) = combine seed0 seed1 := by
    change atOne (criticalSeries (0+2)) = _
    rw [one_recurrence 0, seed0_eq, seed1_eq]
    rfl
  have h3 : atOne (criticalSeries 3) = seed0 := by
    change atOne (criticalSeries (1+2)) = _
    rw [one_recurrence 1, seed1_eq, h2]
    exact h.2.2.2.1
  have h4 : atOne (criticalSeries 4) = seed1 := by
    change atOne (criticalSeries (2+2)) = _
    rw [one_recurrence 2, h2, h3]
    exact h.2.2.2.2
  unfold SeedCheck
  rw [seed0_eq, seed1_eq, h2, h3, h4]
  exact ⟨h.1, h.2.1, h.2.2.1, rfl, rfl⟩

theorem actual_fibonacci_counterexample (seed : FiniteSeedCheck) (m : ℕ) :
    ∃ n, (deriv0 n + fibDeriv n + fibDeriv n * fibDeriv n * deriv0 n * fibDeriv n)^m ≠ 0 :=
  witness_not_nilpotent (seed_from_finite seed) m

#print axioms actual_fibonacci_counterexample

end
end FibonacciActual
