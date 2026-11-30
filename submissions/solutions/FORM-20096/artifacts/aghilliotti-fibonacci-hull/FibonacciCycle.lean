import Mathlib.Algebra.Polynomial.Monic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! The finite cycle and polynomial degree growth for the Fibonacci resolvent. -/

namespace FibonacciCycle

open Polynomial

abbrev F := ZMod 2
abbrev Mat (R : Type) := Matrix (Fin 3) (Fin 3) R

def comm {R : Type} [Semiring R] (a b : Mat R) : Mat R :=
  a * b + b * a

def seq {R : Type} [Semiring R] (a b : Mat R) : ℕ → Mat R
  | 0 => a
  | 1 => b
  | n + 2 => comm (seq a b n) (seq a b (n + 1))

def first : Mat F := !![0, 1, 0; 1, 0, 0; 1, 1, 0]
def second : Mat F := !![1, 1, 1; 0, 0, 0; 0, 1, 1]
def third : Mat F := !![0, 0, 0; 1, 1, 1; 1, 0, 1]

theorem finite_cycle : comm first second = third ∧ comm second third = first ∧
    comm third first = second := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> decide
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> decide
  · ext i j
    fin_cases i <;> fin_cases j <;> decide

private theorem nonzero_first : first ≠ 0 := by
  intro h
  have bad := congrFun (congrFun h 0) 1
  change (1 : F) = 0 at bad
  exact one_ne_zero bad

private theorem nonzero_second : second ≠ 0 := by
  intro h
  have bad := congrFun (congrFun h 0) 0
  change (1 : F) = 0 at bad
  exact one_ne_zero bad

private theorem nonzero_third : third ≠ 0 := by
  intro h
  have bad := congrFun (congrFun h 1) 0
  change (1 : F) = 0 at bad
  exact one_ne_zero bad

private theorem cycle_three : ∀ n, seq first second (n + 3) = seq first second n
  | 0 => by simpa [seq, finite_cycle.1] using finite_cycle.2.1
  | 1 => by simpa [seq, finite_cycle.1, finite_cycle.2.1] using finite_cycle.2.2
  | n + 2 => by
      change
        comm (seq first second (n + 3)) (seq first second ((n + 1) + 3)) =
          comm (seq first second n) (seq first second (n + 1))
      rw [cycle_three n, cycle_three (n + 1)]

theorem nonzero_cycle : ∀ n, seq first second n ≠ 0
  | 0 => nonzero_first
  | 1 => nonzero_second
  | 2 => by simpa only [seq, finite_cycle.1] using nonzero_third
  | n + 3 => by rw [cycle_three n]; exact nonzero_cycle n

abbrev Poly := Polynomial F

def atOne (A : Mat Poly) : Mat F :=
  A.map (Polynomial.eval 1)

private theorem atOne_comm (A B : Mat Poly) :
    atOne (comm A B) = comm (atOne A) (atOne B) := by
  unfold atOne comm
  rw [Matrix.map_add _ (fun x y => Polynomial.eval_add)]
  let ev : Poly →+* F := Polynomial.evalRingHom 1
  change (A * B).map ev + (B * A).map ev =
    A.map ev * B.map ev + B.map ev * A.map ev
  simp only [Matrix.map_mul]

private theorem evaluation_seq (A B : Mat Poly) :
    ∀ n, atOne (seq A B n) = seq (atOne A) (atOne B) n
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
      simp only [seq, atOne_comm, evaluation_seq A B n, evaluation_seq A B (n + 1)]

def HasFactor (n : ℕ) (A : Mat Poly) : Prop :=
  ∃ B : Mat Poly, A = (X : Poly)^n • B

private theorem factor_comm {p q : ℕ} {A B : Mat Poly}
    (hA : HasFactor p A) (hB : HasFactor q B) :
    HasFactor (p + q) (comm A B) := by
  obtain ⟨A0, rfl⟩ := hA
  obtain ⟨B0, rfl⟩ := hB
  refine ⟨comm A0 B0, ?_⟩
  simp only [comm, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [mul_comm ((X : Poly)^q) ((X : Poly)^p), ← pow_add, smul_add]

private theorem factor_down {p q : ℕ} (hpq : p ≤ q) {A : Mat Poly}
    (hA : HasFactor q A) : HasFactor p A := by
  obtain ⟨B, rfl⟩ := hA
  refine ⟨(X : Poly)^(q-p) • B, ?_⟩
  rw [smul_smul, ← pow_add, Nat.add_sub_of_le hpq]

theorem seq_factor (A B : Mat Poly) (hA : HasFactor 1 A) (hB : HasFactor 2 B) :
    ∀ n, HasFactor (n+1) (seq A B n)
  | 0 => hA
  | 1 => hB
  | n + 2 => by
      rw [seq]
      apply factor_down (q := (n+1)+(n+2)) (by omega)
      exact factor_comm (seq_factor A B hA hB n) (seq_factor A B hA hB (n+1))

theorem unbounded_degree (A B : Mat Poly)
    (hA : HasFactor 1 A) (hB : HasFactor 2 B)
    (hA1 : atOne A = first) (hB1 : atOne B = second)
    (n : ℕ) :
    ∃ i j : Fin 3, n+1 ≤ ((seq A B n) i j).natDegree := by
  have hn : atOne (seq A B n) ≠ 0 := by
    rw [evaluation_seq, hA1, hB1]
    exact nonzero_cycle n
  obtain ⟨i,j,hij⟩ : ∃ i j : Fin 3, atOne (seq A B n) i j ≠ 0 := by
    by_contra! h
    apply hn
    ext i j
    exact h i j
  have hne : seq A B n i j ≠ 0 := by
    intro h
    apply hij
    simp [atOne, h]
  obtain ⟨M,hM⟩ := seq_factor A B hA hB n
  have hdvd : (X : Poly)^(n+1) ∣ seq A B n i j := by
    refine ⟨M i j, ?_⟩
    rw [hM]
    rfl
  refine ⟨i,j,?_⟩
  simpa using (Polynomial.monic_X_pow (n+1) : ((X : Poly)^(n+1)).Monic).natDegree_le_of_dvd hne hdvd

#print axioms finite_cycle
#print axioms unbounded_degree

end FibonacciCycle
