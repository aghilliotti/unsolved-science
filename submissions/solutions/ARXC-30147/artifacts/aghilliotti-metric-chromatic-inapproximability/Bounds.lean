import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Lean.Elab.Tactic.Omega

namespace MetricChromatic

/-- On an edge without an interior center, the least distances to external centers
at its two endpoints must both vanish if endpoint routes cover the whole edge. -/
theorem endpoint_distances_zero (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (cover : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → a + t ≤ 1 / 2 ∨ b + (1 - t) ≤ 1 / 2) :
    a = 0 ∧ b = 0 := by
  constructor
  · by_contra hn
    have hpos : 0 < min a 1 := lt_min (lt_of_le_of_ne ha (Ne.symm hn)) (by norm_num)
    have hle : min a 1 ≤ 1 := min_le_right _ _
    have hleft : min a 1 ≤ a := min_le_left _ _
    rcases cover (1 / 2 - min a 1 / 2) (by linarith) (by linarith) with h | h <;> linarith
  · by_contra hn
    have hpos : 0 < min b 1 := lt_min (lt_of_le_of_ne hb (Ne.symm hn)) (by norm_num)
    have hle : min b 1 ≤ 1 := min_le_right _ _
    have hright : min b 1 ≤ b := min_le_left _ _
    rcases cover (1 / 2 + min b 1 / 2) (by linarith) (by linarith) with h | h <;> linarith

/-- The forward distances from cycle vertices to same-color edge centers would
have to strictly increase and return to the initial value. -/
theorem support_cycle_impossible (n : ℕ) (hn : 0 < n) (a : ℕ → ℝ)
    (step : ∀ i < n, 1 < (1 - a i) + a (i + 1)) (closed : a n = a 0) : False := by
  have climb : ∀ m, m ≤ n → a 0 ≤ a m := by
    intro m
    induction m with
    | zero => intro; exact le_rfl
    | succ m ih =>
      intro hm
      have hlo := ih (by omega)
      have hstep := step m (by omega)
      linarith
  have hle := climb (n - 1) (by omega)
  have hstep := step (n - 1) (by omega)
  rw [show n - 1 + 1 = n by omega, closed] at hstep
  linarith

open scoped BigOperators in
/-- A nonempty induced subgraph with at most k times (order minus one)
edges has a vertex of degree strictly less than 2*k. -/
theorem has_low_degree {V : Type} [Fintype V] (k : ℕ) (hk : 0 < k)
    (hV : 0 < Fintype.card V) (degree : V → ℕ)
    (bound : (∑ v, degree v) ≤ 2 * k * (Fintype.card V - 1)) :
    ∃ v, degree v < 2 * k := by
  by_contra hn
  push Not at hn
  have hcount : Fintype.card V * (2 * k) ≤ ∑ v, degree v := by
    simpa using (Finset.sum_le_sum (s := Finset.univ) (fun v _ => hn v))
  have heq : Fintype.card V = (Fintype.card V - 1) + 1 := by omega
  rw [heq, Nat.add_mul, one_mul, Nat.mul_comm (Fintype.card V - 1)] at hcount
  omega

end MetricChromatic
