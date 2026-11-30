import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Identities and a bound used in the modular-width reduction.
SOLUTION.md proves the graph construction and the parameterized reductions. -/

namespace ModularDensestSubgraph

/-- Moving `z` below the clique core costs this much in the quadratic bound. -/
theorem deficit_slack (C S ell z : ℚ) :
    C * (C - 1) / 2 + (C / 2 + S) * (-z) - (ell - 1) * (-z)^2 / 2
      - (C - z) * (C - z - 1) / 2 =
      z * (C / 2 - 1 / 2 - S - ell * z / 2) := by ring

/-- The exact gap between a concave quadratic and its secant line. -/
theorem chord_slack (A D a b y : ℚ) :
    A * y - D * y^2 / 2 -
      (A * a - D * a^2 / 2 + (y - a) * (A - D * (a+b) / 2)) =
      D / 2 * (y-a) * (b-y) := by ring

/-- A negative dummy's possible gain is bounded by the mass of all positive values. -/
theorem dummy_gain_bound {I K : Type*} (dummies : Finset I) (positive : Finset K)
    (adjacent_positive : I → Finset K) (deficit : I → ℚ) (mass : K → ℚ) (P : ℚ)
    (deficit_nonneg : ∀ i ∈ dummies, 0 ≤ deficit i)
    (mass_nonneg : ∀ j ∈ positive, 0 ≤ mass j)
    (scope : ∀ i ∈ dummies, adjacent_positive i ⊆ positive)
    (total : ∑ j ∈ positive, mass j ≤ P) :
    (∑ i ∈ dummies, deficit i * (∑ j ∈ adjacent_positive i, mass j)) ≤
      P * (∑ i ∈ dummies, deficit i) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [mul_comm P (deficit i)]
  apply mul_le_mul_of_nonneg_left _ (deficit_nonneg i hi)
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (scope i hi) ?_) total
  intro j hj _
  exact mass_nonneg j hj

/-- Completing one constraint square. Sum this identity over the equation set. -/
theorem complete_constraint_square (x target : ℚ) :
    target^2 / 2 - (x - target)^2 / 2 = target * x - x^2 / 2 := by ring

end ModularDensestSubgraph
