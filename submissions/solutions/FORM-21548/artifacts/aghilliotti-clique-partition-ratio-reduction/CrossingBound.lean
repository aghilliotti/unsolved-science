import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

open scoped BigOperators

namespace CliqueRatio

private theorem consecutive_nonnegative (a : ℤ) : 0 ≤ a * (a - 1) := by
  by_cases h : a ≤ 0
  · exact mul_nonneg_of_nonpos_of_nonpos h (by omega)
  · exact mul_nonneg (by omega) (by omega)

/-- The contribution of a clique to the edge-count inequality, doubled. -/
theorem crossing_bound (a b : ℤ) :
    2 * (a * b) ≤ 2 + a * (a - 1) + 2 * (b * (b - 1)) := by
  have first := consecutive_nonnegative (a - b)
  have second := consecutive_nonnegative (b - 1)
  nlinarith only [first, second]

/-- Edge counts of a clique partition of a 3m-clique joined to four m-cliques.
The hypotheses express the three disjoint classes of edges counted once. -/
theorem seven_part_bound {ι : Type*} (cliques : Finset ι)
    (a b : ι → ℤ) (m : ℤ)
    (cross : (∑ i ∈ cliques, a i * b i) = 12 * m ^ 2)
    (insideA : (∑ i ∈ cliques, a i * (a i - 1)) = 3 * m * (3 * m - 1))
    (insideB : (∑ i ∈ cliques, b i * (b i - 1)) = 4 * m * (m - 1)) :
    7 * m ^ 2 + 11 * m ≤ 2 * (cliques.card : ℤ) := by
  have all_cliques := Finset.sum_le_sum (s := cliques) fun i _ => crossing_bound (a i) (b i)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at all_cliques
  rw [cross, insideA, insideB] at all_cliques
  nlinarith only [all_cliques]

theorem lower_constant {m cp : ℤ} (positive : 0 < m)
    (bound : 7 * m ^ 2 + 11 * m ≤ 2 * cp) :
    (7 * (m : ℚ)) ^ 2 / 56 < (cp : ℚ) / 4 := by
  have hcp : 7 * (m : ℚ) ^ 2 + 11 * m ≤ 2 * cp := by exact_mod_cast bound
  have hm : (0 : ℚ) < m := by exact_mod_cast positive
  linarith [hcp, hm]

/-- Nonnegative total weights for the clique patterns (2,1), (2,2), and (3,2).
The edge classes are counted after distributing the weight within each pattern. -/
theorem fractional_pattern_weights {m : ℚ} (hm : 7 ≤ m) :
    ∃ x y z : ℚ,
      0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧
      x + y + 3 * z = (3 * m) * (3 * m - 1) / 2 ∧
      y + z = 2 * m * (m - 1) ∧
      2 * x + 4 * y + 6 * z = 12 * m ^ 2 ∧
      x + y + z = (7 * m ^ 2 + 11 * m) / 2 := by
  have hm₀ : 0 ≤ m := by linarith
  have hm₁ : 0 ≤ m * (m - 7) := mul_nonneg hm₀ (by linarith)
  refine ⟨(3 * m ^ 2 + 15 * m) / 2, (3 * m ^ 2 + 3 * m) / 2,
    (m ^ 2 - 7 * m) / 2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · positivity
  · positivity
  · nlinarith only [hm₁]
  all_goals ring

#print axioms lower_constant
#print axioms seven_part_bound
#print axioms fractional_pattern_weights

end CliqueRatio
