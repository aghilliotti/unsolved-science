import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

namespace GridObstructions

noncomputable def cap (c r : ℝ) : ℝ :=
  c * (c+r) * (c+r-1) / (2*r)

theorem cap_difference {c r : ℝ} (hr : 2 ≤ r) :
    cap c (r-1) - cap c r = (c/2) * ((c^2-c)/(r*(r-1))-1) := by
  have h₁ : r ≠ 0 := by linarith
  have h₂ : r - 1 ≠ 0 := by linarith
  unfold cap
  field_simp
  ring

theorem strict_drop {c r : ℝ} (hr : 2 ≤ r) (hc : 2*r ≤ c) :
    3*c/2 < cap c (r-1) - cap c r := by
  have hc0 : 0 < c := by linarith
  have hden : 0 < r*(r-1) := mul_pos (by linarith) (by linarith)
  have hproduct : 0 ≤ (c-2*r)*(c+2*r-1) := by
    exact mul_nonneg (by linarith) (by linarith)
  have hdiff : 4 * (r*(r-1)) < c^2-c := by
    nlinarith
  have hratio : 4 < (c^2-c)/(r*(r-1)) :=
    (lt_div_iff₀ hden).2 hdiff
  rw [cap_difference hr]
  nlinarith [mul_pos hc0 (sub_pos.mpr hratio)]

/-- An index in the suffix and an index in the prefix of consecutive rounds
have difference at least two when the batch is shorter than a round. -/
theorem suffix_prefix_gap {h r a b i j : ℕ}
    (short : r < h) (split : a+b=r)
    (hi : h-a ≤ i) (hj : j < b) : j+2 ≤ i := by
  omega

end GridObstructions

#print axioms GridObstructions.cap_difference
#print axioms GridObstructions.strict_drop
#print axioms GridObstructions.suffix_prefix_gap
