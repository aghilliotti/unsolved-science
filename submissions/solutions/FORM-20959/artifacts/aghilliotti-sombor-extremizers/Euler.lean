import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

namespace EulerSombor

noncomputable def weight (a b : ℝ) : ℝ :=
  Real.sqrt (a ^ 2 + a * b + b ^ 2)

lemma weight_nonneg (a b : ℝ) : 0 ≤ weight a b := Real.sqrt_nonneg _

lemma weight_sq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    weight a b ^ 2 = a ^ 2 + a * b + b ^ 2 := by
  unfold weight
  exact Real.sq_sqrt (by positivity)

lemma weight_linear_window {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a + b / 2 ≤ weight a b ∧ weight a b ≤ a + b := by
  have hs := weight_sq ha hb
  have hw := weight_nonneg a b
  constructor <;> by_contra! bad
  · have h := mul_pos (sub_pos.mpr bad) (by linarith : 0 < a + b / 2 + weight a b)
    nlinarith [sq_nonneg b]
  · have h := mul_pos (sub_pos.mpr bad) (by linarith : 0 < weight a b + (a + b))
    nlinarith [mul_nonneg ha hb]

theorem first_remainder {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    0 ≤ weight a b - a - b / 2 ∧
    weight a b - a - b / 2 ≤ 3 * b ^ 2 / (8 * a) := by
  have hl := weight_linear_window ha.le hb
  have hs := weight_sq ha.le hb
  constructor
  · linarith [hl.1]
  rw [le_div_iff₀ (by positivity : 0 < 8 * a)]
  have h := mul_nonneg (show 0 ≤ weight a b - a - b / 2 by linarith [hl.1])
    (show 0 ≤ weight a b - a + b / 2 by linarith [hl.1])
  nlinarith

theorem second_remainder {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    0 ≤ (a + b / 2 + 3 * b ^ 2 / (8 * a)) - weight a b ∧
    (a + b / 2 + 3 * b ^ 2 / (8 * a)) - weight a b ≤ b ^ 3 / a ^ 2 := by
  let r := weight a b - a - b / 2
  have rf := first_remainder ha hb
  have hs := weight_sq ha.le hb
  have hw := weight_linear_window ha.le hb
  have hr : 0 ≤ r := rf.1
  have ha8 : 0 < 8 * a := by positivity
  have h1 : r * (8 * a) ≤ 3 * b ^ 2 := (le_div_iff₀ ha8).mp rf.2
  have h2 := mul_le_mul_of_nonneg_left
    (show weight a b - a + b / 2 ≤ 3 * b / 2 by linarith [hw.2]) hr
  have h3 : 3 * b ^ 2 - 8 * a * r ≤ 6 * r * b := by
    dsimp [r] at *
    nlinarith
  have h4 := mul_le_mul_of_nonneg_right h3 ha.le
  have h5 := mul_le_mul_of_nonneg_right h1 hb
  have h6 : (3 * b ^ 2 - 8 * a * r) * a ≤ 8 * b ^ 3 := by
    nlinarith [mul_nonneg (sq_nonneg b) hb]
  constructor
  · linarith [rf.2]
  · rw [le_div_iff₀ (by positivity : 0 < a ^ 2)]
    rw [show ((a + b / 2 + 3 * b ^ 2 / (8 * a)) - weight a b) * a ^ 2 =
        (3 * b ^ 2 - 8 * a * r) * a / 8 by
      dsimp [r]
      field_simp [ne_of_gt ha]; ring]
    linarith

theorem branch_switch_gap : (1 / 2 : ℝ) < weight 3 2 - weight 2 2 := by
  have h3 := weight_sq (by norm_num : (0 : ℝ) ≤ 3) (by norm_num : (0 : ℝ) ≤ 2)
  have h2 := weight_sq (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) ≤ 2)
  have p3 : 4 < weight 3 2 := by
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (weight_nonneg 3 2)]
  have p2 : weight 2 2 < 7 / 2 := by
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (weight_nonneg 2 2)]
  linarith

/-- For c > d, sufficiently separated linear terms cannot be reversed by
two independently bounded errors. This covers the saturation argument. -/
theorem max_prefers_smaller_defect {n c d ec ed B : ℝ}
    (hec : |ec| ≤ B) (hed : |ed| ≤ B) (hsep : B < (c-d)*n) :
    n ^ 2 + (1/2 - 2*c)*n + ec < n ^ 2 + (1/2 - 2*d)*n + ed := by
  rw [abs_le] at hec hed
  nlinarith [hec.2, hed.1]

/-- The two corrections to the optimal minimum linear slope are nonnegative,
and either structural failure shifts the numerator upward by at least two. -/
theorem min_slope_gap {ss su u : ℕ} (h : u ≤ su)
    (hbad : ss ≠ 0 ∨ su ≠ u) :
    2 ≤ (2 + Real.sqrt 3) * (ss : ℝ) + 2 * ((su : ℝ) - u) := by
  have hr : (u : ℝ) ≤ su := by exact_mod_cast h
  have hs : 0 ≤ Real.sqrt (3 : ℝ) := Real.sqrt_nonneg _
  rcases hbad with hs0 | hu0
  · have hss : 1 ≤ ss := Nat.one_le_iff_ne_zero.mpr hs0
    have hssr : (1 : ℝ) ≤ ss := by exact_mod_cast hss
    nlinarith [mul_nonneg hs (show 0 ≤ (ss : ℝ) by positivity)]
  · have hsu : u + 1 ≤ su := by omega
    have hsur : (u : ℝ) + 1 ≤ su := by exact_mod_cast hsu
    nlinarith [mul_nonneg hs (show 0 ≤ (ss : ℝ) by positivity)]

theorem balancing_lowers_squares {a b : ℤ} (h : b + 2 ≤ a) :
    (a - 1) ^ 2 + (b + 1) ^ 2 + 2 ≤ a ^ 2 + b ^ 2 := by
  nlinarith

/-- Every incidence beyond one at a low-degree support has a strictly positive cost.
The equality case gives the leaf condition for all eventually minimizing templates. -/
theorem minimum_incidence_penalty_iff {ι : Type*} (low : Finset ι) (inc : ι → ℕ)
    (hinc : ∀ i ∈ low, 1 ≤ inc i) {penalty : ℝ} (hp : 0 < penalty) :
    (low.card : ℝ) * penalty ≤ (∑ i ∈ low, (inc i : ℝ)) * penalty ∧
    ((low.card : ℝ) * penalty = (∑ i ∈ low, (inc i : ℝ)) * penalty ↔
      ∀ i ∈ low, inc i = 1) := by
  classical
  have hcount : (low.card : ℝ) = ∑ _i ∈ low, (1 : ℝ) := by simp
  have hpoint : ∀ i ∈ low, (1 : ℝ) ≤ inc i := by
    intro i hi
    exact_mod_cast hinc i hi
  have hsum : (low.card : ℝ) ≤ ∑ i ∈ low, (inc i : ℝ) := by
    rw [hcount]
    exact Finset.sum_le_sum hpoint
  refine ⟨mul_le_mul_of_nonneg_right hsum hp.le, ?_⟩
  constructor
  · intro heq i hi
    by_contra! hbad
    have hgt : 1 < inc i := lt_of_le_of_ne (hinc i hi) (Ne.symm hbad)
    have hgtr : (1 : ℝ) < inc i := by exact_mod_cast hgt
    have hs : (low.card : ℝ) < ∑ j ∈ low, (inc j : ℝ) := by
      rw [hcount]
      exact Finset.sum_lt_sum hpoint ⟨i, hi, hgtr⟩
    exact (ne_of_lt (mul_lt_mul_of_pos_right hs hp)) heq
  · intro hone
    congr 1
    rw [hcount]
    exact Finset.sum_congr rfl (fun i hi => by simp [hone i hi])

end EulerSombor
