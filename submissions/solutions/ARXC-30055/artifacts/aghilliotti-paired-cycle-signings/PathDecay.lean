import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

namespace PairedCycles

noncomputable def pathDet (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => x
  | n + 2 => x * pathDet x (n+1) - pathDet x n

private theorem step_growth {s x : ℝ} (hs : 0 < s)
    (hgap : s*s+1 < x*s) :
    ∀ n, 0 < pathDet x n ∧ s * pathDet x n < pathDet x (n+1) := by
  intro n
  induction n with
  | zero =>
    have h : 0 < (x-s)*s := by nlinarith only [hgap]
    have hx : s < x := sub_pos.mp (pos_of_mul_pos_left h (le_of_lt hs))
    simpa [pathDet] using And.intro (show (0 : ℝ) < 1 by norm_num) hx
  | succ n ih =>
    obtain ⟨hpos, hstep⟩ := ih
    have hnext := lt_trans (mul_pos hs hpos) hstep
    refine ⟨hnext, ?_⟩
    have h : 0 < (x*s-s*s-1) * pathDet x (n+1) +
        (pathDet x (n+1) - s * pathDet x n) :=
      add_pos (mul_pos (by linarith only [hgap]) hnext) (sub_pos.mpr hstep)
    have hprod : 0 <
        (x * pathDet x (n+1) - pathDet x n - s * pathDet x (n+1))*s := by
      linarith only [h,
        show (x*s-s*s-1) * pathDet x (n+1) + (pathDet x (n+1) - s * pathDet x n)
          = (x * pathDet x (n+1) - pathDet x n - s * pathDet x (n+1))*s by ring]
    simpa only [pathDet] using sub_pos.mp (pos_of_mul_pos_left hprod (le_of_lt hs))

private theorem sqrt_gap {m x : ℝ} (hm : 3 ≤ m) (hx : Real.sqrt (2*m) ≤ x) :
    Real.sqrt m * Real.sqrt m + 1 < x * Real.sqrt m := by
  have hm0 : 0 ≤ m := by linarith
  have hs : Real.sqrt m ^ 2 = m := Real.sq_sqrt hm0
  have hxsq : 2*m ≤ x^2 := by
    rw [← Real.sq_sqrt (show 0 ≤ 2*m by positivity)]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hx 2
  have hsign : 0 ≤ x * Real.sqrt m :=
    mul_nonneg (le_trans (Real.sqrt_nonneg _) hx) (Real.sqrt_nonneg _)
  have hpoly : (m+1)^2 < 2*m*m := by
    have hmul := mul_nonneg (show 0 ≤ m-3 by linarith) (show 0 ≤ m+1 by linarith)
    nlinarith only [hmul]
  have hbound : 2*m*m ≤ (x*Real.sqrt m)^2 := by
    rw [mul_pow, hs]
    exact mul_le_mul_of_nonneg_right hxsq hm0
  have hlt : m+1 < x * Real.sqrt m := by
    by_contra! hge
    exact (not_le_of_gt (lt_of_lt_of_le hpoly hbound))
      (pow_le_pow_left₀ hsign hge 2)
  simpa only [← sq, hs] using hlt

/-- Different odd cycle lengths contribute weights separated by more than m. -/
theorem two_step_growth {m x : ℝ} (hm : 3 ≤ m) (hx : Real.sqrt (2*m) ≤ x) (n : ℕ) :
    m * pathDet x n < pathDet x (n+2) := by
  have hs : 0 < Real.sqrt m := Real.sqrt_pos.2 (by linarith)
  have hgap := sqrt_gap hm hx
  have hfirst := (step_growth hs hgap n).2
  have hsecond := (step_growth hs hgap (n+1)).2
  have hcombined := lt_trans (mul_lt_mul_of_pos_left hfirst hs) hsecond
  simpa only [← mul_assoc, ← sq, Real.sq_sqrt (show 0 ≤ m by linarith)] using hcombined

theorem cactus_thresholds : (2 : ℚ) < 70/33 ∧ (1 : ℚ) < 22/15 ∧
    (22/15 : ℚ) + 2*(70/33) - 6 = -16/55 := by
  norm_num

end PairedCycles

#print axioms PairedCycles.two_step_growth
#print axioms PairedCycles.cactus_thresholds
