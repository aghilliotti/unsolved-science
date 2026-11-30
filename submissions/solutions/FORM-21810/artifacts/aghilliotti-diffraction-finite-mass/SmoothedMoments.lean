import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

namespace Diffraction

/-- Adding independent symmetric centered terms preserves the fourth-moment
bound. Here u and v are the variances and q and r are the fourth moments.
The expression on the left is the fourth moment after expansion. -/
theorem fourth_moment_add (u v q r : ℝ)
    (hq : q ≤ 3*u^2) (hr : r ≤ 3*v^2) :
    q + r + 6*u*v ≤ 3*(u+v)^2 := by
  nlinarith

/-- Adding a fixed real zero-frequency term preserves the same bound for
raw second and fourth moments. -/
theorem fourth_moment_constant (u q z : ℝ) (hq : q ≤ 3*u^2) :
    q + 6*z^2*u + z^4 ≤ 3*(u+z^2)^2 := by
  nlinarith [sq_nonneg (z^2)]

/-- Algebra after splitting the expectation at half its mean and applying
Cauchy–Schwarz to the upper tail. -/
theorem smoothed_lower_tail (v mean moment probability : ℝ)
    (hv : 0 < v) (hm : 0 ≤ mean) (hmoment : 0 ≤ moment)
    (hp : 0 ≤ probability) (hmean : v ≤ 3*mean^2)
    (hupper : moment ≤ v)
    (hsplit : mean ≤ mean/2 + Real.sqrt (probability*moment)) :
    1/12 ≤ probability := by
  have hhalf : mean/2 ≤ Real.sqrt (probability*moment) := by linarith
  have hsq : (mean/2)^2 ≤ probability*moment := by
    calc
      (mean/2)^2 ≤ Real.sqrt (probability*moment)^2 := by gcongr
      _ = probability*moment := Real.sq_sqrt (mul_nonneg hp hmoment)
  have hmul : probability*moment ≤ probability*v :=
    mul_le_mul_of_nonneg_left hupper hp
  by_contra! h
  have hstrict : 0 < v*(1 - 12*probability) := by
    exact mul_pos hv (by linarith)
  nlinarith

/-- The two nonzero-frequency halves of the explicit intensity sequence. -/
theorem counterexample_intensity_tails :
    HasSum (fun n : ℕ => 2 * (1/4 : ℝ)^(n+1)) (2/3) := by
  have h := (hasSum_geometric_of_lt_one (r := (1/4 : ℝ)) (by norm_num)
    (by norm_num)).mul_left (1/2)
  convert h using 1
  · funext n
    rw [pow_succ]
    ring
  · norm_num

/-- The two nonzero-frequency halves of the absolute-amplitude series. -/
theorem counterexample_amplitude_tails :
    HasSum (fun n : ℕ => 2 * (1/2 : ℝ)^(n+1)) 2 := by
  have h := hasSum_geometric_of_lt_one (r := (1/2 : ℝ)) (by norm_num) (by norm_num)
  convert h using 1
  · funext n
    rw [pow_succ]
    ring
  · norm_num

end Diffraction
