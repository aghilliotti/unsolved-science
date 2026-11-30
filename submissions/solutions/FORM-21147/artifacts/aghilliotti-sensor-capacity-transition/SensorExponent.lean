import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace SensorExponent

/-- A positive weighted series of even powers is bounded by its quadratic term
times the sum of the weights. The paper uses binary entropy's coefficients. -/
theorem weighted_power_bound (z : ℝ) (hz0 : 0 ≤ z) (hz1 : z ≤ 1)
    (w : ℕ → ℝ) (hw0 : ∀ j, 0 ≤ w j) (hw : Summable w)
    (hs : Summable (fun j => w j * z^(2*j+2))) :
    (∑' j, w j * z^(2*j+2)) ≤ z^2 * (∑' j, w j) := by
  have hscaled : Summable (fun j => z^2 * w j) := hw.mul_left _
  rw [← tsum_mul_left]
  apply hs.tsum_le_tsum _ hscaled
  intro j
  rw [pow_add, mul_comm (z^2) (w j), ← mul_assoc]
  have hpow : z^(2*j) ≤ 1 := pow_le_one₀ hz0 hz1
  exact mul_le_mul_of_nonneg_right
    (by simpa using mul_le_mul_of_nonneg_left hpow (hw0 j)) (sq_nonneg z)

/-- The exact Bernoulli large-deviation penalty dominates the rate. -/
theorem exponent_bound (a z R : ℝ) (hR : R ≤ z^2)
    (h : 0 < 1 - a^2 * z^2) :
    a^2 * R / 2 ≤ -Real.log (1 - a^2 * z^2) / 2 := by
  have hlog := Real.log_le_sub_one_of_pos h
  have hprod := mul_le_mul_of_nonneg_left hR (sq_nonneg a)
  linarith

/-- Inserting the network capacity law gives the finite majority-error exponent. -/
theorem scaled_exponent_bound (a z R L capacityScale : ℝ)
    (hR : R ≤ z^2) (h : 0 < 1 - a^2 * z^2)
    (hL : 0 ≤ L) (hcapacity : R * L = capacityScale) :
    a^2 * capacityScale / 2 ≤ -Real.log (1 - a^2 * z^2) * L / 2 := by
  have hmul := mul_le_mul_of_nonneg_right (exponent_bound a z R hR h) hL
  rw [← hcapacity]
  calc
    a^2 * (R * L) / 2 = (a^2 * R / 2) * L := by ring
    _ ≤ (-Real.log (1 - a^2 * z^2) / 2) * L := hmul
    _ = -Real.log (1 - a^2 * z^2) * L / 2 := by ring

end SensorExponent
