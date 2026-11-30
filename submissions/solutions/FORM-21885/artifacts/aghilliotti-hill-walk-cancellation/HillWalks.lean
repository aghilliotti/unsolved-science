import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic

open scoped BigOperators
open Finset Polynomial

namespace HillWalks

/-- The rational identity yielding the one-negative-step prefix by induction. -/
theorem prefix_identity (m b : ℚ) :
    2 * (2*b-m) * (b-1/2) * (m+1-b) =
      2 * (2*b-2-m) * b * (m+1/2-b) + m*(m+1) := by
  ring

/-- The complete convolution reduces to the forward difference of a polynomial
of degree at most r + 2, at order r + 4. The sign at index b is written
as (-1)^(r+4-b), differing from (-1)^b by a fixed overall sign. -/
theorem convolution_cancellation (r : ℕ) (c a d : ℚ) :
    ∑ b ∈ range (r+5), ((-1 : ℤ) ^ (r+4-b) * (r+4).choose b) •
      (((b : ℚ) + a) * ((b : ℚ) + d) *
        ∏ i ∈ range r, ((b : ℚ) + (c + (i : ℚ)))) = 0 := by
  let P : ℚ[X] := (X + C a) * (X + C d) *
    ∏ i ∈ range r, (X + C (c + (i : ℚ)))
  have hprod : (∏ i ∈ range r, (X + C (c + (i : ℚ)))).natDegree ≤ r := by
    trans ∑ i ∈ range r, (X + C (c + (i : ℚ))).natDegree
    · apply natDegree_prod_le
    · simp only [natDegree_X_add_C, sum_const, card_range, smul_eq_mul, mul_one, le_refl]
  have hdeg : P.natDegree < r+4 := by
    have hquad : ((X + C a) * (X + C d)).natDegree ≤ 2 := by
      apply natDegree_mul_le_of_le (m := 1) (n := 1) <;> simp
    have h : P.natDegree ≤ 2 + r := natDegree_mul_le_of_le hquad hprod
    omega
  have h := congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hdeg) (0 : ℚ)
  rw [fwdDiff_iter_eq_sum_shift] at h
  simpa [P, eval_prod] using h

/-- The four boundary indices give the stated rational prefactor. -/
theorem boundary_identity (m : ℚ) (hm : 2 ≤ m) :
    8/((m+1)*(2*m+3)) + 8*(m+4)/(m*(m+1)^2) +
      24*(2-m)*(m+2)^2/(m^2*(m+1)^2*(2*m-1)) =
      144*(m+2)^2/(m^2*(m+1)^2*(2*m-1)*(2*m+3)) := by
  have h0 : m ≠ 0 := by linarith
  have h1 : m+1 ≠ 0 := by linarith
  have h2 : 2*m-1 ≠ 0 := by linarith
  have h2' : -1 + m*2 ≠ 0 := by linarith
  have h3 : 2*m+3 ≠ 0 := by linarith
  field_simp [h0, h1, h2, h3]
  ring_nf
  field_simp [h2']
  ring

end HillWalks
