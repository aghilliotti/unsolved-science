import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

namespace GaussianCollision

/-- For a half-density pullback, the arithmetic mean of the Jacobian along
the chord and the geometric mean of its endpoint Jacobians have equal first derivative. -/
theorem halfDensity_diagonal
    (a chord : ℝ → ℝ) (A B : ℝ) (hA : 0 < A)
    (ha0 : a 0 = A) (hc0 : chord 0 = A)
    (ha : HasDerivAt a B 0) (hc : HasDerivAt chord (B / 2) 0) :
    (Real.sqrt (a 0 * a 0) / chord 0 = 1) ∧
      HasDerivAt (fun t => Real.sqrt (a 0 * a t) / chord t) 0 0 := by
  have hs : Real.sqrt (A*A) = A := by
    rw [← pow_two, Real.sqrt_sq hA.le]
  constructor
  · rw [ha0, hc0, hs, div_self hA.ne']
  · have de := (HasDerivAt.const_mul (a 0) ha).sqrt (by simpa [ha0] using mul_ne_zero hA.ne' hA.ne')
    have div := de.div hc (by simpa [hc0] using hA.ne')
    convert div using 1
    rw [ha0, hc0, hs]
    field_simp
    ring

/-- Relative oscillation of the Gaussian on the packet's spatial support. -/
theorem gaussian_ratio (x R δ : ℝ) (hR : 0 ≤ R) (hδ : 0 ≤ δ)
    (hx : |x - R| ≤ δ) :
    |Real.exp (-(x^2)) / Real.exp (-(R^2)) - 1| ≤
      Real.exp (2*R*δ + δ^2) - 1 := by
  let η : ℝ := 2*R*δ + δ^2
  have hη : 0 ≤ η := by dsimp [η]; positivity
  have hsq : |x^2 - R^2| ≤ η := by
    rw [show x^2 - R^2 = 2*R*(x-R) + (x-R)^2 by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2*R), abs_pow]
    dsimp [η]
    gcongr
  obtain ⟨hlo, hhi⟩ := abs_le.mp hsq
  rw [← Real.exp_sub]
  change |Real.exp (-(x ^ 2) - -(R ^ 2)) - 1| ≤ Real.exp η - 1
  apply abs_le.mpr
  constructor
  · have hh := Real.exp_le_exp.mpr (show -η ≤ -(x^2) - -(R^2) by linarith [hhi])
    have hmid : 2 ≤ Real.exp η + Real.exp (-η) := by
      have hh₁ := Real.add_one_le_exp η
      have hh₂ := Real.add_one_le_exp (-η)
      linarith
    linarith
  · have hh := Real.exp_le_exp.mpr (show -(x^2) - -(R^2) ≤ η by linarith [hlo])
    linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

open MeasureTheory Set

/-- The carrier-frequency independent bound for the modulated kernel error.
The assumption on `d` is the translation estimate from the fundamental theorem of calculus. -/
theorem modulation_error (d : ℝ → E) (D N : ℝ)
    (hd : ∀ t : ℝ, ‖d t‖ ≤ |t| * D) (hD : 0 ≤ D) :
    ‖∫ t in Icc (-1 : ℝ) 1,
      ((Complex.exp ((N*t : ℝ) * Complex.I)) * ((|t|⁻¹ : ℝ) : ℂ)) • d t‖ ≤ 2*D := by
  have hfin : volume (Icc (-1 : ℝ) 1) < ⊤ := by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
  have h := norm_setIntegral_le_of_norm_le_const (f := fun t : ℝ =>
    ((Complex.exp ((N*t : ℝ) * Complex.I)) * ((|t|⁻¹ : ℝ) : ℂ)) • d t) hfin
    (C := D) (fun t _ => by
      by_cases hn : t = 0
      · simpa [hn] using hD
      rw [norm_smul, norm_mul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.norm_real, Real.norm_eq_abs]
      simp only [mul_zero, zero_mul, sub_zero, Real.exp_zero, one_mul,
        abs_of_nonneg (inv_nonneg.mpr (abs_nonneg t))]
      calc
        |t|⁻¹ * ‖d t‖ ≤ |t|⁻¹ * (|t| * D) :=
          mul_le_mul_of_nonneg_left (hd t) (inv_nonneg.mpr (abs_nonneg t))
        _ = D := by rw [← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr hn), one_mul])
  norm_num [measureReal_def, Real.volume_Icc, mul_comm D] at h ⊢
  exact h

/-- Compact summands in the localized Mourre commutator. The bounded operators
EJ and HJ represent the spectral projection and the operator restricted to its range. -/
theorem compact_mourre_remainder (EJ HJ D R : E →L[ℂ] E)
    (hED : IsCompactOperator (EJ.comp D)) (hDE : IsCompactOperator (D.comp EJ))
    (hRE : IsCompactOperator (R.comp EJ)) :
    IsCompactOperator
      ((EJ.comp (D.comp HJ) + HJ.comp (D.comp EJ)) + EJ.comp (R.comp EJ)) := by
  let C := compactOperator (RingHom.id ℂ) E E
  have l : (EJ.comp (D.comp HJ)) ∈ C := by
    change IsCompactOperator (EJ.comp (D.comp HJ))
    rw [← ContinuousLinearMap.comp_assoc]
    exact hED.comp_clm HJ
  have r : (HJ.comp (D.comp EJ)) ∈ C := hDE.clm_comp HJ
  have s : (EJ.comp (R.comp EJ)) ∈ C := hRE.clm_comp EJ
  exact C.add_mem (C.add_mem l r) s

/-- The exact (possibly negatively oriented) shell integral from one side
of the diagonal when the cutoff is divided by the local slope. -/
theorem shell_log (ε a : ℝ) (he : 0 < ε) (ha : 0 < a) :
    (∫ t : ℝ in (ε/a)..ε, t⁻¹) = Real.log a := by
  rw [integral_inv_of_pos (div_pos he ha) he]
  congr 1
  field_simp

/-- The Gaussian factor under the cutoff flow gives the anticommutator weight. -/
theorem flow_weight_derivative (F : ℝ → ℝ) (x c : ℝ) (h0 : F 0 = x)
    (dF : HasDerivAt F (x / (1+x^2)) 0) :
    HasDerivAt (fun s => c*Real.exp (-(F s)^2/2))
      (-(x^2/(1+x^2)) * (c * Real.exp (-(x^2)/2))) 0 := by
  have hp : HasDerivAt (fun s => (F s)^2) (2*x*(x/(1+x^2))) 0 := by
    have e := dF.mul dF
    rw [h0] at e
    have hm : (x/(1+x^2))*x + x*(x/(1+x^2)) = 2*x*(x/(1+x^2)) := by ring
    rw [hm] at e
    change HasDerivAt (fun s : ℝ => F s * F s) (2*x*(x/(1+x^2))) 0 at e
    simpa only [pow_two] using e
  have ht : HasDerivAt (fun s => -(F s)^2/2) (-(x^2/(1+x^2))) 0 := by
    have e := hp.neg.div_const 2
    have he : -(2*x*(x/(1+x^2)))/2 = -(x^2/(1+x^2)) := by ring
    rw [he] at e
    exact e
  have e := HasDerivAt.const_mul c ht.exp
  rw [h0] at e
  convert e using 1
  ring

open Filter Topology
theorem gaussian_polynomial_envelope (C : ℝ) :
    Tendsto (fun R : ℝ => Real.exp (-(R^2)/2) * (C * R^2 + 2)) atTop (𝓝 0) := by
  have hsq : Tendsto (fun R : ℝ => R^2) atTop atTop := tendsto_pow_atTop (by decide)
  have h₁ := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (1/2) (by norm_num)).comp hsq
  have h₂ := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 (1/2) (by norm_num)).comp hsq
  simp only [Real.rpow_one, Real.rpow_zero, one_mul] at h₁ h₂
  have he := (h₁.const_mul C).add (h₂.const_mul 2)
  simp only [mul_zero, add_zero] at he
  refine he.congr ?_
  intro r
  have h : -(1/2 : ℝ) * r^2 = -(r^2)/2 := by ring
  simp only [Function.comp_apply, h]
  ring

end GaussianCollision
