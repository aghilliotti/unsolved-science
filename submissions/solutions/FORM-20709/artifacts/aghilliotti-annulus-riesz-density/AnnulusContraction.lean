import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace AnnulusContraction

/-- The radial entrance density divided by the ball equilibrium density is an
increasing function of the radius. The recurrent-case correction adds a constant. -/
theorem radial_ratio_monotone {t a b u v : ℝ}
    (ha : 0 ≤ a) (hu : 0 ≤ u) (huv : u ≤ v) (ht : v < t) :
    a / (t^2-u^2) - b ≤ a / (t^2-v^2) - b := by
  have hv : 0 ≤ v := hu.trans huv
  have hu2 := (sq_le_sq₀ hu hv).2 huv
  have hvt := (sq_lt_sq₀ hv (by linarith : 0 ≤ t)).2 ht
  apply sub_le_sub_right
  exact div_le_div_of_nonneg_left ha (by linarith) (by linarith)

/-- A cut below the threshold of a nonnegative weighted density retains at
most its original share of the total mass. -/
theorem mass_below_cut {X : Type*} [MeasurableSpace X]
    (ω : Measure X) [IsProbabilityMeasure ω] (H : Set X)
    (hH : MeasurableSet H) (f : X → ℝ) (hf : Integrable f ω)
    (c : ℝ) (hbelow : ∀ x ∈ H, f x ≤ c)
    (habove : ∀ x ∈ Hᶜ, c ≤ f x)
    (hmass : (∫ x, f x ∂ω) ≤ 1) :
    (∫ x in H, f x ∂ω) ≤ ω.real H := by
  let q := ω.real H
  let x := ∫ v in H, f v ∂ω
  let y := ∫ v in Hᶜ, f v ∂ω
  have hc : ω.real Hᶜ = 1-q := by rw [measureReal_compl hH, probReal_univ]
  have hq : 0 ≤ q := ENNReal.toReal_nonneg
  have hq' : 0 ≤ 1-q := hc ▸ ENNReal.toReal_nonneg
  have hx : x ≤ q*c := by
    have h := setIntegral_mono_on hf.integrableOn (integrable_const c).integrableOn hH hbelow
    simpa [x, q, setIntegral_const, smul_eq_mul] using h
  have hy : (1-q)*c ≤ y := by
    have h := setIntegral_mono_on (integrable_const c).integrableOn hf.integrableOn hH.compl habove
    simpa [y, setIntegral_const, smul_eq_mul, hc] using h
  have ht : x+y ≤ 1 := by
    dsimp [x, y]
    rw [integral_add_compl hH hf]
    exact hmass
  have hl := mul_le_mul_of_nonneg_left hx hq'
  have hr := mul_le_mul_of_nonneg_left hy hq
  have hsum := mul_le_mul_of_nonneg_left ht hq
  change x ≤ q
  nlinarith

/-- The hole mass starts at q and is multiplied by at most q at each return. -/
theorem remaining_mass_bound (q : ℝ) (hq : 0 ≤ q)
    (m : ℕ → ℝ) (hstart : m 0 ≤ q) (hstep : ∀ n, m (n+1) ≤ q*m n) (N : ℕ) :
    m N ≤ q^(N+1) := by
  induction N with
  | zero => simpa using hstart
  | succ n ih =>
    apply (hstep n).trans
    rw [pow_succ, mul_comm]
    exact mul_le_mul_of_nonneg_right ih hq

/-- Each finite block of newly emitted annulus mass is bounded by the hole
mass at the start of that block. Taking an increasing limit gives the TV tail. -/
theorem emitted_tail_bound (m a : ℕ → ℝ) (hm : ∀ n, 0 ≤ m n)
    (hstep : ∀ n, a n + m (n+1) ≤ m n) (N k : ℕ) :
    (∑ j ∈ Finset.range k, a (N+j)) ≤ m N := by
  have h (k : ℕ) : (∑ j ∈ Finset.range k, a (N+j)) + m (N+k) ≤ m N := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ← Nat.add_assoc]
      linarith [hstep (N+k)]
  linarith [h k, hm (N+k)]

/-- A common lower mass bound for the unnormalized measures controls the cost
of separately normalizing them. This applies to total variation norm. -/
theorem normalized_difference_bound {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {u v : V} {M N e l : ℝ}
    (hl : 0 < l) (hM : l ≤ M) (hMN : M ≤ N) (hu : ‖u‖ = M)
    (he : ‖v-u‖ ≤ e) (hmass : N-M ≤ e) :
    ‖N⁻¹ • v - M⁻¹ • u‖ ≤ 2*e/l := by
  have hMp : 0 < M := lt_of_lt_of_le hl hM
  have hNp : 0 < N := lt_of_lt_of_le hMp hMN
  have hinv : N⁻¹ ≤ M⁻¹ := (inv_le_inv₀ hNp hMp).2 hMN
  have hdecomp : N⁻¹ • v - M⁻¹ • u = N⁻¹ • (v-u) + (N⁻¹-M⁻¹) • u := by
    rw [smul_sub, sub_smul]
    abel
  calc
    _ ≤ ‖N⁻¹ • (v-u)‖ + ‖(N⁻¹-M⁻¹) • u‖ := by rw [hdecomp]; exact norm_add_le _ _
    _ ≤ N⁻¹*e + (M⁻¹-N⁻¹)*M := by
      rw [norm_smul, norm_smul, hu, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (by positivity : 0 ≤ N⁻¹), abs_of_nonpos (sub_nonpos.mpr hinv)]
      rw [neg_sub]
      linarith [mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ N⁻¹)]
    _ = (e+(N-M))/N := by field_simp
    _ ≤ 2*e/N := (div_le_div_iff_of_pos_right hNp).2 (by linarith)
    _ ≤ 2*e/l := div_le_div_of_nonneg_left (by linarith [norm_nonneg (v-u)]) hl (hM.trans hMN)

end AnnulusContraction
