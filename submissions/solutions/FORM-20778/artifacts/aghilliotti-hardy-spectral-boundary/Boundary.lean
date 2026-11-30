import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic

noncomputable section
open Set Filter
open scoped Topology Interval

namespace VolterraBoundary

def disk : Set ℂ := Metric.ball 0 1

def u (z : ℂ) : ℂ := -Complex.log (1 - z)
def L (z : ℂ) : ℂ := 1 + u z
def symbol (b : ℝ) (z : ℂ) : ℂ := u z - (b : ℂ) * Complex.log (L z)
def W (b : ℝ) (s : ℂ) (z : ℂ) : ℂ := Complex.exp (s * symbol b z)

lemma disk_norm {z : ℂ} (hz : z ∈ disk) : ‖z‖ < 1 := by
  simpa [disk, Metric.mem_ball, dist_zero_right] using hz

lemma one_sub_slit {z : ℂ} (hz : z ∈ disk) : 1-z ∈ Complex.slitPlane := by
  apply Complex.mem_slitPlane_iff.mpr
  left
  have h := Complex.re_le_norm z
  simp only [Complex.sub_re, Complex.one_re]
  linarith [disk_norm hz]

lemma L_lower {z : ℂ} (hz : z ∈ disk) : 1-Real.log 2 < (L z).re := by
  have hnorm : ‖1-z‖ < 2 := by
    calc
      _ ≤ ‖(1 : ℂ)‖ + ‖z‖ := norm_sub_le _ _
      _ < 2 := by simp only [norm_one]; linarith [disk_norm hz]
  have hne : 1-z ≠ 0 := Complex.slitPlane_ne_zero (one_sub_slit hz)
  have hlog : Real.log ‖1-z‖ < Real.log 2 :=
    Real.strictMonoOn_log (norm_pos_iff.mpr hne) (by norm_num : (2 : ℝ) ∈ Ioi 0) hnorm
  simpa only [L, u, Complex.add_re, Complex.one_re, Complex.neg_re, Complex.log_re,
    sub_eq_add_neg] using sub_lt_sub_left hlog 1

lemma log_two_lt_one : Real.log 2 < 1 := by
  apply (Real.log_lt_iff_lt_exp (by norm_num : 0 < (2 : ℝ))).mpr
  have hh := Real.one_add_inv_pow_le_exp (n := 2)
  norm_num at hh
  linarith

lemma L_slit {z : ℂ} (hz : z ∈ disk) : L z ∈ Complex.slitPlane := by
  exact Complex.mem_slitPlane_iff.mpr (Or.inl ((sub_pos.mpr log_two_lt_one).trans (L_lower hz)))

lemma u_deriv {z : ℂ} (hz : z ∈ disk) : HasDerivAt u (1-z)⁻¹ z := by
  unfold u
  have hlin : HasDerivAt (fun t : ℂ => 1-t) (-1) z := by
    convert (hasDerivAt_const z (1 : ℂ)).sub (hasDerivAt_id z) using 1
    · rfl
    · simp
  change HasDerivAt (-(Complex.log ∘ fun t : ℂ => 1-t)) (1-z)⁻¹ z
  simpa only [mul_neg, mul_one, neg_neg] using
    ((Complex.hasDerivAt_log (one_sub_slit hz)).comp z hlin).neg

lemma symbol_deriv (b : ℝ) {z : ℂ} (hz : z ∈ disk) :
    HasDerivAt (symbol b) ((1 - (b : ℂ) * (L z)⁻¹) * (1-z)⁻¹) z := by
  have hu := u_deriv hz
  have hL : HasDerivAt L (1-z)⁻¹ z := by
    change HasDerivAt ((fun _ : ℂ => (1 : ℂ)) + u) (1-z)⁻¹ z
    simpa only [zero_add] using (hasDerivAt_const z (1 : ℂ)).add hu
  have hlog := (Complex.hasDerivAt_log (L_slit hz)).comp z hL
  unfold symbol
  convert hu.sub (hlog.const_mul (b : ℂ)) using 1
  · rfl
  · ring

lemma symbol_bounded_imaginary (b : ℝ) (z : ℂ) :
    |(symbol b z).im| ≤ Real.pi + |b| * Real.pi := by
  have hu : |(u z).im| ≤ Real.pi := by
    simpa [u, Complex.neg_im, Complex.log_im] using Complex.abs_arg_le_pi (1-z)
  have hlog : |(Complex.log (L z)).im| ≤ Real.pi := by
    simpa only [Complex.log_im] using Complex.abs_arg_le_pi (L z)
  have heq : (symbol b z).im = (u z).im - b*(Complex.log (L z)).im := by
    simp [symbol, Complex.sub_im, Complex.mul_im]
  rw [heq]
  calc
    _ ≤ |(u z).im| + |b * (Complex.log (L z)).im| := abs_sub _ _
    _ ≤ _ := by rw [abs_mul]; gcongr

lemma symbol_zero (b : ℝ) : symbol b 0 = 0 := by simp [symbol,u,L]

lemma W_deriv (b : ℝ) (s : ℂ) {z : ℂ} (hz : z ∈ disk) :
    HasDerivAt (W b s) (s * deriv (symbol b) z * W b s z) z := by
  have hg : HasDerivAt (symbol b) (deriv (symbol b) z) z :=
    (symbol_deriv b hz).deriv.symm ▸ symbol_deriv b hz
  change HasDerivAt (fun z => Complex.exp (s * symbol b z))
    (s * deriv (symbol b) z * Complex.exp (s * symbol b z)) z
  rw [mul_comm]
  exact (hg.const_mul s).cexp

def solvesResolvent (b : ℝ) (s : ℂ) (F h : ℂ → ℂ) : Prop :=
  F 0 = h 0 ∧
  ∀ z ∈ disk, HasDerivAt F (deriv h z + s * deriv (symbol b) z * F z) z

/-- The concrete proposed right-hand side has a unique holomorphic solution on the disc.
The Hardy norm comparison for this function is handled separately. -/
theorem explicit_preimage (b : ℝ) (s : ℂ) :
    solvesResolvent b s (fun z => W b s z * (1+s*symbol b z)) (W b s) := by
  constructor
  · simp [W, symbol_zero]
  intro z hz
  have hg : HasDerivAt (symbol b) (deriv (symbol b) z) z :=
    (symbol_deriv b hz).deriv.symm ▸ symbol_deriv b hz
  have hw := W_deriv b s hz
  rw [hw.deriv]
  have h := hw.mul ((hasDerivAt_const z (1 : ℂ)).add (hg.const_mul s))
  convert h using 1
  simp only [Pi.add_apply, zero_add]
  ring

theorem preimage_unique (b : ℝ) (s : ℂ) {F G h : ℂ → ℂ}
    (hF : solvesResolvent b s F h) (hG : solvesResolvent b s G h) : EqOn F G disk := by
  let H := fun z => (F z-G z) * W b (-s) z
  have hd : ∀ z ∈ disk, HasDerivAt H 0 z := by
    intro z hz
    have hh := ((hF.2 z hz).sub (hG.2 z hz)).mul (W_deriv b (-s) hz)
    convert hh using 1
    simp only [Pi.sub_apply]
    ring
  have ho : IsOpen disk := Metric.isOpen_ball
  have hp : IsPreconnected disk := (convex_ball (0 : ℂ) 1).isPreconnected
  have h0 : (0 : ℂ) ∈ disk := by simp [disk]
  intro z hz
  have hconst := ho.is_const_of_deriv_eq_zero hp
    (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hd x hx).deriv) hz h0
  change (F z-G z) * W b (-s) z = (F 0-G 0) * W b (-s) 0 at hconst
  rw [hF.1, hG.1, sub_self, zero_mul, mul_eq_zero] at hconst
  exact sub_eq_zero.mp (hconst.resolve_right (Complex.exp_ne_zero _))


lemma half_norm_sq {z : ℂ} (hz : z ∈ disk) :
    ‖W 2 (1/2) z‖ ^ 2 = (‖1-z‖ * ‖L z‖ ^ 2)⁻¹ := by
  have h1 : 0 < ‖1-z‖ := norm_pos_iff.mpr (Complex.slitPlane_ne_zero (one_sub_slit hz))
  have hL : 0 < ‖L z‖ := norm_pos_iff.mpr (Complex.slitPlane_ne_zero (L_slit hz))
  have hre : (symbol 2 z).re = -Real.log ‖1-z‖ - 2 * Real.log ‖L z‖ := by
    simp [symbol, u, Complex.sub_re, Complex.mul_re, Complex.log_re, Complex.neg_re]
  have hexp : 2 * ((1/2 : ℂ) * symbol 2 z).re = (symbol 2 z).re := by
    rw [show (1/2 : ℂ) = ((1/2 : ℝ) : ℂ) by norm_num, Complex.mul_re]
    simp
  unfold W
  rw [Complex.norm_exp, ← Real.exp_nat_mul, Nat.cast_ofNat, hexp, hre,
    sub_eq_add_neg, Real.exp_add, Real.exp_neg, Real.exp_log h1,
    Real.exp_neg, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hL]
  rw [mul_inv_rev, mul_comm]

open MeasureTheory Real

/-- The exact one-variable majorant and minorant for the critical Hardy comparison. -/
theorem endpoint_comparison (q : ℝ) (hq : 0 < q) :
    IntegrableOn (fun t : ℝ => (t * (1 + log t ^ 2))⁻¹) (Ioo 0 q) ∧
    ¬ IntegrableOn (fun t : ℝ => t⁻¹) (Ioo 0 q) := by
  constructor
  · have h := integrableOn_Ioi_zero_inv_mul_one_add_log_sq (b := 1) one_ne_zero
    have he : Ioo (0 : ℝ) q ⊆ Ioi 0 := fun _ ht => ht.1
    exact (by simpa only [one_mul] using h : IntegrableOn
      (fun t : ℝ => (t * (1 + log t ^ 2))⁻¹) (Ioi 0)).mono_set he
  · intro h
    have hp : IntegrableOn (fun t : ℝ => t ^ (-1 : ℝ)) (Ioo 0 q) := by
      simpa only [Real.rpow_neg_one] using h
    exact (lt_irrefl (-1 : ℝ)) ((intervalIntegral.integrableOn_Ioo_rpow_iff hq).mp hp)


def F (z : ℂ) : ℂ := Complex.exp ((1/2 : ℂ)*u z)

lemma F_div_L {z : ℂ} (hz : z ∈ disk) : F z * (L z)⁻¹ = W 2 (1/2) z := by
  have hL := Complex.slitPlane_ne_zero (L_slit hz)
  unfold F W symbol
  rw [show (1 / 2 : ℂ) * (u z - ↑(2 : ℝ) * Complex.log (L z)) =
    (1 / 2 : ℂ) * u z - Complex.log (L z) by push_cast; ring]
  simp only [Complex.exp_sub, Complex.exp_log hL, div_eq_mul_inv]

lemma F_norm_sq {z : ℂ} (hz : z ∈ disk) :
    ‖F z‖ ^ 2 = ‖1-z‖⁻¹ := by
  have h1 : 0 < ‖1-z‖ := norm_pos_iff.mpr (Complex.slitPlane_ne_zero (one_sub_slit hz))
  have he : (2 : ℝ) * ((1/2 : ℂ)*u z).re = -Real.log ‖1-z‖ := by
    rw [show (1/2 : ℂ) = ((1/2 : ℝ) : ℂ) by norm_num, Complex.mul_re]
    simp [u, Complex.neg_re, Complex.log_re]
  unfold F
  rw [Complex.norm_exp, ← Real.exp_nat_mul, Nat.cast_ofNat, he, Real.exp_neg, Real.exp_log h1]

def majorant (t : ℝ) : ℝ := (t * (1 + log t ^ 2))⁻¹

lemma majorant_mono : AntitoneOn majorant (Ioi 0) := by
  let d := fun t : ℝ => t * (1 + log t ^ 2)
  have hd {t : ℝ} (ht : t ∈ Ioi (0 : ℝ)) : HasDerivAt d ((1+log t)^2) t := by
    have ht' : 0 < t := ht
    have hlog := Real.hasDerivAt_log ht'.ne'
    have h := (hasDerivAt_id t).mul ((hasDerivAt_const t (1 : ℝ)).add (hlog.pow 2))
    convert h using 1
    all_goals first | rfl | (simp only [Pi.add_apply, Pi.pow_apply, id_eq, Nat.cast_ofNat, zero_add]; field_simp [ht'.ne']; ring)
  have hm : MonotoneOn d (Ioi 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi 0)
    · intro t ht
      exact (hd ht).continuousAt.continuousWithinAt
    · intro t ht
      exact (hd (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hd (interior_subset ht)).deriv]
      positivity
  intro a ha b hb hab
  exact inv_anti₀ (by change 0 < a * (1 + log a ^ 2); have : 0 < a := ha; positivity)
    (hm ha hb hab)

lemma W_norm_majorant {z : ℂ} (hz : z ∈ disk) (hv : ‖1-z‖ ≤ 1)
    {t : ℝ} (ht : 0 < t) (htv : t ≤ ‖1-z‖) :
    ‖W 2 (1/2) z‖ ^ 2 ≤ majorant t := by
  have hpos : 0 < ‖1-z‖ := ht.trans_le htv
  have hlog : log ‖1-z‖ ≤ 0 := log_nonpos hpos.le hv
  have hre : (L z).re = 1 - log ‖1-z‖ := by
    simp [L, u, Complex.add_re, Complex.one_re, Complex.neg_re, Complex.log_re,
      sub_eq_add_neg]
  have hnorm := Complex.re_le_norm (L z)
  rw [hre] at hnorm
  have hs : 1 + log ‖1-z‖ ^ 2 ≤ ‖L z‖ ^ 2 := by
    have hl : 0 ≤ 1 - log ‖1-z‖ := by linarith
    have := pow_le_pow_left₀ hl hnorm 2
    nlinarith
  rw [half_norm_sq hz]
  calc
    _ ≤ majorant ‖1-z‖ := by
      apply inv_anti₀ (by positivity)
      exact mul_le_mul_of_nonneg_left hs hpos.le
    _ ≤ majorant t := majorant_mono ht hpos htv


def circle (r t : ℝ) : ℂ := (r : ℂ) * Complex.exp (Complex.I * (t : ℂ))

lemma circle_norm (r t : ℝ) : ‖circle r t‖ = |r| := by
  simp [circle, Complex.norm_exp_I_mul_ofReal, Complex.norm_real]

lemma chord_sq (r t : ℝ) :
    ‖1-circle r t‖^2 = (1-r)^2 + r * ‖1-circle 1 t‖^2 := by
  have hunit := Complex.norm_exp_I_mul_ofReal t
  have hunit' := congrArg (fun w : ℝ => w^2) hunit
  rw [Complex.sq_norm, Complex.normSq_apply] at hunit'
  simp only [circle, Complex.ofReal_one, one_mul, Complex.sq_norm, Complex.normSq_apply,
    Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero, zero_sub]
  linear_combination (r^2-r) * hunit'

lemma chord_lower {r t : ℝ} (hr : 1/2 ≤ r) (ht : |t| ≤ π) :
    |t| / π ≤ ‖1-circle r t‖ := by
  have hs := Real.mul_abs_le_abs_sin (x := t/2) (by rw [abs_div, abs_two]; linarith)
  rw [abs_div, abs_two] at hs
  have hp : 0 ≤ |t| / π := by positivity
  have hu : ‖1-circle 1 t‖ = 2 * |sin (t/2)| := by
    simp only [circle, Complex.ofReal_one, one_mul]
    rw [norm_sub_rev, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_two]
  have heq : ‖1-circle r t‖ ^ 2 = (1-r)^2 + r * ‖1-circle 1 t‖^2 := chord_sq r t
  rw [show (2 / π) * (|t| / 2) = |t| / π by ring] at hs
  have hlow : 2 * (|t| / π) ≤ ‖1-circle 1 t‖ := by rw [hu]; linarith
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * (|t|/π)) hlow 2
  have hr' := mul_le_mul_of_nonneg_right hr (sq_nonneg ‖1-circle 1 t‖)
  by_contra! hn
  have hv := pow_lt_pow_left₀ hn (norm_nonneg _) (by decide : (2 : ℕ) ≠ 0)
  nlinarith [sq_nonneg (1-r), sq_nonneg (|t|/π)]


def uniformConstant : ℝ := ((1/2 : ℝ) * (1-log 2)^2)⁻¹

lemma uniform_upper {r t : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (ht : 0 < |t|) (hπ : |t| < π) :
    ‖W 2 (1/2) (circle r t)‖ ^ 2 ≤ uniformConstant + majorant (|t|/π) := by
  have hz : circle r t ∈ disk := by
    simp only [disk, Metric.mem_ball, dist_zero_right, circle_norm, abs_of_pos hr.1]
    exact hr.2
  have hbase : 0 < 1 - log 2 := sub_pos.mpr log_two_lt_one
  have hL : 1 - log 2 ≤ ‖L (circle r t)‖ :=
    (L_lower hz).le.trans (Complex.re_le_norm _)
  have hL2 := pow_le_pow_left₀ hbase.le hL 2
  have hmajor : 0 ≤ majorant (|t| / π) := by unfold majorant; positivity
  have hconst : 0 ≤ uniformConstant := by unfold uniformConstant; positivity
  have hbound (hv : 1/2 ≤ ‖1-circle r t‖) :
      ‖W 2 (1/2) (circle r t)‖ ^ 2 ≤ uniformConstant := by
    rw [half_norm_sq hz]
    exact inv_anti₀ (by positivity) (mul_le_mul hv hL2 (by positivity) (by positivity))
  by_cases hsmall : r < 1/2
  · have htri := norm_sub_le (1 - circle r t) (-circle r t)
    have htri' : (1 : ℝ) ≤ ‖1-circle r t‖ + r := by simpa [circle_norm, abs_of_pos hr.1] using htri
    linarith [hbound (by linarith : (1/2 : ℝ) ≤ ‖1-circle r t‖)]
  by_cases hv : ‖1-circle r t‖ ≤ 1
  · have h := W_norm_majorant hz hv (by positivity : 0 < |t|/π) (chord_lower (by linarith) hπ.le)
    linarith
  · linarith [hbound (by linarith : (1/2 : ℝ) ≤ ‖1-circle r t‖)]


open scoped ENNReal

def angleMeasure : Measure ℝ := volume.restrict (Ioo (0 : ℝ) π)

def halfHardyBound (sign : ℝ) (f : ℂ → ℂ) : Prop :=
  ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ r ∈ Ioo (0 : ℝ) 1,
    (∫⁻ t, ENNReal.ofReal (‖f (circle r (sign*t))‖^2) ∂angleMeasure) ≤ C

theorem W_halfHardyBound {sign : ℝ} (hs : |sign| = 1) : halfHardyBound sign (W 2 (1/2)) := by
  have hIg : IntegrableOn majorant (Ioi (0 : ℝ)) := by
    change IntegrableOn (fun t : ℝ => (t * (1 + log t^2))⁻¹) (Ioi 0)
    simpa only [one_mul] using (integrableOn_Ioi_zero_inv_mul_one_add_log_sq (b := 1) one_ne_zero)
  have hIm : IntegrableOn (fun t => majorant (t/π)) (Ioo (0 : ℝ) π) := by
    have hm : IntegrableOn (fun t => majorant (t/π)) (Ioi (0 : ℝ)) := by
      simpa only [div_eq_mul_inv, zero_mul] using
        (integrableOn_Ioi_comp_mul_right_iff majorant 0 (inv_pos.mpr pi_pos)).mpr (by simpa using hIg)
    exact hm.mono_set (fun _ ht => ht.1)
  have hsum : IntegrableOn (fun t => uniformConstant + majorant (t/π)) (Ioo (0 : ℝ) π) :=
    (integrableOn_const (measure_Ioo_lt_top.ne)).add hIm
  have hpos : ∀ᵐ t ∂angleMeasure, 0 ≤ uniformConstant + majorant (t/π) := by
    apply (ae_restrict_iff' measurableSet_Ioo).mpr
    filter_upwards [] with t ht
    have : 0 < t := ht.1
    unfold uniformConstant majorant
    positivity
  refine ⟨∫⁻ t, ENNReal.ofReal (uniformConstant + majorant (t/π)) ∂angleMeasure,
    lt_top_iff_ne_top.mpr ?_, ?_⟩
  · exact (lintegral_ofReal_ne_top_iff_integrable hsum.aestronglyMeasurable hpos).mpr hsum
  · intro r hr
    apply lintegral_mono_ae
    apply (ae_restrict_iff' measurableSet_Ioo).mpr
    filter_upwards [] with t ht
    have ht' : 0 < t := ht.1
    apply ENNReal.ofReal_le_ofReal
    have habs : |sign*t| = t := by rw [abs_mul, hs, one_mul, abs_of_pos ht']
    have ht0 : 0 < |sign*t| := by rw [habs]; exact ht'
    have htπ : |sign*t| < π := by rw [habs]; exact ht.2
    simpa only [habs] using uniform_upper hr ht0 htπ


lemma chord_upper (t : ℝ) : ‖1-circle 1 t‖ ≤ |t| := by
  simp only [circle, Complex.ofReal_one, one_mul]
  rw [norm_sub_rev]
  simpa only [Real.norm_eq_abs] using norm_exp_I_mul_ofReal_sub_one_le (x := t)

theorem F_no_positiveHardyBound : ¬ halfHardyBound 1 F := by
  rintro ⟨C, hC, hbound⟩
  let J := Ioo (0 : ℝ) 1
  let v := 𝓝[J] (1 : ℝ)
  have : v.NeBot := by
    apply mem_closure_iff_nhdsWithin_neBot.mp
    simp [J, closure_Ioo (zero_ne_one : (0 : ℝ) ≠ 1)]
  let weight := fun r t : ℝ => ENNReal.ofReal (‖1-circle r t‖⁻¹)
  have hw (r : ℝ) : Measurable (weight r) := by
    have hc : Continuous (fun t : ℝ => ‖1-circle r t‖) := by unfold circle; fun_prop
    exact hc.measurable.inv.ennreal_ofReal
  have hlim (t) (ht : t ∈ Ioo (0 : ℝ) π) :
      Tendsto (fun r => weight r t) v (𝓝 (weight 1 t)) := by
    have ht' : 0 < t := ht.1
    have htπ : |t| ≤ π := by rw [abs_of_pos ht']; exact ht.2.le
    have hz : ‖1-circle 1 t‖ ≠ 0 := by
      exact (lt_of_lt_of_le (by positivity : 0 < |t|/π) (chord_lower (by norm_num) htπ)).ne'
    have hc : Continuous (fun r : ℝ => ‖1-circle r t‖) := by unfold circle; fun_prop
    exact ((ENNReal.continuous_ofReal.continuousAt).comp
      (hc.continuousAt.inv₀ hz)).continuousWithinAt
  have hevent : ∀ᶠ r in v, (∫⁻ t, weight r t ∂angleMeasure) ≤ C := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    convert hbound r hr using 1
    have hr0 : 0 < r := hr.1
    have hrd : ∀ t, circle r t ∈ disk := by
      intro t
      rw [disk, Metric.mem_ball, dist_zero_right, circle_norm, abs_of_pos hr0]
      exact hr.2
    congr 1
    ext t
    simp only [weight, one_mul, F_norm_sq (hrd t)]
  have hf : (∫⁻ t, weight 1 t ∂angleMeasure) ≤ C := calc
    _ = ∫⁻ t, v.liminf (fun r => weight r t) ∂angleMeasure := by
      apply lintegral_congr_ae
      apply (ae_restrict_iff' measurableSet_Ioo).mpr
      filter_upwards [] with t ht
      exact (hlim t ht).liminf_eq.symm
    _ ≤ v.liminf (fun r => ∫⁻ t, weight r t ∂angleMeasure) := lintegral_liminf_le hw
    _ ≤ C := by
      exact (liminf_le_liminf hevent).trans_eq (liminf_const C)
  have hfin : (∫⁻ t, ENNReal.ofReal t⁻¹ ∂angleMeasure) < ⊤ := by
    refine lt_of_le_of_lt (le_trans ?_ hf) hC
    apply lintegral_mono_ae
    apply (ae_restrict_iff' measurableSet_Ioo).mpr
    filter_upwards [] with t ht
    have ht' : 0 < t := ht.1
    have htl : 0 < ‖1-circle 1 t‖ := by
      refine lt_of_lt_of_le (show 0 < |t|/π from by positivity) (chord_lower (by norm_num) ?_)
      rw [abs_of_pos ht']; exact ht.2.le
    apply ENNReal.ofReal_le_ofReal
    exact inv_anti₀ htl (by simpa [abs_of_pos ht'] using chord_upper t)
  have hpos : ∀ᵐ t ∂angleMeasure, 0 ≤ (t : ℝ)⁻¹ := by
    apply (ae_restrict_iff' measurableSet_Ioo).mpr
    filter_upwards [] with t ht
    exact inv_nonneg.mpr ht.1.le
  exact (endpoint_comparison π pi_pos).2
    ((lintegral_ofReal_ne_top_iff_integrable measurable_id.inv.aestronglyMeasurable hpos).mp hfin.ne)


/-- The square-summable radial integrals over the positive and negative semicircles.
Having two finite uniform bounds is equivalent to a single bound for the full circle. -/
def hardyBound (f : ℂ → ℂ) : Prop :=
  halfHardyBound 1 f ∧ halfHardyBound (-1) f

lemma hardyBound_congr {f g : ℂ → ℂ} (h : EqOn f g disk) (hf : hardyBound f) : hardyBound g := by
  have hhalf (sign : ℝ) (hs : halfHardyBound sign f) : halfHardyBound sign g := by
    obtain ⟨C, hC, hbound⟩ := hs
    refine ⟨C, hC, fun r hr => ?_⟩
    convert hbound r hr using 1
    congr 1
    ext t
    have hd : circle r (sign*t) ∈ disk := by
      rw [disk, Metric.mem_ball, dist_zero_right, circle_norm, abs_of_pos hr.1]
      exact hr.2
    rw [h hd]
  exact ⟨hhalf _ hf.1, hhalf _ hf.2⟩

def G (z : ℂ) : ℂ := W 2 (1/2) z * (1+(1/2 : ℂ)*symbol 2 z)

lemma F_controlled_by_G {z : ℂ} (hz : z ∈ disk) :
    ‖F z‖^2 ≤ exp (64+4*π) + 16*‖G z‖^2 := by
  let K := 64 + 4*π
  have hre : (L z).re = 1-log ‖1-z‖ := by
    simp [L, u, Complex.add_re, Complex.one_re, Complex.neg_re, Complex.log_re, sub_eq_add_neg]
  have hLp : 0 < (L z).re := (sub_pos.mpr log_two_lt_one).trans (L_lower hz)
  have him : |(L z).im| ≤ π := by
    simpa [L, u, Complex.add_im, Complex.neg_im, Complex.log_im] using
      Complex.abs_arg_le_pi (1-z)
  have hLnorm := Complex.norm_le_abs_re_add_abs_im (L z)
  rw [abs_of_pos hLp] at hLnorm
  by_cases hlarge : K ≤ ‖L z‖
  · have hx : 0 < ‖L z‖ := hLp.trans_le (Complex.re_le_norm _)
    have h64 : 64 ≤ ‖L z‖ := by dsimp [K] at hlarge; linarith [pi_pos]
    have h4π : 4*π ≤ ‖L z‖ := by dsimp [K] at hlarge; linarith
    have hlog : log ‖L z‖ ≤ ‖L z‖ / 8 := by
      have heq : ‖L z‖ = (‖L z‖/16) * 16 := by ring
      have hh := Real.log_le_sub_one_of_pos (by positivity : 0 < ‖L z‖/16)
      have h16 : log 16 ≤ 4 := by
        rw [show (16 : ℝ) = 2^4 by norm_num, Real.log_pow]
        norm_num
        linarith [log_two_lt_one]
      nth_rw 1 [heq]
      rw [Real.log_mul (by positivity) (by norm_num)]
      linarith
    have hreal : (1+(1/2 : ℂ)*symbol 2 z).re = (1+(L z).re)/2 - log ‖L z‖ := by
      rw [show (1/2 : ℂ) = ((1/2 : ℝ) : ℂ) by norm_num]
      simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, symbol, Complex.sub_re,
        Complex.log_re]
      unfold L
      simp only [Complex.add_re, Complex.one_re]
      ring
    have hquot : ‖L z‖ / 4 ≤ ‖1+(1/2 : ℂ)*symbol 2 z‖ := by
      have hh := Complex.re_le_norm (1+(1/2 : ℂ)*symbol 2 z)
      rw [hreal] at hh
      linarith [hLnorm, him, h4π, hlog]
    have hF : ‖F z‖ = ‖W 2 (1/2) z‖ * ‖L z‖ := by
      have hn := congrArg norm (F_div_L hz)
      rw [norm_mul, norm_inv, ← div_eq_mul_inv, div_eq_iff hx.ne'] at hn
      exact hn
    have hab : ‖F z‖ ≤ 4 * ‖G z‖ := by
      unfold G
      rw [norm_mul, hF]
      nlinarith [mul_le_mul_of_nonneg_left hquot (norm_nonneg (W 2 (1/2) z))]
    have hh := pow_le_pow_left₀ (norm_nonneg _) hab 2
    nlinarith [exp_pos K]
  · have hv : 0 < ‖1-z‖ := norm_pos_iff.mpr (Complex.slitPlane_ne_zero (one_sub_slit hz))
    have hlog : -log ‖1-z‖ ≤ K := by
      have hh := Complex.re_le_norm (L z)
      rw [hre] at hh
      linarith [lt_of_not_ge hlarge]
    have hFle : ‖F z‖ ^ 2 ≤ exp K := by
      rw [F_norm_sq hz, ← Real.exp_log hv, ← Real.exp_neg]
      exact exp_le_exp.mpr hlog
    nlinarith [sq_nonneg ‖G z‖]

theorem G_no_halfHardyBound : ¬ halfHardyBound 1 G := by
  intro hG
  obtain ⟨C, hC, hG⟩ := hG
  let K := Real.exp (64+4*π)
  have hK : 0 ≤ K := (Real.exp_pos _).le
  apply F_no_positiveHardyBound
  refine ⟨ENNReal.ofReal K * angleMeasure Set.univ + ENNReal.ofReal 16 * C, ?_, ?_⟩
  · have hmeas : angleMeasure Set.univ ≠ ⊤ := by
      rw [angleMeasure, Measure.restrict_apply_univ]
      exact measure_Ioo_lt_top.ne
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr hmeas),
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top hC⟩
  · intro r hr
    have hG' : (∫⁻ t, ENNReal.ofReal (‖G (circle r t)‖^2) ∂angleMeasure) ≤ C := by
      simpa only [one_mul] using hG r hr
    simp only [one_mul]
    calc
      _ ≤ ∫⁻ t, (ENNReal.ofReal K + ENNReal.ofReal 16 * ENNReal.ofReal (‖G (circle r t)‖^2))
        ∂angleMeasure := by
        apply lintegral_mono
        intro t
        have hd : circle r t ∈ disk := by
          rw [disk, Metric.mem_ball, dist_zero_right, circle_norm, abs_of_pos hr.1]
          exact hr.2
        change ENNReal.ofReal (‖F (circle r t)‖^2) ≤ ENNReal.ofReal K +
          ENNReal.ofReal 16 * ENNReal.ofReal (‖G (circle r t)‖^2)
        rw [← ENNReal.ofReal_mul (by norm_num : 0 ≤ (16 : ℝ)),
          ← ENNReal.ofReal_add hK (by positivity)]
        exact ENNReal.ofReal_le_ofReal (F_controlled_by_G hd)
      _ ≤ _ := by
        rw [lintegral_add_left measurable_const, lintegral_const]
        gcongr
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        gcongr

/-- The exponential at the concrete symbol and parameter belongs to the radial Hardy
class but has no Hardy preimage under the resolvent equation. -/
theorem concrete_boundary_counterexample :
    hardyBound (W 2 (1/2)) ∧
      ¬ ∃ f : ℂ → ℂ, hardyBound f ∧ solvesResolvent 2 (1/2) f (W 2 (1/2)) := by
  refine ⟨⟨W_halfHardyBound (by norm_num), W_halfHardyBound (by norm_num)⟩, ?_⟩
  rintro ⟨f, hf, hp⟩
  have hG : solvesResolvent 2 (1/2) G (W 2 (1/2)) := explicit_preimage 2 (1/2)
  exact G_no_halfHardyBound (hardyBound_congr (preimage_unique 2 (1/2) hp hG) hf).1

#print axioms concrete_boundary_counterexample

end VolterraBoundary
