import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

open Filter MeasureTheory Set
open scoped Topology Interval ContDiff

namespace CollarArea

noncomputable section

/-- Speed in a product, with the separated speed of the other factor already
measured in its own metric. -/
def speed (vertical horizontal : ℝ) := Real.sqrt (vertical^2+horizontal^2)

theorem speed_projection (v h : ℝ) : |h| ≤ speed v h := by
  unfold speed
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg v])

theorem speed_projection_strict (v h : ℝ) (hv : v ≠ 0) : |h| < speed v h := by
  unfold speed
  rw [← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_lt_sqrt (sq_nonneg h)
  nlinarith [sq_pos_of_ne_zero hv]

/-- Strictness is an actual length assertion, not only an inequality between speeds. -/
theorem product_path_shortening (v h : ℝ → ℝ) (hv : Continuous v) (hh : Continuous h)
    (a b : ℝ) (hab : a < b) (hn : ∃ t ∈ Ioo a b, v t ≠ 0) :
    (∫ t in a..b, |h t|) < ∫ t in a..b, speed (v t) (h t) := by
  apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
  · exact hab
  · exact hh.abs.continuousOn
  · unfold speed
    exact Real.continuous_sqrt.comp ((hv.pow 2).add (hh.pow 2)) |>.continuousOn
  · intro x _
    exact speed_projection _ _
  · obtain ⟨t, ht, hne⟩ := hn
    exact ⟨t, Ioo_subset_Icc_self ht, speed_projection_strict _ _ hne⟩

theorem vertical_length (t v h : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b)
    (hv : Continuous v) (hh : Continuous h) (hderiv : ∀ s, HasDerivAt t (v s) s) :
    |t b-t a| ≤ ∫ s in a..b, speed (v s) (h s) := by
  have hvI : IntervalIntegrable v volume a b := hv.intervalIntegrable _ _
  have habs : IntervalIntegrable (fun s => |v s|) volume a b := hv.abs.intervalIntegrable _ _
  have hspeed : Continuous (fun s => speed (v s) (h s)) := by
    unfold speed
    exact Real.continuous_sqrt.comp ((hv.pow 2).add (hh.pow 2))
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hderiv s) hvI]
  calc
    _ ≤ ∫ s in a..b, |v s| := by
      simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm (f := v) hab
    _ ≤ _ := by
      apply intervalIntegral.integral_mono_on hab habs (hspeed.intervalIntegrable _ _)
      intro s _
      unfold speed
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (h s)])

/-- Pointwise graph area for the exact diagonal metric on the flat collar. -/
theorem collar_density (w dh : ℝ) (hw : 0 ≤ w) (hw1 : w ≤ 1) (hdh : 0 ≤ dh) :
    w * speed w dh ≤ 1+dh := by
  have h1 : speed w dh ≤ w+dh := by
    unfold speed
    apply (Real.sqrt_le_iff).2
    exact ⟨by positivity, by nlinarith [mul_nonneg hw hdh]⟩
  calc
    w * speed w dh ≤ w*(w+dh) := mul_le_mul_of_nonneg_left h1 hw
    _ ≤ 1*(w+dh) := mul_le_mul_of_nonneg_right hw1 (by positivity)
    _ ≤ 1+dh := by linarith

theorem integral_collar_bound (w h dh : ℝ → ℝ) (hw : Continuous w) (hdh : Continuous dh)
    (hderiv : ∀ z, HasDerivAt h (dh z) z)
    (hw01 : ∀ z ∈ Icc (0:ℝ) 1, 0 ≤ w z ∧ w z ≤ 1)
    (hdh0 : ∀ z ∈ Icc (0:ℝ) 1, 0 ≤ dh z) :
    (∫ z in (0:ℝ)..1, w z * speed (w z) (dh z)) ≤ 1+h 1-h 0 := by
  have hLeftCont : Continuous (fun z => w z * speed (w z) (dh z)) := by
    unfold speed
    exact hw.mul (Real.continuous_sqrt.comp ((hw.pow 2).add (hdh.pow 2)))
  have hRightCont : Continuous (fun z => 1+dh z) := continuous_const.add hdh
  have hDhI : IntervalIntegrable dh volume 0 1 := hdh.intervalIntegrable _ _
  calc
    _ ≤ ∫ z in (0:ℝ)..1, 1+dh z := by
      apply intervalIntegral.integral_mono_on (by norm_num)
        (hLeftCont.intervalIntegrable _ _) (hRightCont.intervalIntegrable _ _)
      intro z hz
      exact collar_density _ _ (hw01 z hz).1 (hw01 z hz).2 (hdh0 z hz)
    _ = _ := by
      rw [intervalIntegral.integral_add (intervalIntegrable_const) hDhI,
        intervalIntegral.integral_const,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => hderiv z) hDhI]
      simp
      ring

/-- With fixed positive core area and fixed collar period, the exact upper
bound on the relative competitor area can be made smaller than any target. -/
theorem choose_geometry_scale (area period coreDiameter ratio : ℝ)
    (hratio : 0 < ratio) :
    ∃ σ T : ℝ, 0 < σ ∧ σ < 1 ∧ 1 < T ∧
      σ^2 + period/area*Real.exp (-T)*(coreDiameter+2*(T+2)+3) < ratio := by
  let σ : ℝ := min (1/2) (Real.sqrt (ratio/4))
  have hσ0 : 0 < σ := lt_min (by norm_num) (Real.sqrt_pos.2 (by positivity))
  have hσ1 : σ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hσ2 : σ^2 ≤ ratio/4 := by
    have hs := min_le_right (1/2:ℝ) (Real.sqrt (ratio/4))
    have hs2 := Real.sq_sqrt (show 0 ≤ ratio/4 by positivity)
    nlinarith [mul_nonneg (sub_nonneg.mpr hs)
      (add_nonneg hσ0.le (Real.sqrt_nonneg (ratio/4)))]
  have hlin : Tendsto (fun t : ℝ => t * Real.exp (-t)) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have hexp := Real.tendsto_exp_neg_atTop_nhds_zero
  have ht0 : Tendsto (fun t : ℝ =>
      2*(t*Real.exp (-t)) + (coreDiameter+7)*Real.exp (-t)) atTop (𝓝 0) := by
    simpa using (hlin.const_mul 2).add (hexp.const_mul (coreDiameter+7))
  have ht : Tendsto (fun t : ℝ => period/area*Real.exp (-t)*(coreDiameter+2*(t+2)+3))
      atTop (𝓝 0) := by
    convert ht0.const_mul (period/area) using 1
    · funext t
      ring
    · ring_nf
  have hev := ht.eventually (eventually_lt_nhds (show 0 < ratio/2 by positivity))
  obtain ⟨T, hT, hsmall⟩ := ((eventually_gt_atTop (1:ℝ)).and hev).exists
  exact ⟨σ, T, hσ0, hσ1, hT, by linarith⟩


/-- The smooth cutoff used in the exact cusp modification. -/
def cutoff (T u : ℝ) := 1 - Real.smoothTransition (3*(u-T)-1)

theorem cutoff_smooth (T : ℝ) : ContDiff ℝ ∞ (cutoff T) := by
  unfold cutoff
  exact contDiff_const.sub (Real.smoothTransition.contDiff.comp (by fun_prop))

theorem cutoff_bounds (T u : ℝ) : 0 ≤ cutoff T u ∧ cutoff T u ≤ 1 := by
  unfold cutoff
  constructor <;> linarith [Real.smoothTransition.nonneg (3*(u-T)-1),
    Real.smoothTransition.le_one (3*(u-T)-1)]

theorem cutoff_one (T u : ℝ) (hu : u ≤ T) : cutoff T u = 1 := by
  unfold cutoff
  rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
  norm_num

theorem cutoff_zero (T u : ℝ) (hu : T+1 ≤ u) : cutoff T u = 0 := by
  unfold cutoff
  rw [Real.smoothTransition.one_of_one_le (by linarith)]
  norm_num

theorem cutoff_antitone (T : ℝ) : Antitone (cutoff T) := by
  intro u v huv
  unfold cutoff
  have h : 3*(u-T)-1 ≤ 3*(v-T)-1 := by linarith
  linarith [Real.smoothTransition.monotone h]

def cuspWarp (T u : ℝ) := Real.exp (-T) -
  ∫ s in T..u, Real.exp (-s) * cutoff T s

private theorem exp_cutoff_cont (T : ℝ) :
    Continuous (fun u : ℝ => Real.exp (-u) * cutoff T u) :=
  (Real.continuous_exp.comp continuous_neg).mul (cutoff_smooth T).continuous

theorem cuspWarp_deriv (T u : ℝ) :
    HasDerivAt (cuspWarp T) (-(Real.exp (-u) * cutoff T u)) u := by
  have hcont := exp_cutoff_cont T
  exact (intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable _ _)
    (hcont.stronglyMeasurableAtFilter volume (𝓝 u)) hcont.continuousAt).const_sub _

theorem cuspWarp_tail (T u : ℝ) (hu : T+1 ≤ u) :
    cuspWarp T u = cuspWarp T (T+1) := by
  have hInt a b : IntervalIntegrable (fun s : ℝ => Real.exp (-s) * cutoff T s) volume a b :=
    (exp_cutoff_cont T).intervalIntegrable a b
  have hzero : (∫ s in T+1..u, Real.exp (-s) * cutoff T s) = 0 := by
    rw [intervalIntegral.integral_of_le hu]
    apply setIntegral_eq_zero_of_ae_eq_zero
    apply Filter.Eventually.of_forall
    intro s hs
    rw [cutoff_zero T s hs.1.le, mul_zero]
  unfold cuspWarp
  rw [← intervalIntegral.integral_add_adjacent_intervals (hInt T (T+1)) (hInt (T+1) u), hzero, add_zero]

theorem cuspWarp_classical (T u : ℝ) (hu : u ≤ T) :
    cuspWarp T u = Real.exp (-u) := by
  have hcont := exp_cutoff_cont T
  have hInt : (∫ s in T..u, Real.exp (-s) * cutoff T s) =
      ∫ s in T..u, Real.exp (-s) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_ge hu]
    intro s hs
    change Real.exp (-s) * cutoff T s = Real.exp (-s)
    rw [cutoff_one T s hs.2, mul_one]
  have hDeriv (s : ℝ) : HasDerivAt (fun q : ℝ => -Real.exp (-q)) (Real.exp (-s)) s := by
    convert (((hasDerivAt_id s).neg.exp).neg) using 1 <;> first | rfl | simp
  unfold cuspWarp
  rw [hInt, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hDeriv s)
    ((Real.continuous_exp.comp continuous_neg).intervalIntegrable _ _)]
  ring

theorem cuspWarp_bounds (T u : ℝ) (hu : T ≤ u) :
    Real.exp (-u) ≤ cuspWarp T u ∧ cuspWarp T u ≤ Real.exp (-T) := by
  have hcont := exp_cutoff_cont T
  have hc : Continuous (fun s : ℝ => Real.exp (-s)) := Real.continuous_exp.comp continuous_neg
  have hupper : (∫ s in T..u, Real.exp (-s) * cutoff T s) ≤ ∫ s in T..u, Real.exp (-s) := by
    apply intervalIntegral.integral_mono_on hu (hcont.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)
    intro s _
    exact mul_le_of_le_one_right (Real.exp_pos _).le (cutoff_bounds T s).2
  have hlower := intervalIntegral.integral_nonneg_of_forall (μ := volume) hu
    (fun s => mul_nonneg (Real.exp_pos (-s)).le (cutoff_bounds T s).1)
  have hDeriv (s : ℝ) : HasDerivAt (fun q : ℝ => -Real.exp (-q)) (Real.exp (-s)) s := by
    convert (((hasDerivAt_id s).neg.exp).neg) using 1 <;> first | rfl | simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hDeriv s)
    (hc.intervalIntegrable _ _)] at hupper
  unfold cuspWarp
  constructor <;> linarith

/-- The graph uses this actual height with constant values near both ends. -/
def graphHeight (H w : ℝ) := H * Real.smoothTransition (3*w-1)

/-- The ambient warping factor is one throughout the fixed product region. -/
def ambientWarp (σ D u : ℝ) := 1 - (1-σ)*Real.smoothTransition (u-D)

theorem graphArea_certificate (σ D H : ℝ) (hσ : 0 ≤ σ) (hσ1 : σ ≤ 1) (hH : 0 ≤ H) :
    (∫ z in (0:ℝ)..1, ambientWarp σ D (graphHeight H z) *
      speed (ambientWarp σ D (graphHeight H z)) (deriv (graphHeight H) z)) ≤ 1+H := by
  have hh : ContDiff ℝ ∞ (graphHeight H) := by
    unfold graphHeight
    exact contDiff_const.mul (Real.smoothTransition.contDiff.comp (by fun_prop))
  have hη : Continuous (ambientWarp σ D) := by
    unfold ambientWarp
    exact continuous_const.sub (continuous_const.mul
      (Real.smoothTransition.continuous.comp (by fun_prop)))
  have hm : Monotone (graphHeight H) := by
    intro u v huv
    unfold graphHeight
    have h : 3*u-1 ≤ 3*v-1 := by linarith
    exact mul_le_mul_of_nonneg_left (Real.smoothTransition.monotone h) hH
  have h0 : graphHeight H 0 = 0 := by
    unfold graphHeight
    rw [Real.smoothTransition.zero_of_nonpos (by norm_num)]
    ring
  have h1 : graphHeight H 1 = H := by
    unfold graphHeight
    rw [Real.smoothTransition.one_of_one_le (by norm_num)]
    ring
  have hc (u : ℝ) : 0 ≤ ambientWarp σ D u ∧ ambientWarp σ D u ≤ 1 := by
    unfold ambientWarp
    have h := Real.smoothTransition.nonneg (u-D)
    have he := Real.smoothTransition.le_one (u-D)
    have hs := mul_nonneg (sub_nonneg.mpr hσ1) h
    have ht := mul_le_of_le_one_right (sub_nonneg.mpr hσ1) he
    constructor <;> linarith
  simpa only [h0, h1, sub_zero, Function.comp_apply] using
    integral_collar_bound (ambientWarp σ D ∘ graphHeight H) (graphHeight H) (deriv (graphHeight H))
      (hη.comp hh.continuous) (hh.continuous_deriv (by norm_num))
      (fun z => (hh.differentiable (by norm_num) z).hasDerivAt) (fun z _ => hc _)
      (fun z _ => hm.deriv_nonneg)


/-- This checks the exclusion of endpoint-vanishing normal Jacobi fields from
the intrinsic nonpositive curvature condition, using the exact scalar ODE. -/
theorem jacobi_vanishing (J dJ ddJ K : ℝ → ℝ) (a b : ℝ) (hab : a < b)
    (hJ : ∀ s, HasDerivAt J (dJ s) s) (hdJ : ∀ s, HasDerivAt dJ (ddJ s) s)
    (hddJ : Continuous ddJ)
    (hK : ∀ s ∈ Icc a b, K s ≤ 0)
    (hode : ∀ s ∈ Icc a b, ddJ s + K s * J s = 0)
    (hJa : J a = 0) (hJb : J b = 0) :
    ∀ s ∈ Icc a b, J s = 0 := by
  have hJc : Continuous J := continuous_iff_continuousAt.mpr fun s => (hJ s).continuousAt
  have hdJc : Continuous dJ := continuous_iff_continuousAt.mpr fun s => (hdJ s).continuousAt
  let F : ℝ → ℝ := fun s => dJ s*dJ s+J s*ddJ s
  have hFc : Continuous F := (hdJc.mul hdJc).add (hJc.mul hddJ)
  have hFder (s : ℝ) : HasDerivAt (fun u => J u*dJ u) (F s) s := (hJ s).mul (hdJ s)
  have hFint : (∫ s in a..b, F s) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hFder s)
      (hFc.intervalIntegrable _ _), hJa, hJb]
    ring
  have hFGe (s : ℝ) (hs : s ∈ Icc a b) : dJ s*dJ s ≤ F s := by
    have hj := hode s hs
    have hprod : J s * ddJ s = -(K s)*(J s)^2 := by
      rw [show ddJ s = -(K s*J s) by linarith]
      ring
    unfold F
    rw [hprod]
    nlinarith [mul_nonneg (neg_nonneg.mpr (hK s hs)) (sq_nonneg (J s))]
  have hzero (s : ℝ) (hs : s ∈ Icc a b) : dJ s = 0 := by
    by_contra h
    have hsPos : 0 < F s := lt_of_lt_of_le (mul_self_pos.mpr h) (hFGe s hs)
    have hsum : (∫ _u in a..b, (0:ℝ)) < ∫ u in a..b, F u := by
      exact intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hab
        continuous_const.continuousOn hFc.continuousOn
        (fun u hu => (mul_self_nonneg (dJ u)).trans (hFGe u (Ioc_subset_Icc_self hu)))
        ⟨s, hs, hsPos⟩
    simp [hFint] at hsum
  intro s hs
  have hInt : (∫ u in a..s, dJ u) = 0 := by
    rw [intervalIntegral.integral_of_le hs.1]
    apply setIntegral_eq_zero_of_ae_eq_zero
    exact Filter.Eventually.of_forall fun u hu => hzero u ⟨hu.1.le, hu.2.trans hs.2⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => hJ z) (hdJc.intervalIntegrable _ _),
    hJa, sub_zero] at hInt
  exact hInt


theorem cuspWarp_smooth (T : ℝ) : ContDiff ℝ ∞ (cuspWarp T) := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun u => (cuspWarp_deriv T u).differentiableAt, ?_⟩
  rw [funext fun u => (cuspWarp_deriv T u).deriv]
  exact ((Real.contDiff_exp.comp (by fun_prop)).mul (cutoff_smooth T)).neg

theorem cuspWarp_convex (T u : ℝ) : 0 ≤ deriv (deriv (cuspWarp T)) u := by
  rw [funext fun t => (cuspWarp_deriv T t).deriv]
  have hc := ((cutoff_smooth T).differentiable (by norm_num) u).hasDerivAt
  have he : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-u)) u := by
    convert (hasDerivAt_id u).neg.exp using 1
    · funext x
      rfl
    · change -Real.exp (-u) = Real.exp (-u) * (-1)
      ring
  have hd : HasDerivAt (fun t => -(Real.exp (-t) * cutoff T t))
      (-((-Real.exp (-u))*cutoff T u + Real.exp (-u)*deriv (cutoff T) u)) u :=
    (he.mul hc).neg
  rw [hd.deriv]
  have hm : deriv (cutoff T) u ≤ 0 := (cutoff_antitone T).deriv_nonpos
  have h1 : 0 ≤ cutoff T u := (cutoff_bounds T u).1
  have h2 : 0 ≤ Real.exp (-u) := (Real.exp_pos _).le
  nlinarith [mul_nonneg h2 h1, mul_nonpos_of_nonneg_of_nonpos h2 hm]

/-- The return to the initial height doubles the normal travel budget. -/
theorem slab_exit_length (τ v h : ℝ → ℝ) (a c b D : ℝ)
    (hac : a ≤ c) (hcb : c ≤ b) (hv : Continuous v) (hh : Continuous h)
    (hderiv : ∀ s, HasDerivAt τ (v s) s) (ha : τ a = 0) (hb : τ b = 0)
    (hc : D ≤ |τ c|) :
    2*D ≤ ∫ s in a..b, speed (v s) (h s) := by
  have hspeed : Continuous (fun s => speed (v s) (h s)) := by
    unfold speed
    exact Real.continuous_sqrt.comp ((hv.pow 2).add (hh.pow 2))
  have h1 := vertical_length τ v h a c hac hv hh hderiv
  have h2 := vertical_length τ v h c b hcb hv hh hderiv
  rw [ha, sub_zero] at h1
  rw [hb, zero_sub, abs_neg] at h2
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hspeed.intervalIntegrable _ _) (hspeed.intervalIntegrable _ _)]
  linarith

/-- Exact geometric chart area, including the cut-off cusp radius and a
prescribed fixed amount of extra normal product width. -/
theorem explicit_competitor_area (area period coreDiameter extra ratio : ℝ)
    (harea : 0 < area) (hperiod : 0 < period) (hd : 0 ≤ coreDiameter) (he : 0 ≤ extra)
    (hratio : 0 < ratio) :
    ∃ σ T : ℝ, 0 < σ ∧ σ < 1 ∧ 1 < T ∧
      ∀ original ≥ area,
        let D := coreDiameter+extra+2*(T+2)+1
        let H := D+1
        let ε := cuspWarp T (T+2)
        let collar := ∫ w in (0:ℝ)..1, ambientWarp σ D (graphHeight H w) *
          speed (ambientWarp σ D (graphHeight H w)) (deriv (graphHeight H) w)
        σ^2*original + period*ε*collar < ratio*original := by
  obtain ⟨σ, T, hs0, hs1, hT, hb⟩ :=
    choose_geometry_scale area period (coreDiameter+extra) ratio hratio
  refine ⟨σ, T, hs0, hs1, hT, fun original hOrig => ?_⟩
  dsimp only
  set D := coreDiameter+extra+2*(T+2)+1
  set H := D+1
  set ε := cuspWarp T (T+2)
  have hH : 0 ≤ H := by dsimp [H, D]; linarith
  have hε : Real.exp (-(T+2)) ≤ ε ∧ ε ≤ Real.exp (-T) :=
    cuspWarp_bounds T (T+2) (by linarith)
  have hε0 : 0 ≤ ε := (Real.exp_pos _).le.trans hε.1
  have hbound := graphArea_certificate σ D H hs0.le hs1.le hH
  have hcol := mul_le_mul_of_nonneg_left hbound (mul_nonneg hperiod.le hε0)
  have hε' := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hε.2 hperiod.le) (show 0 ≤ 1+H by linarith)
  have hform : coreDiameter+extra+2*(T+2)+3 = 1+H := by dsimp [H, D]; ring
  rw [hform] at hb
  have hb' : σ^2*area + period*Real.exp (-T)*(1+H) < ratio*area := by
    have hp := mul_lt_mul_of_pos_right hb harea
    field_simp at hp
    rwa [add_comm, mul_comm area, add_comm] at hp
  have hp : 0 < ratio-σ^2 := by
    have ht : 0 ≤ period*Real.exp (-T)*(1+H) := by positivity
    by_contra! hbad
    have hm := mul_nonneg (sub_nonneg.mpr (show ratio ≤ σ^2 by linarith)) harea.le
    nlinarith
  have hext := mul_nonneg hp.le (sub_nonneg.mpr hOrig)
  linarith

end
end CollarArea

#print axioms CollarArea.product_path_shortening
#print axioms CollarArea.cuspWarp_convex
#print axioms CollarArea.slab_exit_length
#print axioms CollarArea.jacobi_vanishing
#print axioms CollarArea.explicit_competitor_area
