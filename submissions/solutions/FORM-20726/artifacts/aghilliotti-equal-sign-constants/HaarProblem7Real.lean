import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.Convex.Jensen
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Normed.Module.Bases
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Order.Filter.AtTopBot.Finset
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

section EqualSigns

open Set Filter MeasureTheory
open scoped Topology Interval

namespace PopovIntegratedGap

private theorem signed_power_derivative {q : ℝ} (hq : 0 < q) (x : ℝ) :
    HasDerivAt (fun y : ℝ => |y| ^ q * y) ((q + 1) * |x| ^ q) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hd := ((Real.hasDerivAt_rpow_const (x := -x) (p := q + 1)
      (Or.inl (neg_ne_zero.mpr hx.ne))).comp x (hasDerivAt_id x).neg).neg
    have heq : (fun y : ℝ => -((-y) ^ (q + 1))) =ᶠ[𝓝 x] (fun y => |y| ^ q * y) := by
      filter_upwards [Iio_mem_nhds hx] with y hy
      have hy' : y < 0 := hy
      rw [abs_of_neg hy', Real.rpow_add (by linarith : 0 < -y), Real.rpow_one]
      ring
    have he := hd.congr_of_eventuallyEq heq.symm
    convert he using 1
    simp [abs_of_neg hx]
  · rw [abs_zero, Real.zero_rpow hq.ne', mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have hc : Continuous (fun y : ℝ => |y| ^ q) :=
      continuous_abs.rpow_const fun _ => Or.inr hq.le
    have ht : Tendsto (fun y : ℝ => |y| ^ q) (𝓝[≠] 0) (𝓝 0) := by
      have h := (hc.continuousAt (x := 0)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
      simpa only [abs_zero, Real.zero_rpow hq.ne'] using h
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hne : t ≠ 0 := ht
    simp only [zero_add, abs_zero, Real.zero_rpow hq.ne', zero_mul, sub_zero, smul_eq_mul]
    field_simp
  · have hd := Real.hasDerivAt_rpow_const (x := x) (p := q + 1) (Or.inl hx.ne')
    have heq : (fun y : ℝ => y ^ (q + 1)) =ᶠ[𝓝 x] (fun y => |y| ^ q * y) := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      have hy' : 0 < y := hy
      rw [abs_of_pos hy', Real.rpow_add hy', Real.rpow_one]
    have he := hd.congr_of_eventuallyEq heq.symm
    convert he using 1
    simp [abs_of_pos hx]

private theorem taylor_identity {p : ℝ} (hp : 2 < p) (a u : ℝ) :
    |a + u| ^ p - |a| ^ p - (p * |a| ^ (p - 2) * a) * u =
      (p * (p - 1) * u ^ 2) * (∫ t in (0 : ℝ)..1, (1 - t) * |a + t * u| ^ (p - 2)) := by
  let G (t : ℝ) := (p * |a + t * u| ^ (p - 2) * (a + t * u)) * u
  let H (t : ℝ) := (p * (p - 1) * u ^ 2) * |a + t * u| ^ (p - 2)
  have hq : 0 < p - 2 := by linarith
  have hd (t : ℝ) : HasDerivAt (fun t : ℝ => a + t * u) u t := by
    simpa using ((hasDerivAt_id t).mul_const u).const_add a
  have hF (t : ℝ) : HasDerivAt (fun t : ℝ => |a + t * u| ^ p) (G t) t := by
    exact (hasDerivAt_abs_rpow (a + t * u) (by linarith)).comp t (hd t)
  have hG (t : ℝ) : HasDerivAt G (H t) t := by
    have h := (((signed_power_derivative hq (a + t * u)).comp t (hd t)).const_mul p).mul_const u
    have h' : HasDerivAt G (p * ((p - 2 + 1) * |a + t * u| ^ (p - 2) * u) * u) t := by
      simpa only [G, Function.comp_apply, mul_assoc] using h
    convert h' using 1
    dsimp [H]
    ring
  have hGcont : Continuous G := continuous_iff_continuousAt.mpr fun t => (hG t).continuousAt
  have hHcont : Continuous H := continuous_const.mul
    ((continuous_const.add (continuous_id.mul continuous_const)).abs.rpow_const fun _ => Or.inr hq.le)
  have hWcont : Continuous (fun t : ℝ => 1 - t) := continuous_const.sub continuous_id
  have hW (t : ℝ) : HasDerivAt (fun t : ℝ => 1 - t) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub 1
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := 1) (fun t _ => hF t) (hGcont.intervalIntegrable 0 1)
  have hParts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := 0) (b := 1) hWcont.continuousOn hGcont.continuousOn
    (fun t _ => hW t) (fun t _ => hG t) (continuous_const.intervalIntegrable 0 1) (hHcont.intervalIntegrable 0 1)
  simp only [sub_self, zero_mul, sub_zero, neg_mul, one_mul,
    intervalIntegral.integral_neg] at hParts
  have hpull : (∫ t in (0 : ℝ)..1, (1 - t) * H t) =
      (p * (p - 1) * u ^ 2) * (∫ t in (0 : ℝ)..1, (1 - t) * |a + t * u| ^ (p - 2)) := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext t
    unfold H
    ring
  rw [← hpull, hParts, hFTC]
  simp [G]
  ring


private theorem abs_add_scaled_lower (a u t : ℝ) (ht : 0 ≤ t) :
    |a| - t * |u| ≤ |a + t * u| ∧ t * |u| - |a| ≤ |a + t * u| := by
  have h₁ := abs_sub (a + t * u) (t * u)
  have h₂ := abs_sub (a + t * u) a
  rw [add_sub_cancel_right, abs_mul, abs_of_nonneg ht] at h₁
  rw [add_sub_cancel_left, abs_mul, abs_of_nonneg ht] at h₂
  constructor <;> linarith

private theorem integral_bounds {q : ℝ} (hq : 0 < q) (a u : ℝ) :
    ((|a| + |u|) / 16) ^ q / 64 ≤
      (∫ t in (0 : ℝ)..1, (1 - t) * |a + t * u| ^ q) ∧
    (∫ t in (0 : ℝ)..1, (1 - t) * |a + t * u| ^ q) ≤ (|a| + |u|) ^ q := by
  let S := |a| + |u|
  let f (t : ℝ) := (1 - t) * |a + t * u| ^ q
  let m := (S / 16) ^ q / 4
  have hS : 0 ≤ S := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hm : 0 ≤ m := by dsimp [m]; positivity
  have hf : Continuous f := (continuous_const.sub continuous_id).mul
    ((continuous_const.add (continuous_id.mul continuous_const)).abs.rpow_const fun _ => Or.inr hq.le)
  have hNonneg : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact mul_nonneg (sub_nonneg.mpr ht.2) (Real.rpow_nonneg (abs_nonneg _) _)
  constructor
  · have hin (l r : ℝ) (hl : 0 ≤ l) (hr : r ≤ 1) (hlen : 1 / 16 ≤ r - l)
        (hpoint : ∀ t ∈ Icc l r, 1 / 4 ≤ 1 - t ∧ S / 16 ≤ |a + t * u|) :
        m / 16 ≤ ∫ t in (0 : ℝ)..1, f t := by
      have hle : l ≤ r := by linarith
      have hsub := intervalIntegral.integral_mono_interval hl hle hr hNonneg (hf.intervalIntegrable 0 1)
      refine (?_ : m / 16 ≤ ∫ t in l..r, f t).trans hsub
      have hb := intervalIntegral.integral_mono_on (μ := volume) hle
        ((continuous_const (y := m)).intervalIntegrable l r) (hf.intervalIntegrable l r)
        (fun t ht => ?_)
      · rw [intervalIntegral.integral_const, smul_eq_mul] at hb
        exact (by nlinarith : m / 16 ≤ (r-l) * m).trans hb
      · rcases hpoint t ht with ⟨hw, ha⟩
        have hp := Real.rpow_le_rpow (by positivity : 0 ≤ S / 16) ha hq.le
        have he := mul_le_mul hw hp (Real.rpow_nonneg (by positivity) q)
          (by linarith : 0 ≤ 1 - t)
        simpa [f, m, div_eq_inv_mul] using he
    by_cases ha : S / 8 ≤ |a|
    · convert hin 0 (1 / 16) (by norm_num) (by norm_num) (by norm_num) ?_ using 1 <;> try (dsimp [m]; ring)
      intro t ht
      have ht0 := ht.1
      have ht1 := ht.2
      have he := (abs_add_scaled_lower a u t ht0).1
      have hu : |u| ≤ S := by dsimp [S]; linarith [abs_nonneg a]
      constructor
      · linarith
      · nlinarith only [he, ha, mul_le_mul_of_nonneg_right ht1 (abs_nonneg u), hu]
    · convert hin (1 / 2) (3 / 4) (by norm_num) (by norm_num) (by norm_num) ?_ using 1 <;> try (dsimp [m]; ring)
      intro t ht
      have ht0 : 0 ≤ t := by linarith [ht.1]
      have he := (abs_add_scaled_lower a u t ht0).2
      have hu : 7 * S / 8 ≤ |u| := by dsimp [S] at *; linarith
      constructor
      · linarith [ht.2]
      · nlinarith only [he, le_of_not_ge ha, hu, hS,
          mul_le_mul_of_nonneg_right ht.1 (abs_nonneg u)]
  · have hi := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (0 : ℝ) ≤ 1)
      (hf.intervalIntegrable 0 1) ((continuous_const (y := S ^ q)).intervalIntegrable 0 1)
      (fun t ht => ?_)
    · simpa [f, S, intervalIntegral.integral_const] using hi
    · have ht0 := ht.1
      have ht1 := ht.2
      have hBound : |a + t * u| ≤ S := calc
        _ ≤ |a| + |t * u| := abs_add_le _ _
        _ ≤ S := by
          rw [abs_mul, abs_of_nonneg ht0]
          dsimp [S]
          nlinarith only [mul_le_mul_of_nonneg_right ht1 (abs_nonneg u)]
      have hr := Real.rpow_le_rpow (abs_nonneg _) hBound hq.le
      have he := mul_le_mul (by linarith : 1 - t ≤ 1) hr
        (Real.rpow_nonneg (abs_nonneg _) q) zero_le_one
      simpa [f] using he


noncomputable def lowerConstant (p : ℝ) :=
  p * (p - 1) / (128 * (16 : ℝ) ^ (p - 2))

noncomputable def upperConstant (p : ℝ) :=
  p * (p - 1) * (2 : ℝ) ^ (p - 2)

private theorem taylor_bounds {p : ℝ} (hp : 2 < p) (a u : ℝ) :
    lowerConstant p * (|a| ^ (p - 2) * u ^ 2 + |u| ^ p) ≤
      |a + u| ^ p - |a| ^ p - (p * |a| ^ (p - 2) * a) * u ∧
    |a + u| ^ p - |a| ^ p - (p * |a| ^ (p - 2) * a) * u ≤
      upperConstant p * (|a| ^ (p - 2) * u ^ 2 + |u| ^ p) := by
  let q := p - 2
  have hq : 0 < q := by dsimp [q]; linarith
  have h₁ := Real.rpow_le_rpow (abs_nonneg a) (le_add_of_nonneg_right (abs_nonneg u)) hq.le
  have h₂ := Real.rpow_le_rpow (abs_nonneg u) (le_add_of_nonneg_left (abs_nonneg a)) hq.le
  have hLower : (|a| ^ q + |u| ^ q) / 2 ≤ (|a| + |u|) ^ q := by linarith
  have hUpper : (|a| + |u|) ^ q ≤ (2 : ℝ) ^ q * (|a| ^ q + |u| ^ q) := by
    rcases le_total |a| |u| with h | h
    · have hp := Real.rpow_le_rpow (add_nonneg (abs_nonneg _) (abs_nonneg _))
        (show |a| + |u| ≤ 2 * |u| by linarith) hq.le
      rw [Real.mul_rpow (by norm_num : 0 ≤ (2 : ℝ)) (abs_nonneg _)] at hp
      exact hp.trans (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left (Real.rpow_nonneg (abs_nonneg _) q)) (Real.rpow_nonneg (by norm_num) q))
    · have hp := Real.rpow_le_rpow (add_nonneg (abs_nonneg _) (abs_nonneg _))
        (show |a| + |u| ≤ 2 * |a| by linarith) hq.le
      rw [Real.mul_rpow (by norm_num : 0 ≤ (2 : ℝ)) (abs_nonneg _)] at hp
      exact hp.trans (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) q)) (Real.rpow_nonneg (by norm_num) q))
  have h16 : 0 < (16 : ℝ) ^ q := Real.rpow_pos_of_pos (by norm_num) _
  have hsq : |u| ^ p = |u| ^ q * u ^ 2 := by
    by_cases h : u = 0
    · subst u
      simp [Real.zero_rpow (by linarith : p ≠ 0)]
    · have hu : 0 < |u| := abs_pos.mpr h
      rw [show p = q + 2 by dsimp [q]; ring, Real.rpow_add hu, Real.rpow_two, sq_abs]
  have hpp : 0 ≤ p * (p - 1) := mul_nonneg (by linarith) (by linarith)
  have hmul : 0 ≤ p * (p - 1) * u ^ 2 := mul_nonneg hpp (sq_nonneg _)
  rcases integral_bounds hq a u with ⟨hl, hh⟩
  rw [Real.div_rpow (by positivity : 0 ≤ |a| + |u|) (by norm_num : 0 ≤ (16 : ℝ))] at hl
  rw [taylor_identity hp, hsq]
  constructor
  · have hscaled := div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hLower h16.le)
      (by norm_num : 0 ≤ (64 : ℝ))
    refine (calc
      _ = (p * (p - 1) * u ^ 2) * (((|a| ^ q + |u| ^ q) / 2) / (16 : ℝ) ^ q / 64) := by
        unfold lowerConstant
        change p * (p - 1) / (128 * (16 : ℝ) ^ q) * _ = _
        field_simp
        ring
      _ ≤ (p * (p - 1) * u ^ 2) * _ := mul_le_mul_of_nonneg_left (hscaled.trans hl) hmul)
  · refine (mul_le_mul_of_nonneg_left (hh.trans hUpper) hmul).trans_eq ?_
    unfold upperConstant
    change _ = p * (p - 1) * (2 : ℝ) ^ q * _
    ring


private theorem integrable_abs_rpow_of_bounded {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {u : Ω → ℝ} (hu : Measurable u) {p : ℝ} (hp : 0 ≤ p)
    {M : ℝ} (hb : ∀ x, |u x| ≤ M) :
    Integrable (fun x => |u x| ^ p) μ := by
  have hcont : Continuous (fun y : ℝ => |y| ^ p) :=
    continuous_abs.rpow_const fun _ => Or.inr hp
  have hm := hcont.measurable.comp hu
  refine Integrable.of_bound hm.aestronglyMeasurable (M ^ p) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  exact Real.rpow_le_rpow (abs_nonneg _) (hb x) hp

/-- Integrating the quantitative Taylor estimate for bounded mean-zero functions. -/
theorem mean_zero_bounds {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {p : ℝ} (hp : 2 < p)
    (a : ℝ) (u : Ω → ℝ) (hu : Measurable u)
    (hb : ∃ M : ℝ, ∀ x, |u x| ≤ M) (hzero : ∫ x, u x ∂μ = 0) :
    |a| ^ p + lowerConstant p * (|a| ^ (p - 2) * (∫ x, (u x) ^ 2 ∂μ) + ∫ x, |u x| ^ p ∂μ) ≤
      (∫ x, |a + u x| ^ p ∂μ) ∧
    (∫ x, |a + u x| ^ p ∂μ) ≤
      |a| ^ p + upperConstant p * (|a| ^ (p - 2) * (∫ x, (u x) ^ 2 ∂μ) + ∫ x, |u x| ^ p ∂μ) := by
  obtain ⟨M, hM⟩ := hb
  have hU : Integrable u μ := Integrable.of_bound hu.aestronglyMeasurable M
    (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hM x)
  have hF : Integrable (fun x => |a + u x| ^ p) μ :=
    integrable_abs_rpow_of_bounded (measurable_const.add hu) (by linarith : 0 ≤ p)
      (fun x => (abs_add_le _ _).trans (add_le_add_right (hM x) _))
  have hP : Integrable (fun x => |u x| ^ p) μ :=
    integrable_abs_rpow_of_bounded hu (by linarith) hM
  have h2 : Integrable (fun x => (u x) ^ 2) μ := by
    have h := integrable_abs_rpow_of_bounded (μ := μ) hu (p := 2) (by norm_num) hM
    simpa only [Real.rpow_two, sq_abs] using h
  let ℓ := p * |a| ^ (p - 2) * a
  let K (x : Ω) := |a| ^ (p - 2) * (u x) ^ 2 + |u x| ^ p
  have hK : Integrable K μ := (h2.const_mul _).add hP
  have hV : Integrable (fun x => |a + u x| ^ p - |a| ^ p - ℓ * u x) μ :=
    (hF.sub (integrable_const _)).sub (hU.const_mul _)
  have hKI : (∫ x, K x ∂μ) = |a| ^ (p - 2) * (∫ x, (u x) ^ 2 ∂μ) + ∫ x, |u x| ^ p ∂μ := by
    unfold K
    rw [integral_add (h2.const_mul _) hP, integral_const_mul]
  have hVI : (∫ x, (|a + u x| ^ p - |a| ^ p - ℓ * u x) ∂μ) =
      (∫ x, |a + u x| ^ p ∂μ) - |a| ^ p := by
    rw [integral_sub
      (show Integrable (fun x => |a + u x| ^ p - |a| ^ p) μ from hF.sub (integrable_const (|a| ^ p)))
      (hU.const_mul ℓ), integral_sub hF (integrable_const (|a| ^ p)), integral_const_mul, hzero]
    simp
  have h₁ := integral_mono (hK.const_mul (lowerConstant p)) hV
    (show (fun x => lowerConstant p * K x) ≤ (fun x => |a + u x| ^ p - |a| ^ p - ℓ * u x)
      from fun x => (taylor_bounds hp a (u x)).1)
  have h₂ := integral_mono hV (hK.const_mul (upperConstant p))
    (show (fun x => |a + u x| ^ p - |a| ^ p - ℓ * u x) ≤ (fun x => upperConstant p * K x)
      from fun x => (taylor_bounds hp a (u x)).2)
  rw [integral_const_mul, hVI, hKI] at h₁
  rw [integral_const_mul, hVI, hKI] at h₂
  constructor <;> linarith only [h₁, h₂]

end PopovIntegratedGap

namespace EqualSigns

private noncomputable def twoMeans (stretch : ℝ) (a : ℝ × ℝ) : ℝ × ℝ :=
  let sum := stretch * (a.1 - a.2)
  let difference := stretch⁻¹ * (a.1 + a.2)
  ((sum + difference) / 2, (sum - difference) / 2)

/-- The sign change on the plane of means is an involution. -/
theorem two_means_involution {stretch : ℝ} (hstretch : stretch ≠ 0) (a : ℝ × ℝ) :
    twoMeans stretch (twoMeans stretch a) = a := by
  rcases a with ⟨a, b⟩
  apply Prod.ext <;> dsimp [twoMeans] <;> field_simp <;> ring

private theorem weighted_abs_power {p a b : ℝ} (hp : 1 ≤ p)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (x y : ℝ) :
    |a * x + b * y| ^ p ≤ a * |x| ^ p + b * |y| ^ p := by
  have htri : |a * x + b * y| ≤ a * |x| + b * |y| := by
    simpa only [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using
      (abs_add_le (a * x) (b * y))
  have hconv := (convexOn_rpow hp).2
    (Set.mem_Ici.mpr (abs_nonneg x)) (Set.mem_Ici.mpr (abs_nonneg y)) ha hb hab
  exact (Real.rpow_le_rpow (abs_nonneg _) htri (by linarith)).trans hconv

/-- The stretched involution's normalized mean-power norm is at most one.
Equality at zero sum makes the bound sharp. -/
theorem normalized_mean_power {p t : ℝ} (hp : 1 ≤ p)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (u v : ℝ) :
    |v + t * u| ^ p + |v - t * u| ^ p ≤ |u + v| ^ p + |u - v| ^ p := by
  let a := (1 + t) / 2
  let b := (1 - t) / 2
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have hb : 0 ≤ b := by dsimp [b]; linarith
  have hab : a + b = 1 := by dsimp [a, b]; ring
  have he₁ : a * (v + u) + b * (v - u) = v + t * u := by dsimp [a, b]; ring
  have he₂ : b * (v + u) + a * (v - u) = v - t * u := by dsimp [a, b]; ring
  have h₁ := weighted_abs_power hp ha hb hab (v + u) (v - u)
  have h₂ := weighted_abs_power hp hb ha (by rw [add_comm]; exact hab) (v + u) (v - u)
  rw [he₁] at h₁
  rw [he₂] at h₂
  have hcalc :
      (a * |v + u| ^ p + b * |v - u| ^ p) +
      (b * |v + u| ^ p + a * |v - u| ^ p) = |u + v| ^ p + |u - v| ^ p := by
    rw [add_comm u v, abs_sub_comm u v]
    calc
      _ = (a + b) * (|v + u| ^ p + |v - u| ^ p) := by ring
      _ = _ := by rw [hab, one_mul]
  exact (add_le_add h₁ h₂).trans hcalc.le

theorem normalized_mean_power_attains (p t v : ℝ) :
    |v + t * (0 : ℝ)| ^ p + |v - t * (0 : ℝ)| ^ p =
      |(0 : ℝ) + v| ^ p + |(0 : ℝ) - v| ^ p := by simp

/-- The rank-one limiting mean map is strictly contractive unless the
absolute values of the two input means agree. -/
theorem rank_one_strict_unbalanced {p x y : ℝ} (hp : 1 < p)
    (hxy : |x| ≠ |y|) : 2 * |(x - y) / 2| ^ p < |x| ^ p + |y| ^ p := by
  have hbound : |(x - y) / 2| ≤ (|x| + |y|) / 2 := by
    rw [abs_div, abs_of_pos (by norm_num : 0 < (2 : ℝ))]
    exact div_le_div_of_nonneg_right (abs_sub _ _) (by norm_num)
  have hpow := Real.rpow_le_rpow (abs_nonneg _) hbound (by linarith : 0 ≤ p)
  have hstrict := (strictConvexOn_rpow hp).2
    (Set.mem_Ici.mpr (abs_nonneg x)) (Set.mem_Ici.mpr (abs_nonneg y))
    hxy (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 : ℝ) / 2 + 1 / 2 = 1)
  simp only [smul_eq_mul] at hstrict
  have havg : (1 : ℝ) / 2 * |x| + 1 / 2 * |y| = (|x| + |y|) / 2 := by ring
  rw [havg] at hstrict
  linarith only [hpow, hstrict]

private noncomputable def powerSum (p : ℝ) (a : ℝ × ℝ) :=
  |a.1| ^ p + |a.2| ^ p

private noncomputable def limitingPower (p : ℝ) (a : ℝ × ℝ) :=
  2 * |(a.1 - a.2) / 2| ^ p

/-- Uniform limiting norm gap on the prescribed part of the unit sphere. -/
theorem uniform_limiting_gap {p δ : ℝ} (hp : 1 < p) (hδ : 0 ≤ δ)
    (hδp : δ ^ p < 1 / 2) :
    ∃ η > 0, ∀ a : ℝ × ℝ, powerSum p a = 1 →
      (|a.1| ≤ δ ∨ |a.2| ≤ δ) → limitingPower p a ≤ 1 - η := by
  let spherePiece : Set (ℝ × ℝ) :=
    {a | powerSum p a = 1 ∧ (|a.1| ≤ δ ∨ |a.2| ≤ δ)}
  have hpp : 0 < p := by linarith
  have hp0 : 0 ≤ p := hpp.le
  have habs₁ : Continuous fun a : ℝ × ℝ => |a.1| := continuous_fst.abs
  have habs₂ : Continuous fun a : ℝ × ℝ => |a.2| := continuous_snd.abs
  have hpow₁ := habs₁.rpow_const (p := p) fun _ => Or.inr hp0
  have hpow₂ := habs₂.rpow_const (p := p) fun _ => Or.inr hp0
  have hpow : Continuous (powerSum p) := hpow₁.add hpow₂
  have hclosed : IsClosed spherePiece :=
    (isClosed_eq hpow continuous_const).inter
      ((isClosed_le habs₁ continuous_const).union (isClosed_le habs₂ continuous_const))
  have hsubset : spherePiece ⊆
      (Set.Icc (-1 : ℝ) 1) ×ˢ (Set.Icc (-1 : ℝ) 1) := by
    intro a ha
    have heq : |a.1| ^ p + |a.2| ^ p = 1 := ha.1
    have h₁ : |a.1| ^ p ≤ 1 := by linarith [Real.rpow_nonneg (abs_nonneg a.2) p]
    have h₂ : |a.2| ^ p ≤ 1 := by linarith [Real.rpow_nonneg (abs_nonneg a.1) p]
    have habs₁' : |a.1| ≤ 1 :=
      (Real.rpow_le_rpow_iff (abs_nonneg _) zero_le_one hpp).mp
        (by simpa only [Real.one_rpow] using h₁)
    have habs₂' : |a.2| ≤ 1 :=
      (Real.rpow_le_rpow_iff (abs_nonneg _) zero_le_one hpp).mp
        (by simpa only [Real.one_rpow] using h₂)
    exact ⟨abs_le.mp habs₁', abs_le.mp habs₂'⟩
  have hcompact : IsCompact spherePiece :=
    (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hclosed hsubset
  have hne : spherePiece.Nonempty := by
    use (0, 1)
    exact ⟨by simp [powerSum, Real.zero_rpow (by linarith : p ≠ 0)],
      Or.inl (by simpa using hδ)⟩
  have hg : Continuous (limitingPower p) := by
    have hlinear : Continuous fun a : ℝ × ℝ => (a.1 - a.2) / 2 :=
      (continuous_fst.sub continuous_snd).div_const 2
    exact continuous_const.mul (hlinear.abs.rpow_const fun _ => Or.inr hp0)
  obtain ⟨a, ha, hmax⟩ := hcompact.exists_isMaxOn hne hg.continuousOn
  have hneq : |a.1| ≠ |a.2| := by
    intro he
    have hsmall : |a.1| ≤ δ := ha.2.elim id fun h => he.symm ▸ h
    have hle := Real.rpow_le_rpow (abs_nonneg a.1) hsmall hp0
    have hsum : |a.1| ^ p + |a.2| ^ p = 1 := ha.1
    rw [← he] at hsum
    linarith only [hle, hδp, hsum]
  have hstrict : limitingPower p a < 1 := by
    have ha₁ : powerSum p a = 1 := ha.1
    have hrank := rank_one_strict_unbalanced hp hneq
    change limitingPower p a < powerSum p a at hrank
    simpa only [ha₁] using hrank
  refine ⟨1 - limitingPower p a, sub_pos.mpr hstrict, ?_⟩
  intro z hz hzs
  rw [sub_sub_cancel]
  exact hmax (show z ∈ spherePiece from ⟨hz, hzs⟩)

theorem nonnegative_sq_le_one_add_rpow {p t : ℝ} (hp : 2 ≤ p) (ht : 0 ≤ t) :
    t ^ (2 : ℕ) ≤ 1 + t ^ p := by
  by_cases h : t ≤ 1
  · have hsq : t ^ (2 : ℕ) ≤ 1 := by nlinarith [mul_nonneg ht (sub_nonneg.mpr h)]
    exact hsq.trans (le_add_of_nonneg_right (Real.rpow_nonneg ht _))
  · have hpow := Real.rpow_le_rpow_of_exponent_le (le_of_not_ge h) hp
    have htwo : t ^ (2 : ℝ) = t ^ (2 : ℕ) := by
      exact Real.rpow_natCast t 2
    rw [htwo] at hpow
    linarith

/-- The two-cell comparison from Popov Problem 7. The two scalar inputs
are powers of the input norm and the normalized output norm, respectively.
Their bounding estimates come from integrating the real power Taylor gaps. -/
theorem popov_two_cell_norm_comparison
    {p δ η c d e : ℝ} (hp : 2 < p) (hδ : 0 ≤ δ)
    (hc : 0 ≤ c) (hd : 0 ≤ d)
    (a b v t : Fin 2 → ℝ) (input output : ℝ)
    (hv : ∀ i, 0 ≤ v i) (ht : ∀ i, 0 ≤ t i)
    (hvt : ∀ i, v i ≤ (t i) ^ (2 : ℕ))
    (hmean : ∑ i, |b i| ^ p ≤ 1)
    (hgap : (∀ i, δ ≤ |a i|) ∨ (∑ i, |b i| ^ p) ≤ 1 - η)
    (hhigh : d ≤ c * δ ^ (p - 2)) (hhighPower : e ≤ c)
    (hlow : 2 * d ≤ η) (hlowPower : d + e ≤ c)
    (hin : 1 + c * ((∑ i, |a i| ^ (p - 2) * v i) + ∑ i, (t i) ^ p) ≤ input)
    (hout : output ≤ (∑ i, |b i| ^ p) + d * (∑ i, |b i| ^ (p - 2) * v i)
      + e * (∑ i, (t i) ^ p)) :
    output ≤ input := by
  have hp0 : 0 < p := by linarith
  have hp2 : 0 ≤ p - 2 := by linarith
  let variances := ∑ i, v i
  let powers := ∑ i, (t i) ^ p
  have hpower : 0 ≤ powers := Finset.sum_nonneg fun i _ => Real.rpow_nonneg (ht i) _
  have hb (i : Fin 2) : |b i| ≤ 1 := by
    have hterm : |b i| ^ p ≤ ∑ j, |b j| ^ p :=
      Finset.single_le_sum (fun j _ => Real.rpow_nonneg (abs_nonneg (b j)) p)
        (Finset.mem_univ i)
    apply (Real.rpow_le_rpow_iff (abs_nonneg _) zero_le_one hp0).mp
    simpa only [Real.one_rpow] using hterm.trans hmean
  have hbvar : (∑ i, |b i| ^ (p - 2) * v i) ≤ variances := by
    apply Finset.sum_le_sum
    intro i _
    have hbase : |b i| ^ (p - 2) ≤ 1 := by
      simpa only [Real.one_rpow] using Real.rpow_le_rpow (abs_nonneg _) (hb i) hp2
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hbase (hv i)
  have havar : 0 ≤ ∑ i, |a i| ^ (p - 2) * v i :=
    Finset.sum_nonneg fun i _ => mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (hv i)
  have hout' : output ≤ (∑ i, |b i| ^ p) + d * variances + e * powers := by
    exact hout.trans (by gcongr)
  rcases hgap with hlarge | hsmall
  · have hdom : d * variances ≤ c * (∑ i, |a i| ^ (p - 2) * v i) := by
      unfold variances
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      have heach := Real.rpow_le_rpow hδ (hlarge i) hp2
      have hfactor := hhigh.trans (mul_le_mul_of_nonneg_left heach hc)
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hfactor (hv i)
    have htail := mul_le_mul_of_nonneg_right hhighPower hpower
    change e * (∑ i, (t i) ^ p) ≤ c * (∑ i, (t i) ^ p) at htail
    change output ≤ (∑ i, |b i| ^ p) + d * variances + e * (∑ i, (t i) ^ p) at hout'
    nlinarith only [hout', hin, hmean, hdom, htail]
  · have hvariance : variances ≤ 2 + powers := by
      dsimp [variances, powers]
      rw [Fin.sum_univ_two, Fin.sum_univ_two]
      have h0 := (hvt 0).trans (nonnegative_sq_le_one_add_rpow hp.le (ht 0))
      have h1 := (hvt 1).trans (nonnegative_sq_le_one_add_rpow hp.le (ht 1))
      linarith only [h0, h1]
    have hmid := mul_le_mul_of_nonneg_left hvariance hd
    have hsum := mul_le_mul_of_nonneg_right hlowPower hpower
    have hnonneg := mul_nonneg hc havar
    change 1 + c * ((∑ i, |a i| ^ (p - 2) * v i) + powers) ≤ input at hin
    nlinarith only [hout', hin, hsmall, hlow, hmid, hsum, hnonneg]

/-- The two-cell comparison from Popov Problem 7. The two scalar inputs
are powers of the input norm and the normalized output norm, respectively.
Their bounding estimates come from integrating the real power Taylor gaps. -/
private theorem moment_comparison
    {p δ η c d e : ℝ} (hp : 2 < p) (hδ : 0 ≤ δ)
    (hc : 0 ≤ c) (hd : 0 ≤ d)
    (a b v t : Fin 2 → ℝ) (input output : ℝ)
    (hv : ∀ i, 0 ≤ v i) (ht : ∀ i, 0 ≤ t i)
    (hvt : ∀ i, v i ≤ 1 + t i)
    (hmean : ∑ i, |b i| ^ p ≤ 1)
    (hgap : (∀ i, δ ≤ |a i|) ∨ (∑ i, |b i| ^ p) ≤ 1 - η)
    (hhigh : d ≤ c * δ ^ (p - 2)) (hhighPower : e ≤ c)
    (hlow : 2 * d ≤ η) (hlowPower : d + e ≤ c)
    (hin : 1 + c * ((∑ i, |a i| ^ (p - 2) * v i) + ∑ i, t i) ≤ input)
    (hout : output ≤ (∑ i, |b i| ^ p) + d * (∑ i, |b i| ^ (p - 2) * v i)
      + e * (∑ i, t i)) :
    output ≤ input := by
  have hp0 : 0 < p := by linarith
  have hp2 : 0 ≤ p - 2 := by linarith
  let variances := ∑ i, v i
  let powers := ∑ i, t i
  have hpower : 0 ≤ powers := Finset.sum_nonneg fun i _ => ht i
  have hb (i : Fin 2) : |b i| ≤ 1 := by
    have hterm : |b i| ^ p ≤ ∑ j, |b j| ^ p :=
      Finset.single_le_sum (fun j _ => Real.rpow_nonneg (abs_nonneg (b j)) p)
        (Finset.mem_univ i)
    apply (Real.rpow_le_rpow_iff (abs_nonneg _) zero_le_one hp0).mp
    simpa only [Real.one_rpow] using hterm.trans hmean
  have hbvar : (∑ i, |b i| ^ (p - 2) * v i) ≤ variances := by
    apply Finset.sum_le_sum
    intro i _
    have hbase : |b i| ^ (p - 2) ≤ 1 := by
      simpa only [Real.one_rpow] using Real.rpow_le_rpow (abs_nonneg _) (hb i) hp2
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hbase (hv i)
  have havar : 0 ≤ ∑ i, |a i| ^ (p - 2) * v i :=
    Finset.sum_nonneg fun i _ => mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (hv i)
  have hout' : output ≤ (∑ i, |b i| ^ p) + d * variances + e * powers := by
    exact hout.trans (by gcongr)
  rcases hgap with hlarge | hsmall
  · have hdom : d * variances ≤ c * (∑ i, |a i| ^ (p - 2) * v i) := by
      unfold variances
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      have heach := Real.rpow_le_rpow hδ (hlarge i) hp2
      have hfactor := hhigh.trans (mul_le_mul_of_nonneg_left heach hc)
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hfactor (hv i)
    have htail := mul_le_mul_of_nonneg_right hhighPower hpower
    change e * (∑ i, t i) ≤ c * (∑ i, t i) at htail
    change output ≤ (∑ i, |b i| ^ p) + d * variances + e * (∑ i, t i) at hout'
    nlinarith only [hout', hin, hmean, hdom, htail]
  · have hvariance : variances ≤ 2 + powers := by
      dsimp [variances, powers]
      rw [Fin.sum_univ_two, Fin.sum_univ_two]
      have h0 := hvt 0
      have h1 := hvt 1
      linarith only [h0, h1]
    have hmid := mul_le_mul_of_nonneg_left hvariance hd
    have hsum := mul_le_mul_of_nonneg_right hlowPower hpower
    have hnonneg := mul_nonneg hc havar
    change 1 + c * ((∑ i, |a i| ^ (p - 2) * v i) + powers) ≤ input at hin
    nlinarith only [hout', hin, hsmall, hlow, hmid, hsum, hnonneg]


open PopovIntegratedGap

private theorem variance_small {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {p : ℝ} (hp : 2 < p)
    (u : Ω → ℝ) (hu : Measurable u) (hb : ∃ M : ℝ, ∀ x, |u x| ≤ M) :
    (∫ x, (u x) ^ 2 ∂μ) ≤ 1 + ∫ x, |u x| ^ p ∂μ := by
  obtain ⟨M, hM⟩ := hb
  have hP : Integrable (fun x => |u x| ^ p) μ :=
    integrable_abs_rpow_of_bounded hu (by linarith) hM
  have h2 : Integrable (fun x => (u x) ^ 2) μ := by
    have h := integrable_abs_rpow_of_bounded (μ := μ) hu (p := 2) (by norm_num) hM
    simpa only [Real.rpow_two, sq_abs] using h
  have h := integral_mono h2 ((integrable_const (1 : ℝ)).add hP)
    (show (fun x => (u x) ^ 2) ≤ (fun x => 1 + |u x| ^ p) from fun x => by
      simpa only [sq_abs] using nonnegative_sq_le_one_add_rpow hp.le (abs_nonneg (u x)))
  change _ ≤ ∫ x, (1 + |u x| ^ p) ∂μ at h
  rw [integral_add (integrable_const (1 : ℝ)) hP] at h
  simpa using h

/-- Actual two-cell integral comparison. The scalar input inequalities are now
deduced from the measure, means, moments and compensation thresholds. -/
theorem two_cell_integral_comparison {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {p δ η r s : ℝ}
    (hp : 2 < p) (hδ : 0 ≤ δ) (hr : 0 ≤ r) (_hs : 0 ≤ s)
    (a b : Fin 2 → ℝ) (u w : Fin 2 → Ω → ℝ)
    (hu : ∀ i, Measurable (u i)) (hw : ∀ i, Measurable (w i))
    (hub : ∀ i, ∃ M : ℝ, ∀ x, |u i x| ≤ M) (hwb : ∀ i, ∃ M : ℝ, ∀ x, |w i x| ≤ M)
    (hu0 : ∀ i, ∫ x, u i x ∂μ = 0) (hw0 : ∀ i, ∫ x, w i x ∂μ = 0)
    (hvar : ∀ i, (∫ x, (w i x) ^ 2 ∂μ) ≤ r * ∫ x, (u i x) ^ 2 ∂μ)
    (hpow : ∀ i, (∫ x, |w i x| ^ p ∂μ) ≤ s * ∫ x, |u i x| ^ p ∂μ)
    (ha : ∑ i, |a i| ^ p = 1) (hmean : ∑ i, |b i| ^ p ≤ 1)
    (hgap : (∀ i, δ ≤ |a i|) ∨ (∑ i, |b i| ^ p) ≤ 1 - η)
    (hhigh : upperConstant p * r ≤ lowerConstant p * δ ^ (p - 2))
    (hhighPower : upperConstant p * s ≤ lowerConstant p)
    (hlow : 2 * (upperConstant p * r) ≤ η)
    (hlowPower : upperConstant p * r + upperConstant p * s ≤ lowerConstant p) :
    (∑ i, ∫ x, |b i + w i x| ^ p ∂μ) ≤ ∑ i, ∫ x, |a i + u i x| ^ p ∂μ := by
  let v i := ∫ x, (u i x) ^ 2 ∂μ
  let t i := ∫ x, |u i x| ^ p ∂μ
  let d := upperConstant p * r
  let e := upperConstant p * s
  have hp₀ : 0 < p := by linarith
  have hp₁ : 0 < p - 1 := by linarith
  have hpos : 0 ≤ upperConstant p := by unfold upperConstant; positivity
  have hcpos : 0 ≤ lowerConstant p := by unfold lowerConstant; positivity
  have hv (i) : 0 ≤ v i := integral_nonneg fun x => sq_nonneg _
  have ht (i) : 0 ≤ t i := integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg _) _
  have hvt (i) : v i ≤ 1 + t i := variance_small μ hp _ (hu i) (hub i)
  apply moment_comparison hp hδ hcpos (mul_nonneg hpos hr) a b v t _ _ hv ht hvt
    hmean hgap hhigh hhighPower hlow hlowPower
  · have h := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
      (mean_zero_bounds μ hp (a i) (u i) (hu i) (hub i) (hu0 i)).1
    change (∑ i, (|a i| ^ p + lowerConstant p * (|a i| ^ (p - 2) * v i + t i))) ≤ _ at h
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, ha] at h
    exact h
  · have h : ∀ i, (∫ x, |b i + w i x| ^ p ∂μ) ≤
        |b i| ^ p + (d * (|b i| ^ (p - 2) * v i) + e * t i) := by
      intro i
      refine (mean_zero_bounds μ hp (b i) (w i) (hw i) (hwb i) (hw0 i)).2.trans ?_
      have hscaled := mul_le_mul_of_nonneg_left (hvar i)
        (Real.rpow_nonneg (abs_nonneg (b i)) (p - 2))
      have hsum := mul_le_mul_of_nonneg_left (add_le_add hscaled (hpow i)) hpos
      dsimp only [d, e, v, t]
      nlinarith only [hsum]
    have h' := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h i
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h'
    linarith only [h']

/-- Convex interpolation of the normalized stretched sign flip between its
rank-one limit and the coordinate swap. -/
private theorem mean_interpolation {p t : ℝ} (hp : 1 ≤ p) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (a : ℝ × ℝ) :
    let u := (a.1 + a.2) / 2
    let v := (a.1 - a.2) / 2
    |v + t * u| ^ p + |v - t * u| ^ p ≤ (1 - t) * limitingPower p a + t * powerSum p a := by
  dsimp
  let u := (a.1 + a.2) / 2
  let v := (a.1 - a.2) / 2
  change |v + t * u| ^ p + |v - t * u| ^ p ≤ _
  have h₄ : v + u = a.1 := by dsimp [v, u]; ring
  have h₅ : v - u = -a.2 := by dsimp [v, u]; ring
  have hp₁ := weighted_abs_power hp (sub_nonneg.mpr ht₁) ht₀
    (by ring : 1 - t + t = 1) v (v + u)
  have hp₂ := weighted_abs_power hp (sub_nonneg.mpr ht₁) ht₀
    (by ring : 1 - t + t = 1) v (v - u)
  rw [show (1 - t) * v + t * (v + u) = v + t * u by ring, h₄] at hp₁
  rw [show (1 - t) * v + t * (v - u) = v - t * u by ring, h₅, abs_neg] at hp₂
  change _ ≤ (1 - t) * (2 * |v| ^ p) + t * (|a.1| ^ p + |a.2| ^ p)
  linarith only [hp₁, hp₂]

inductive MeanSign
  | keep | negate | stretch | stretchNegate

/-- The four possible sign changes on the two eigenvectors, divided
by the desired sign constant 1/s. -/
noncomputable def normalizedSign (s : ℝ) (sign : MeanSign) (a : Fin 2 → ℝ) : Fin 2 → ℝ :=
  let u := (a 0 + a 1) / 2
  let v := (a 0 - a 1) / 2
  match sign with
  | .keep => fun i => s * a i
  | .negate => fun i => -(s * a i)
  | .stretch => fun i => if i = 0 then v + s ^ 2 * u else v - s ^ 2 * u
  | .stretchNegate => fun i => -(if i = 0 then v + s ^ 2 * u else v - s ^ 2 * u)

private theorem exact_mean_bounds {p δ : ℝ} (hp : 2 < p) (hδ : 0 ≤ δ)
    (hδp : δ ^ p < 1 / 2) :
    ∃ η > 0, ∀ s : ℝ, 0 ≤ s → s ≤ 1 / 2 →
      ∀ (sign : MeanSign) (a : Fin 2 → ℝ), (∑ i, |a i| ^ p) = 1 →
      (∑ i, |normalizedSign s sign a i| ^ p) ≤ 1 ∧
      ((∀ i, δ ≤ |a i|) ∨ (∑ i, |normalizedSign s sign a i| ^ p) ≤ 1 - η) := by
  obtain ⟨g, hg, hgap⟩ := uniform_limiting_gap (by linarith : 1 < p) hδ hδp
  let η := min (g / 2) (1 / 2)
  have hη : 0 < η := lt_min (by linarith) (by norm_num)
  have ηG : η ≤ g / 2 := min_le_left _ _
  have ηHalf : η ≤ 1 / 2 := min_le_right _ _
  refine ⟨η, hη, ?_⟩
  intro s hs hsHalf sign a aSum
  let pair := (a 0, a 1)
  have hpair : powerSum p pair = 1 := by simpa [Fin.sum_univ_two, powerSum, pair] using aSum
  have ht₀ : 0 ≤ s ^ 2 := sq_nonneg _
  have htHalf : s ^ 2 ≤ 1 / 2 := by nlinarith [mul_nonneg hs (sub_nonneg.mpr hsHalf)]
  have ht₁ : s ^ 2 ≤ 1 := by linarith
  have hprop :
      (∑ i, |normalizedSign s sign a i| ^ p) ≤ 1 ∧
      ((∃ i, |a i| < δ) → (∑ i, |normalizedSign s sign a i| ^ p) ≤ 1 - η) := by
    have hsmall : s ^ p ≤ 1 / 2 := by
      have h := Real.rpow_le_rpow_of_exponent_ge' hs (show s ≤ 1 by linarith) (by norm_num : (0 : ℝ) ≤ 1) (show (1 : ℝ) ≤ p by linarith)
      rw [Real.rpow_one] at h
      exact h.trans hsHalf
    have hkeep : (∑ i, |s * a i| ^ p) = s ^ p := by
      simp_rw [abs_mul, abs_of_nonneg hs, Real.mul_rpow hs (abs_nonneg _)]
      rw [← Finset.mul_sum, aSum, mul_one]
    have hstretch :
        (∑ i, |normalizedSign s .stretch a i| ^ p) ≤ 1 ∧
        ((∃ i, |a i| < δ) → (∑ i, |normalizedSign s .stretch a i| ^ p) ≤ 1 - η) := by
      rw [Fin.sum_univ_two]
      have hlim : limitingPower p pair ≤ 1 := by
        have h := normalized_mean_power (p := p) (by linarith : 1 ≤ p) (t := 0)
          (by norm_num) (by norm_num) ((pair.1 + pair.2) / 2) ((pair.1 - pair.2) / 2)
        simp only [zero_mul, add_zero, sub_zero] at h
        have h1 : (pair.1 + pair.2) / 2 + (pair.1 - pair.2) / 2 = pair.1 := by ring
        have h2 : (pair.1 + pair.2) / 2 - (pair.1 - pair.2) / 2 = pair.2 := by ring
        rw [h1, h2] at h
        change _ ≤ powerSum p pair at h
        rw [hpair] at h
        unfold limitingPower
        linarith only [h]
      have hinterp := mean_interpolation (by linarith : 1 ≤ p) ht₀ ht₁ pair
      dsimp [pair] at hinterp
      rw [show powerSum p (a 0, a 1) = 1 from hpair] at hinterp
      simp only [normalizedSign, ite_eq_left rfl, show (1 : Fin 2) ≠ 0 by decide, ite_false]
      constructor
      · refine hinterp.trans ?_
        have h := mul_le_mul_of_nonneg_left hlim (by linarith : 0 ≤ 1 - s ^ 2)
        change (1 - s ^ 2) * limitingPower p (a 0, a 1) ≤ _ at h
        linarith only [h]
      · rintro ⟨i, hi⟩
        have hcut : |pair.1| ≤ δ ∨ |pair.2| ≤ δ := by
          fin_cases i
          · exact Or.inl hi.le
          · exact Or.inr hi.le
        have h := mul_le_mul_of_nonneg_left (hgap pair hpair hcut) (by linarith : 0 ≤ 1 - s ^ 2)
        have h' := mul_le_mul_of_nonneg_right (show (1 / 2 : ℝ) ≤ 1 - s ^ 2 by linarith) hg.le
        change (1 - s ^ 2) * limitingPower p (a 0, a 1) ≤ _ at h
        exact hinterp.trans (by nlinarith only [ηG, h, h'])
    cases sign
    · change (∑ i, |s * a i| ^ p) ≤ 1 ∧ _
      simp only [normalizedSign, hkeep]
      exact ⟨by linarith, fun _ => by linarith⟩
    · simpa only [normalizedSign, abs_neg, hkeep] using
        (show s ^ p ≤ 1 ∧ ((∃ i, |a i| < δ) → s ^ p ≤ 1 - η) from
          ⟨by linarith, fun _ => by linarith⟩)
    · exact hstretch
    · simpa only [normalizedSign, abs_neg] using hstretch
  refine ⟨hprop.1, ?_⟩
  by_cases h : ∀ i, δ ≤ |a i|
  · exact Or.inl h
  · push Not at h
    exact Or.inr (hprop.2 h)

/-- On the actual cell measure and for every normalized pair of means, there
are arbitrarily small positive normalizing factors for which all four mean
signs and every moment-preserving bounded cell transform satisfy the claimed
power inequality. -/
theorem normalized_sign_integral_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {p K τ : ℝ}
    (hp : 2 < p) (hK : 0 ≤ K) (hτ : 0 < τ) :
    ∃ s : ℝ, 0 < s ∧ s ≤ τ ∧ s * K ≤ 1 ∧
      ∀ (sign : MeanSign) (a : Fin 2 → ℝ) (u v : Fin 2 → Ω → ℝ),
      (∑ i, |a i| ^ p) = 1 →
      (∀ i, Measurable (u i)) → (∀ i, Measurable (v i)) →
      (∀ i, ∃ M : ℝ, ∀ x, |u i x| ≤ M) → (∀ i, ∃ M : ℝ, ∀ x, |v i x| ≤ M) →
      (∀ i, ∫ x, u i x ∂μ = 0) → (∀ i, ∫ x, v i x ∂μ = 0) →
      (∀ i, (∫ x, (v i x) ^ 2 ∂μ) = ∫ x, (u i x) ^ 2 ∂μ) →
      (∀ i, (∫ x, |v i x| ^ p ∂μ) ≤ K ^ p * ∫ x, |u i x| ^ p ∂μ) →
      (∑ i, ∫ x, |normalizedSign s sign a i + s * v i x| ^ p ∂μ) ≤
        ∑ i, ∫ x, |a i + u i x| ^ p ∂μ := by
  let δ : ℝ := 1 / 4
  have hδ : 0 < δ := by norm_num [δ]
  have hδp : δ ^ p < 1 / 2 := by
    have h := Real.rpow_le_rpow_of_exponent_ge hδ (show δ ≤ 1 by norm_num [δ])
      (show (1 : ℝ) ≤ p by linarith)
    rw [Real.rpow_one] at h
    exact h.trans_lt (by norm_num [δ])
  obtain ⟨η, hη, hmean⟩ := exact_mean_bounds hp hδ.le hδp
  have hp₀ : 0 < p := by linarith
  have hp₁ : 0 < p - 1 := by linarith
  let c := lowerConstant p
  let C := upperConstant p
  have hc : 0 < c := by unfold c lowerConstant; positivity
  have hC : 0 < C := by unfold C upperConstant; positivity
  have hKp : 0 ≤ K ^ p := Real.rpow_nonneg hK _
  let D := C * (1 + K ^ p)
  have hD : 0 < D := by unfold D; positivity
  let θ := min (c * δ ^ (p - 2)) (min (η / 2) c)
  have hθ : 0 < θ := lt_min (mul_pos hc (Real.rpow_pos_of_pos hδ _))
    (lt_min (by linarith) hc)
  let s := min τ (min (1 / (K + 1)) (min (1 / 2) (θ / D)))
  have hs : 0 < s := lt_min hτ (lt_min (by positivity) (lt_min (by norm_num) (div_pos hθ hD)))
  have hsτ : s ≤ τ := min_le_left _ _
  have hsK : s ≤ 1 / (K + 1) := (min_le_right _ _).trans (min_le_left _ _)
  have hsHalf : s ≤ 1 / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hsθ : s ≤ θ / D := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hKone : s * K ≤ 1 := by
    have h := (le_div_iff₀ (show 0 < K + 1 by positivity)).mp hsK
    nlinarith only [h, hs]
  refine ⟨s, hs, hsτ, hKone, ?_⟩
  intro sign a u v ha hu hv hub hvb hu0 hv0 hVar hPower
  obtain ⟨hM, hGap⟩ := hmean s hs.le hsHalf sign a ha
  let w (i : Fin 2) (x : Ω) := s * v i x
  have hw (i) : Measurable (w i) := measurable_const.mul (hv i)
  have hwb (i) : ∃ M : ℝ, ∀ x, |w i x| ≤ M := by
    obtain ⟨M, hM⟩ := hvb i
    refine ⟨s * M, fun x => ?_⟩
    rw [show w i x = s * v i x from rfl, abs_mul, abs_of_pos hs]
    exact mul_le_mul_of_nonneg_left (hM x) hs.le
  have hw0 (i) : (∫ x, w i x ∂μ) = 0 := by
    unfold w
    rw [integral_const_mul, hv0 i, mul_zero]
  have hwVar (i) : (∫ x, (w i x) ^ 2 ∂μ) ≤ s ^ 2 * ∫ x, (u i x) ^ 2 ∂μ := by
    unfold w
    simp_rw [mul_pow]
    rw [integral_const_mul, hVar i]
  have hwPower (i) : (∫ x, |w i x| ^ p ∂μ) ≤ s ^ p * K ^ p * ∫ x, |u i x| ^ p ∂μ := by
    unfold w
    simp_rw [abs_mul, abs_of_pos hs, Real.mul_rpow hs.le (abs_nonneg _)]
    rw [integral_const_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hPower i) (Real.rpow_nonneg hs.le _)
  have hsp := Real.rpow_le_rpow_of_exponent_ge hs (show s ≤ 1 by linarith)
    (show (2 : ℝ) ≤ p by linarith)
  rw [Real.rpow_two] at hsp
  have hs2 : s ^ 2 ≤ s := by nlinarith [mul_nonneg hs.le (sub_nonneg.mpr hsHalf)]
  have hCap : D * s ^ 2 ≤ θ := calc
    D * s ^ 2 ≤ D * s := mul_le_mul_of_nonneg_left hs2 hD.le
    _ ≤ θ := by linarith only [(le_div_iff₀ hD).mp hsθ]
  have hcomp : C * s ^ 2 + C * (s ^ p * K ^ p) ≤ θ := by
    have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsp hKp) hC.le
    unfold D at hCap
    nlinarith only [h, hCap]
  have hE : 0 ≤ C * (s ^ p * K ^ p) :=
    mul_nonneg hC.le (mul_nonneg (Real.rpow_nonneg hs.le _) hKp)
  have hR : 0 ≤ C * s ^ 2 := mul_nonneg hC.le (sq_nonneg _)
  have hcompR : C * s ^ 2 ≤ θ := by linarith only [hcomp, hE]
  have hcompE : C * (s ^ p * K ^ p) ≤ θ := by linarith only [hcomp, hR]
  have hθc : θ ≤ c := (min_le_right _ _).trans (min_le_right _ _)
  have hθη : θ ≤ η / 2 := (min_le_right _ _).trans (min_le_left _ _)
  exact two_cell_integral_comparison μ hp hδ.le (sq_nonneg _)
    (mul_nonneg (Real.rpow_nonneg hs.le _) hKp) a (normalizedSign s sign a) u w
    hu hw hub hwb hu0 hw0 hwVar hwPower ha hM hGap
    (hcompR.trans (min_le_left _ _)) (hcompE.trans hθc)
    (by linarith only [hcompR, hθη]) (hcomp.trans hθc)

/-- An antisymmetric nonzero pair of means attains the normalized bound. -/
theorem antisymmetric_sign_attains (s p x : ℝ) :
    let a : Fin 2 → ℝ := fun i => if i = 0 then x else -x
    (∑ i, |normalizedSign s .stretch a i| ^ p) = ∑ i, |a i| ^ p := by
  dsimp
  simp only [Fin.sum_univ_two, normalizedSign, ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false, abs_neg]
  rw [show (x + -x) / 2 = 0 by ring, show (x - -x) / 2 = x by ring]
  simp

private theorem normalizedSign_smul (s t : ℝ) (sign : MeanSign) (a : Fin 2 → ℝ)
    (i : Fin 2) : normalizedSign s sign (fun j => t * a j) i = t * normalizedSign s sign a i := by
  cases sign <;> simp only [normalizedSign] <;> (try split_ifs) <;> ring

/-- The two-cell sign bound holds on every bounded measurable input, including
when both means vanish. The same scale works for every input and mean sign. -/
theorem sign_integral_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {p K τ : ℝ}
    (hp : 2 < p) (hK : 0 ≤ K) (hτ : 0 < τ) :
    ∃ s : ℝ, 0 < s ∧ s ≤ τ ∧ s * K ≤ 1 ∧
      ∀ (sign : MeanSign) (a : Fin 2 → ℝ) (u v : Fin 2 → Ω → ℝ),
      (∀ i, Measurable (u i)) → (∀ i, Measurable (v i)) →
      (∀ i, ∃ M : ℝ, ∀ x, |u i x| ≤ M) → (∀ i, ∃ M : ℝ, ∀ x, |v i x| ≤ M) →
      (∀ i, ∫ x, u i x ∂μ = 0) → (∀ i, ∫ x, v i x ∂μ = 0) →
      (∀ i, (∫ x, (v i x) ^ 2 ∂μ) = ∫ x, (u i x) ^ 2 ∂μ) →
      (∀ i, (∫ x, |v i x| ^ p ∂μ) ≤ K ^ p * ∫ x, |u i x| ^ p ∂μ) →
      (∑ i, ∫ x, |normalizedSign s sign a i + s * v i x| ^ p ∂μ) ≤
        ∑ i, ∫ x, |a i + u i x| ^ p ∂μ := by
  obtain ⟨s, hs, hsτ, hsK, hbound⟩ := normalized_sign_integral_bound μ hp hK hτ
  refine ⟨s, hs, hsτ, hsK, ?_⟩
  intro sign a u v hu hv hub hvb hu0 hv0 hVar hPower
  have hp₀ : 0 < p := by linarith
  let A := ∑ i, |a i| ^ p
  have hA : 0 ≤ A := Finset.sum_nonneg fun i _ => Real.rpow_nonneg (abs_nonneg (a i)) _
  have hscale (t : ℝ) (ht : 0 ≤ t) (f : Ω → ℝ) :
      (∫ x, |t * f x| ^ p ∂μ) = t ^ p * ∫ x, |f x| ^ p ∂μ := by
    simp_rw [abs_mul, abs_of_nonneg ht, Real.mul_rpow ht (abs_nonneg _)]
    exact integral_const_mul _ _
  rcases eq_or_lt_of_le hA with hA₀ | hA₀
  · have ha₀ (i : Fin 2) : a i = 0 := by
      have hi : |a i| ^ p ≤ A := Finset.single_le_sum
        (fun j _ => Real.rpow_nonneg (abs_nonneg (a j)) _) (Finset.mem_univ i)
      by_contra hn
      have := Real.rpow_pos_of_pos (abs_pos.mpr hn) p
      linarith
    have hsign₀ (i : Fin 2) : normalizedSign s sign a i = 0 := by
      cases sign <;> simp [normalizedSign, ha₀]
    apply Finset.sum_le_sum
    intro i _
    simp_rw [hsign₀, ha₀, zero_add, hscale s hs.le]
    calc
      s ^ p * (∫ x, |v i x| ^ p ∂μ) ≤ s ^ p * (K ^ p * ∫ x, |u i x| ^ p ∂μ) :=
        mul_le_mul_of_nonneg_left (hPower i) (Real.rpow_nonneg hs.le _)
      _ = (s * K) ^ p * ∫ x, |u i x| ^ p ∂μ := by rw [Real.mul_rpow hs.le hK, mul_assoc]
      _ ≤ 1 * ∫ x, |u i x| ^ p ∂μ := by
        apply mul_le_mul_of_nonneg_right _ (integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg _) _)
        simpa using Real.rpow_le_rpow (mul_nonneg hs.le hK) hsK hp₀.le
      _ = _ := one_mul _
  · let t := A ^ (-p⁻¹)
    have ht : 0 < t := Real.rpow_pos_of_pos hA₀ _
    have htp : 0 < t ^ p := Real.rpow_pos_of_pos ht _
    have htA : t ^ p * A = 1 := by
      rw [show t = A ^ (-p⁻¹) from rfl, ← Real.rpow_mul hA]
      rw [show -p⁻¹ * p = -1 by field_simp [hp₀.ne'], Real.rpow_neg_one]
      exact inv_mul_cancel₀ hA₀.ne'
    let ascaled (i : Fin 2) := t * a i
    let uscaled (i : Fin 2) (x : Ω) := t * u i x
    let vscaled (i : Fin 2) (x : Ω) := t * v i x
    have hsum : (∑ i, |ascaled i| ^ p) = 1 := by
      simp_rw [ascaled, abs_mul, abs_of_pos ht, Real.mul_rpow ht.le (abs_nonneg _)]
      rw [← Finset.mul_sum]
      exact htA
    have hbounded (f : Ω → ℝ) (hf : ∃ M, ∀ x, |f x| ≤ M) :
        ∃ M, ∀ x, |t * f x| ≤ M := by
      obtain ⟨M, hM⟩ := hf
      refine ⟨t * M, fun x => ?_⟩
      rw [abs_mul, abs_of_pos ht]
      exact mul_le_mul_of_nonneg_left (hM x) ht.le
    have hcenter (f : Ω → ℝ) (hf : ∫ x, f x ∂μ = 0) :
        ∫ x, (t * f x) ∂μ = 0 := by rw [integral_const_mul, hf, mul_zero]
    have hvar (i : Fin 2) : (∫ x, (vscaled i x) ^ 2 ∂μ) = ∫ x, (uscaled i x) ^ 2 ∂μ := by
      simp_rw [vscaled, uscaled, mul_pow, integral_const_mul, hVar i]
    have hpower (i : Fin 2) : (∫ x, |vscaled i x| ^ p ∂μ) ≤
        K ^ p * ∫ x, |uscaled i x| ^ p ∂μ := by
      simp_rw [vscaled, uscaled, hscale t ht.le]
      rw [mul_left_comm (K ^ p)]
      exact mul_le_mul_of_nonneg_left (hPower i) htp.le
    have h := hbound sign ascaled uscaled vscaled hsum
      (fun i => measurable_const.mul (hu i)) (fun i => measurable_const.mul (hv i))
      (fun i => hbounded (u i) (hub i)) (fun i => hbounded (v i) (hvb i))
      (fun i => hcenter (u i) (hu0 i)) (fun i => hcenter (v i) (hv0 i)) hvar hpower
    have hleft (i : Fin 2) (x : Ω) : normalizedSign s sign ascaled i + s * vscaled i x =
        t * (normalizedSign s sign a i + s * v i x) := by
      simp only [ascaled, normalizedSign_smul, vscaled]
      ring
    have hright (i : Fin 2) (x : Ω) : ascaled i + uscaled i x = t * (a i + u i x) := by
      simp only [ascaled, uscaled, mul_add]
    simp_rw [hleft, hright, hscale t ht.le, ← Finset.mul_sum] at h
    exact (mul_le_mul_iff_right₀ htp).mp h

private theorem bounded_integrable {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : Measurable f)
    (hbound : ∃ M : ℝ, ∀ x, |f x| ≤ M) : Integrable f μ := by
  obtain ⟨M, hM⟩ := hbound
  exact Integrable.of_bound hf.aestronglyMeasurable M (Eventually.of_forall fun x =>
    (Real.norm_eq_abs _).symm ▸ hM x)

private theorem finite_expansion_moments {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (φ : ι → Ω → ℝ)
    (hφ : ∀ j, Measurable (φ j)) (M : ι → ℝ) (hM : ∀ j x, |φ j x| ≤ M j)
    (h0 : ∀ j, ∫ x, φ j x ∂μ = 0)
    (hOrtho : ∀ j k, (∫ x, φ j x * φ k x ∂μ) = if j = k then 1 else 0)
    (J : Finset ι) (c : ι → ℝ) :
    Measurable (fun x => ∑ j ∈ J, c j * φ j x) ∧
    (∃ B : ℝ, ∀ x, |∑ j ∈ J, c j * φ j x| ≤ B) ∧
    (∫ x, ∑ j ∈ J, c j * φ j x ∂μ) = 0 ∧
    (∫ x, (∑ j ∈ J, c j * φ j x) ^ 2 ∂μ) = ∑ j ∈ J, c j ^ 2 := by
  have hterm (j : ι) : Measurable (fun x => c j * φ j x) := measurable_const.mul (hφ j)
  have htermBound (j : ι) (x : Ω) : |c j * φ j x| ≤ |c j| * M j := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hM j x) (abs_nonneg _)
  have hprod (j k : ι) : Integrable (fun x => (c j * φ j x) * (c k * φ k x)) μ := by
    refine bounded_integrable ((hterm j).mul (hterm k)) ⟨(|c j| * M j) * (|c k| * M k), ?_⟩
    intro x
    rw [abs_mul]
    exact mul_le_mul (htermBound j x) (htermBound k x) (abs_nonneg _)
      ((abs_nonneg _).trans (htermBound j x))
  refine ⟨Finset.measurable_sum J fun j _ => hterm j, ⟨∑ j ∈ J, |c j| * M j, ?_⟩, ?_, ?_⟩
  · intro x
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => htermBound j x)
  · rw [integral_finsetSum J fun j _ => bounded_integrable (hterm j) ⟨_, htermBound j⟩]
    simp_rw [integral_const_mul, h0, mul_zero, Finset.sum_const_zero]
  · simp_rw [pow_two, Finset.sum_mul, Finset.mul_sum]
    rw [integral_finsetSum J fun j _ => integrable_finsetSum J fun k _ => hprod j k]
    apply Finset.sum_congr rfl
    intro j hj
    rw [integral_finsetSum J fun k _ => hprod j k]
    have h (k : ι) : (∫ x, (c j * φ j x) * (c k * φ k x) ∂μ) =
        if j = k then c j * c j else 0 := by
      have hrewrite (x : Ω) : (c j * φ j x) * (c k * φ k x) = (c j * c k) * (φ j x * φ k x) := by ring
      simp_rw [hrewrite, integral_const_mul, hOrtho]
      split_ifs with hjk <;> simp [hjk]
    simp_rw [h]
    rw [Finset.sum_eq_single_of_mem (f := fun k => if j = k then c j * c j else 0) j hj]
    · simp
    · intro k _ hkj
      exact ite_eq_right (Ne.symm hkj)

/-- Finite sums of bounded mean-zero orthonormal functions supply the exact
variance and mean identities. The only analytic input about the family in
this bridge is the uniform Lᵖ bound for coefficient signs. -/
theorem orthonormal_sign_integral_bound {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {p K τ : ℝ}
    (hp : 2 < p) (hK : 0 ≤ K) (hτ : 0 < τ) (φ : ι → Ω → ℝ)
    (hφ : ∀ j, Measurable (φ j)) (M : ι → ℝ) (hM : ∀ j x, |φ j x| ≤ M j)
    (h0 : ∀ j, ∫ x, φ j x ∂μ = 0)
    (hOrtho : ∀ j k, (∫ x, φ j x * φ k x ∂μ) = if j = k then 1 else 0)
    (hPower : ∀ (J : Finset ι) (c ε : ι → ℝ), (∀ j, ε j = 1 ∨ ε j = -1) →
      (∫ x, |∑ j ∈ J, (ε j * c j) * φ j x| ^ p ∂μ) ≤
        K ^ p * ∫ x, |∑ j ∈ J, c j * φ j x| ^ p ∂μ) :
    ∃ s : ℝ, 0 < s ∧ s ≤ τ ∧ ∀ (sign : MeanSign) (a : Fin 2 → ℝ)
      (J : Fin 2 → Finset ι) (c ε : Fin 2 → ι → ℝ), (∀ i j, ε i j = 1 ∨ ε i j = -1) →
      (∑ i, ∫ x, |normalizedSign s sign a i + s * (∑ j ∈ J i, (ε i j * c i j) * φ j x)| ^ p ∂μ) ≤
        ∑ i, ∫ x, |a i + (∑ j ∈ J i, c i j * φ j x)| ^ p ∂μ := by
  obtain ⟨s, hs, hsτ, _, hbound⟩ := sign_integral_bound μ hp hK hτ
  refine ⟨s, hs, hsτ, fun sign a J c ε hε => ?_⟩
  let c' (i : Fin 2) (j : ι) := ε i j * c i j
  have hu (i : Fin 2) := finite_expansion_moments μ φ hφ M hM h0 hOrtho (J i) (c i)
  have hv (i : Fin 2) := finite_expansion_moments μ φ hφ M hM h0 hOrtho (J i) (c' i)
  refine hbound sign a (fun i x => ∑ j ∈ J i, c i j * φ j x)
    (fun i x => ∑ j ∈ J i, c' i j * φ j x)
    (fun i => (hu i).1) (fun i => (hv i).1) (fun i => (hu i).2.1) (fun i => (hv i).2.1)
    (fun i => (hu i).2.2.1) (fun i => (hv i).2.2.1) (fun i => ?_)
    (fun i => hPower (J i) (c i) (ε i) (hε i))
  rw [(hv i).2.2.2, (hu i).2.2.2]
  apply Finset.sum_congr rfl
  intro j _
  rcases hε i j with hj | hj <;> simp [c', hj]

#print axioms normalized_sign_integral_bound
#print axioms antisymmetric_sign_attains
#print axioms sign_integral_bound
#print axioms orthonormal_sign_integral_bound

#print axioms PopovIntegratedGap.mean_zero_bounds
#print axioms two_cell_integral_comparison

end EqualSigns

end EqualSigns

section DyadicTransform

open Set

noncomputable section
namespace PopovDyadic

private def piece (p a b x : ℝ) : ℝ :=
  (a - b * x) * x ^ (p - 1)

private def pieceDeriv (p a b x : ℝ) : ℝ :=
  ((p - 1) * a - p * b * x) * x ^ (p - 2)

private theorem hasDerivAt_piece (p a b : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (piece p a b) (pieceDeriv p a b x) x := by
  have hlin : HasDerivAt (fun u : ℝ => a - b * u) (-b) x := by
    simpa only [Pi.sub_apply, id_eq, mul_one, zero_sub] using (hasDerivAt_const x a).fun_sub ((hasDerivAt_id x).const_mul b)
  have h := hlin.mul (Real.hasDerivAt_rpow_const (p := p - 1) (Or.inl hx.ne'))
  convert h using 1
  · rfl
  simp only [pieceDeriv]
  rw [show p - 1 - 1 = p - 2 by ring, show x ^ (p - 1) = x ^ (p - 2) * x by
    rw [← Real.rpow_add_one hx.ne']; congr 1; ring]
  ring

private theorem hasDerivAt_pieceDeriv (p a b : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (pieceDeriv p a b)
      ((p - 1) * ((p - 2) * a - p * b * x) * x ^ (p - 3)) x := by
  have hlin : HasDerivAt (fun u : ℝ => (p - 1) * a - (p * b) * u) (-(p * b)) x := by
    simpa only [Pi.sub_apply, id_eq, mul_one, zero_sub] using (hasDerivAt_const x ((p - 1) * a)).fun_sub
      ((hasDerivAt_id x).const_mul (p * b))
  have h := hlin.mul (Real.hasDerivAt_rpow_const (p := p - 2) (Or.inl hx.ne'))
  convert h using 1
  · rfl
  rw [show p - 2 - 1 = p - 3 by ring, show x ^ (p - 2) = x ^ (p - 3) * x by
    rw [← Real.rpow_add_one hx.ne']; congr 1; ring]
  ring

private theorem pieceDeriv_antitone {p t a b : ℝ} (hp : 2 < p) (ht : 0 ≤ t) (hb : 0 ≤ b)
    (hs : (p - 2) * a ≤ p * b * t) : AntitoneOn (pieceDeriv p a b) (Ici t) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici t)
  · unfold pieceDeriv
    exact (by fun_prop : Continuous fun x : ℝ => (p - 1) * a - p * b * x).continuousOn.mul
      (Real.continuous_rpow_const (by linarith : 0 ≤ p - 2)).continuousOn
  · intro x hx
    exact (hasDerivAt_pieceDeriv p a b (ht.trans_lt (by simpa using hx))).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ici, mem_Ioi] at hx
    rw [(hasDerivAt_pieceDeriv p a b (ht.trans_lt hx)).deriv]
    have hpb : 0 ≤ p * b := mul_nonneg (by linarith) hb
    have : (p - 2) * a - p * b * x ≤ 0 := sub_nonpos.mpr
      (hs.trans (mul_le_mul_of_nonneg_left hx.le hpb))
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by linarith) this)
      (Real.rpow_nonneg (ht.trans hx.le) _)

private def remainder (p t a b m x : ℝ) : ℝ :=
  piece p a b x - piece p a b t - m * (x - t)

private theorem hasDerivAt_remainder (p t a b m : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (remainder p t a b m) (pieceDeriv p a b x - m) x := by
  have hlin : HasDerivAt (fun u : ℝ => m * (u - t)) m x := by
    simpa using ((hasDerivAt_id x).sub (hasDerivAt_const x t)).const_mul m
  exact ((hasDerivAt_piece p a b hx).sub_const _).sub hlin

private theorem continuous_remainder {p t a b m : ℝ} (hp : 2 < p) :
    Continuous (remainder p t a b m) := by
  unfold remainder piece
  exact ((by fun_prop : Continuous fun x : ℝ => a - b * x).mul
    (Real.continuous_rpow_const (by linarith : 0 ≤ p - 1))).sub continuous_const
    |>.sub (by fun_prop)

private theorem remainder_concaveOn {p t a b m : ℝ} (hp : 2 < p) (ht : 0 ≤ t)
    (hb : 0 ≤ b) (hs : (p - 2) * a ≤ p * b * t) :
    ConcaveOn ℝ (Ici t) (remainder p t a b m) := by
  have hderiv (x : ℝ) (hx : x ∈ interior (Ici t)) :
      HasDerivAt (remainder p t a b m) (pieceDeriv p a b x - m) x :=
    hasDerivAt_remainder p t a b m (ht.trans_lt (by simpa using hx))
  have hAnti : AntitoneOn (deriv (remainder p t a b m)) (interior (Ici t)) := by
    intro x hx y hy hxy
    rw [(hderiv x hx).deriv, (hderiv y hy).deriv]
    exact sub_le_sub_right (pieceDeriv_antitone hp ht hb hs (interior_subset hx)
      (interior_subset hy) hxy) _
  exact hAnti.concaveOn_of_deriv (convex_Ici t) (continuous_remainder hp).continuousOn
    (fun x hx => (hderiv x hx).differentiableAt.differentiableWithinAt)

private theorem remainder_antitone {p t a b m : ℝ} (hp : 2 < p) (ht : 0 ≤ t)
    (hb : 0 ≤ b) (hs : (p - 2) * a ≤ p * b * t)
    (hm : pieceDeriv p a b t ≤ m) : AntitoneOn (remainder p t a b m) (Ici t) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici t) (continuous_remainder hp).continuousOn
  · intro x hx
    exact (hasDerivAt_remainder p t a b m (ht.trans_lt (by simpa using hx))).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ici, mem_Ioi] at hx
    rw [(hasDerivAt_remainder p t a b m (ht.trans_lt hx)).deriv, sub_nonpos]
    exact (pieceDeriv_antitone hp ht hb hs (self_mem_Ici : t ∈ Ici t) (mem_Ici.mpr hx.le) hx.le).trans hm

private theorem concaveOn_clamp {t : ℝ} {f : ℝ → ℝ}
    (hf : ConcaveOn ℝ (Ici t) f) (hm : AntitoneOn f (Ici t)) :
    ConcaveOn ℝ univ (fun x => f (max t x)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  have hcombo : t ≤ a * max t x + b * max t y := by
    calc t = a * t + b * t := by linear_combination -t * hab
         _ ≤ a * max t x + b * max t y := by gcongr <;> exact le_max_left _ _
  have hle : max t (a * x + b * y) ≤ a * max t x + b * max t y :=
    max_le hcombo (by gcongr <;> exact le_max_right _ _)
  have hJensen : a * f (max t x) + b * f (max t y) ≤ f (a * max t x + b * max t y) := by
    simpa [smul_eq_mul] using hf.2 (mem_Ici.mpr (le_max_left t x)) (mem_Ici.mpr (le_max_left t y)) ha hb hab
  simpa [smul_eq_mul] using hJensen.trans
    (hm (show max t (a * x + b * y) ∈ Ici t from mem_Ici.mpr (le_max_left _ _))
      (show a * max t x + b * max t y ∈ Ici t from mem_Ici.mpr hcombo) hle)

private def diag (p t s : ℝ) : ℝ :=
  (|s - t| - (p - 1) * |s + t|) * (max |s| |t|) ^ (p - 1)

private theorem diag_concave_nonneg {p t : ℝ} (hp : 2 < p) (ht : 0 ≤ t) :
    ConcaveOn ℝ univ (diag p t) := by
  let c : ℝ := t ^ (p - 1)
  have htc : t * t ^ (p - 2) = c := by
    dsimp [c]
    rw [show p - 1 = 1 + (p - 2) by ring]
    rw [Real.rpow_add_of_nonneg ht (by norm_num : (0 : ℝ) ≤ 1) (by linarith : 0 ≤ p - 2), Real.rpow_one]
  have hL (s : ℝ) :
      diag p t s =
        ((2 - p) * t - p * s) * c +
          remainder p t (p * t) (p - 2) (p * c) (max t (-s)) +
          remainder p t (-p * t) (p - 2) (-p * c) (max t s) := by
    by_cases hl : s ≤ -t
    · have hs : s ≤ 0 := by linarith
      have hst : s ≤ t := hs.trans ht
      have hts : t ≤ -s := by linarith
      rw [diag, abs_of_nonpos (sub_nonpos.mpr hst), abs_of_nonpos (by linarith : s + t ≤ 0),
        abs_of_nonpos hs, abs_of_nonneg ht, max_eq_left hts, max_eq_right hts, max_eq_left hst]
      simp only [remainder, piece, sub_self, mul_zero, add_zero]
      dsimp [c]
      ring
    · by_cases hr : t ≤ s
      · have hs : 0 ≤ s := ht.trans hr
        have hst : -s ≤ t := by linarith
        rw [diag, abs_of_nonneg (sub_nonneg.mpr hr), abs_of_nonneg (by positivity : 0 ≤ s + t),
          abs_of_nonneg hs, abs_of_nonneg ht, max_eq_left hr, max_eq_left hst, max_eq_right hr]
        simp only [remainder, piece, sub_self, mul_zero, add_zero]
        dsimp [c]
        ring
      · have hst : -s ≤ t := by linarith
        have hst' : s ≤ t := le_of_not_ge hr
        have habs : |s| ≤ t := abs_le.mpr ⟨le_of_not_ge hl, hst'⟩
        rw [diag, abs_of_nonpos (sub_nonpos.mpr hst'), abs_of_nonneg (by linarith : 0 ≤ s + t),
          abs_of_nonneg ht, max_eq_right habs, max_eq_left hst, max_eq_left hst']
        simp only [remainder, sub_self, mul_zero, add_zero]
        dsimp [c]
        ring
  have hb : 0 ≤ p - 2 := by linarith
  have hLeft : (p - 2) * (p * t) ≤ p * (p - 2) * t := by ring_nf; rfl
  have hRight : (p - 2) * (-p * t) ≤ p * (p - 2) * t := by
    calc _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb (mul_nonpos_of_nonpos_of_nonneg (by linarith) ht)
         _ ≤ _ := by positivity
  have hLeftSlope : pieceDeriv p (p * t) (p - 2) t ≤ p * c := by
    unfold pieceDeriv
    rw [← htc]
    ring_nf
    rfl
  have hRightSlope : pieceDeriv p (-p * t) (p - 2) t ≤ -p * c := by
    unfold pieceDeriv
    have hc : 0 ≤ c := Real.rpow_nonneg ht _
    calc
      _ = p * (3 - 2 * p) * c := by rw [← htc]; ring
      _ ≤ -p * c := by
        have h : p * (3 - 2 * p) ≤ -p := by nlinarith
        exact mul_le_mul_of_nonneg_right h hc
  have hLeftC := concaveOn_clamp
    (remainder_concaveOn (m := p * c) hp ht hb hLeft)
    (remainder_antitone hp ht hb hLeft hLeftSlope)
  have hRightC := concaveOn_clamp
    (remainder_concaveOn (m := -p * c) hp ht hb hRight)
    (remainder_antitone hp ht hb hRight hRightSlope)
  refine ⟨convex_univ, fun x hx y hy a b ha hb hab => ?_⟩
  have hleft := hLeftC.2 (mem_univ (-x)) (mem_univ (-y)) ha hb hab
  have hright := hRightC.2 hx hy ha hb hab
  simp only [smul_eq_mul] at hleft hright ⊢
  rw [show a * -x + b * -y = -(a * x + b * y) by ring] at hleft
  simp only [hL]
  have haffine :
      a * (((2 - p) * t - p * x) * c) + b * (((2 - p) * t - p * y) * c) =
        ((2 - p) * t - p * (a * x + b * y)) * c := by
    linear_combination ((2 - p) * t * c) * hab
  linarith

private theorem diag_concave {p t : ℝ} (hp : 2 < p) : ConcaveOn ℝ univ (diag p t) := by
  by_cases ht : 0 ≤ t
  · exact diag_concave_nonneg hp ht
  · have hflip (x : ℝ) : diag p t x = diag p (-t) (-x) := by
      unfold diag
      rw [show -x - -t = -(x - t) by ring, show -x + -t = -(x + t) by ring]
      simp only [abs_neg]
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    have h := (diag_concave_nonneg hp (neg_nonneg.mpr (le_of_not_ge ht))).2
      (mem_univ (-x)) (mem_univ (-y)) ha hb hab
    simp only [smul_eq_mul] at h ⊢
    rw [show a * -x + b * -y = -(a * x + b * y) by ring] at h
    simpa only [hflip] using h

/-- A nonsharp Bellman potential for binary martingale transforms. -/
def potential (p x y : ℝ) : ℝ :=
  (|y| - (p - 1) * |x|) * (|x| + |y|) ^ (p - 1)

private theorem max_abs_add_sub (x y : ℝ) : max |x + y| |x - y| = |x| + |y| := by
  have h₁ : |x + y| ≤ |x| + |y| := abs_add_le _ _
  have h₂ : |x - y| ≤ |x| + |y| := by simpa only [sub_eq_add_neg, abs_neg] using abs_add_le x (-y)
  apply le_antisymm (max_le h₁ h₂)
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
  · calc _ = |x + y| := by rw [abs_of_nonneg hx, abs_of_nonneg hy, abs_of_nonneg (add_nonneg hx hy)]
         _ ≤ _ := le_max_left _ _
  · calc _ = |x - y| := by
           rw [abs_of_nonneg hx, abs_of_nonpos hy, abs_of_nonneg (sub_nonneg.mpr (hy.trans hx))]
           ring
         _ ≤ _ := le_max_right _ _
  · calc _ = |x - y| := by
           rw [abs_of_nonpos hx, abs_of_nonneg hy, abs_of_nonpos (sub_nonpos.mpr (hx.trans hy))]
           ring
         _ ≤ _ := le_max_right _ _
  · calc _ = |x + y| := by
           rw [abs_of_nonpos hx, abs_of_nonpos hy, abs_of_nonpos (add_nonpos hx hy)]
           ring
         _ ≤ _ := le_max_left _ _

private theorem diag_eq_twice (p x y : ℝ) :
    diag p (x - y) (x + y) = 2 * potential p x y := by
  unfold diag potential
  rw [max_abs_add_sub, show x + y - (x - y) = 2 * y by ring,
    show x + y + (x - y) = 2 * x by ring, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  ring

private theorem potential_neg_right (p x y : ℝ) : potential p x (-y) = potential p x y := by
  simp only [potential, abs_neg]

theorem potential_midpoint_sign {p : ℝ} (hp : 2 < p) (x y d ε : ℝ)
    (hε : ε = 1 ∨ ε = -1) :
    (potential p (x + d) (y + ε * d) + potential p (x - d) (y - ε * d)) / 2
      ≤ potential p x y := by
  have hplus (u v : ℝ) : (potential p (u + d) (v + d) + potential p (u - d) (v - d)) / 2
      ≤ potential p u v := by
    have h := (diag_concave (p := p) (t := u - v) hp).2
      (mem_univ ((u + d) + (v + d))) (mem_univ ((u - d) + (v - d)))
      (show 0 ≤ (1 / 2 : ℝ) by norm_num) (show 0 ≤ (1 / 2 : ℝ) by norm_num) (by norm_num)
    simp only [smul_eq_mul] at h
    have hleft : diag p (u - v) ((u + d) + (v + d)) = 2 * potential p (u + d) (v + d) := by
      rw [show u - v = (u + d) - (v + d) by ring, diag_eq_twice]
    have hright : diag p (u - v) ((u - d) + (v - d)) = 2 * potential p (u - d) (v - d) := by
      rw [show u - v = (u - d) - (v - d) by ring, diag_eq_twice]
    rw [show (1 / 2 : ℝ) * (u + d + (v + d)) + 1 / 2 * (u - d + (v - d)) = u + v by ring,
      hleft, hright, diag_eq_twice] at h
    linarith
  rcases hε with rfl | rfl
  · simpa using hplus x y
  · have h := hplus x (-y)
    rw [show -y + d = -(y + -1 * d) by ring, show -y - d = -(y - -1 * d) by ring] at h
    simpa only [potential_neg_right] using h

theorem abs_rpow_le_potential {p : ℝ} (hp : 2 < p) (x y : ℝ) :
    |y| ^ p ≤ 2 * potential p x y + (2 * p) ^ p * |x| ^ p := by
  let z : ℝ := |x| + |y|
  let w : ℝ := 2 * p * |x|
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hpow (a : ℝ) (ha : 0 ≤ a) : a ^ p = a * a ^ (p - 1) := by
    calc a ^ p = a ^ (1 + (p - 1)) := by congr 1; ring
         _ = a * a ^ (p - 1) := by
           rw [Real.rpow_add_of_nonneg ha (by norm_num : (0 : ℝ) ≤ 1) (by linarith : 0 ≤ p - 1), Real.rpow_one]
  have hy : |y| ^ p ≤ z ^ p := Real.rpow_le_rpow (abs_nonneg _) (by dsimp [z]; linarith [abs_nonneg x]) (by linarith)
  have hmult : (w - z) * z ^ (p - 1) ≤ w ^ p := by
    rcases le_total z w with hzw | hwz
    · rw [hpow w hw]
      exact mul_le_mul (by linarith) (Real.rpow_le_rpow hz hzw (by linarith))
        (Real.rpow_nonneg hz _) hw
    · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hwz) (Real.rpow_nonneg hz _)).trans
        (Real.rpow_nonneg hw _)
  have hcompare : z ^ p - 2 * potential p x y = (w - z) * z ^ (p - 1) := by
    rw [hpow z hz]
    unfold potential
    dsimp [z, w]
    ring
  rw [← hcompare] at hmult
  have hwPow : w ^ p = (2 * p) ^ p * |x| ^ p :=
    Real.mul_rpow (by positivity) (abs_nonneg _)
  rw [hwPow] at hmult
  linarith

/-- The data of a finite fair binary martingale and a predictable coefficient-sign transform.
The signed increment uses the same sign at both children of each node. -/
inductive Run : ℕ → ℝ → ℝ → Type
  | leaf (x y : ℝ) : Run 0 x y
  | branch {n : ℕ} {x y : ℝ} (d ε : ℝ) (hε : ε = 1 ∨ ε = -1)
      (left : Run n (x + d) (y + ε * d)) (right : Run n (x - d) (y - ε * d)) :
      Run (n + 1) x y

/-- The uniform mean over the terminal states of a complete binary tree. -/
def Run.average (observation : ℝ → ℝ → ℝ) {n : ℕ} {x y : ℝ} : Run n x y → ℝ
  | .leaf a b => observation a b
  | .branch _ _ _ left right => (left.average observation + right.average observation) / 2

theorem Run.average_potential_le {p : ℝ} (hp : 2 < p) {n : ℕ} {x y : ℝ}
    (run : Run n x y) : run.average (potential p) ≤ potential p x y := by
  induction run with
  | leaf x y => exact le_rfl
  | @branch n x y d ε hε left right hleft hright =>
    change (left.average (potential p) + right.average (potential p)) / 2 ≤ potential p x y
    exact (div_le_div_of_nonneg_right (add_le_add hleft hright) (by norm_num)).trans
      (potential_midpoint_sign hp x y d ε hε)

private theorem Run.terminal_bound {p : ℝ} (hp : 2 < p) {n : ℕ} {x y : ℝ}
    (run : Run n x y) : run.average (fun _ b => |b| ^ p)
      ≤ 2 * run.average (potential p) + (2 * p) ^ p * run.average (fun a _ => |a| ^ p) := by
  induction run with
  | leaf x y => exact abs_rpow_le_potential hp x y
  | branch d ε hε left right hleft hright =>
    simp only [Run.average]
    linarith

/-- Uniform (p)-power bound for finite dyadic sign transforms, independent of the depth. -/
theorem Run.signed_terminal_power_le {p : ℝ} (hp : 2 < p) {n : ℕ} {x y : ℝ}
    (run : Run n x y) (h : |y| ≤ |x|) :
    run.average (fun _ b => |b| ^ p) ≤ (2 * p) ^ p * run.average (fun a _ => |a| ^ p) := by
  have ha : 0 ≤ |x| := abs_nonneg _
  have hpot : potential p x y ≤ 0 := by
    unfold potential
    apply mul_nonpos_of_nonpos_of_nonneg _ (Real.rpow_nonneg (by positivity) _)
    nlinarith
  have htotal := run.terminal_bound hp
  have hmean : run.average (potential p) ≤ 0 := (run.average_potential_le hp).trans hpot
  linarith

#print axioms Run.signed_terminal_power_le

/-- The leaves of the complete dyadic tree at depth `n`. -/
def Word : ℕ → Type
  | 0 => Unit
  | n + 1 => Bool × Word n

/-- The expectation for the uniform probability measure on the leaves. -/
def wordMean : {n : ℕ} → (Word n → ℝ) → ℝ
  | 0, f => f ()
  | n + 1, f => (wordMean (fun w : Word n => f (false, w)) +
      wordMean (fun w : Word n => f (true, w))) / 2

/-- Ordinary Haar coefficients with independently chosen signs on the internal tree nodes.
The unnormalized Haar at each node takes the values (1,-1,0). -/
inductive HaarData : ℕ → Type
  | empty : HaarData 0
  | node {n : ℕ} (c ε : ℝ) (sign : ε = 1 ∨ ε = -1) (left right : HaarData n) : HaarData (n + 1)

/-- The mean-zero Haar polynomial in one coordinate on the uniform dyadic leaves. -/
def HaarData.value : {n : ℕ} → HaarData n → Word n → ℝ
  | 0, .empty, _ => 0
  | _ + 1, .node c _ _ left right, (b, w) =>
      if b = false then c + left.value w else -c + right.value w

/-- The Haar polynomial after applying the specified independent signs. -/
def HaarData.signedValue : {n : ℕ} → HaarData n → Word n → ℝ
  | 0, .empty, _ => 0
  | _ + 1, .node c ε _ left right, (b, w) =>
      if b = false then ε * c + left.signedValue w else -(ε * c) + right.signedValue w

private def HaarData.toRun : {n : ℕ} → HaarData n → (a b : ℝ) → Run n a b
  | 0, .empty, a, b => .leaf a b
  | _ + 1, .node c ε hs left right, a, b =>
      .branch c ε hs (left.toRun (a + c) (b + ε * c)) (right.toRun (a - c) (b - ε * c))

private theorem HaarData.average_toRun {n : ℕ} (t : HaarData n) (a b : ℝ) (f : ℝ → ℝ → ℝ) :
    (t.toRun a b).average f = wordMean (fun w => f (a + t.value w) (b + t.signedValue w)) := by
  induction t generalizing a b with
  | empty => simp [HaarData.toRun, HaarData.value, HaarData.signedValue, Run.average, wordMean]
  | node c ε hs left right hleft hright =>
    simp only [HaarData.toRun, Run.average, hleft, hright, wordMean, HaarData.value, HaarData.signedValue,
      Bool.true_eq_false, ↓reduceIte]
    simp only [add_assoc, sub_eq_add_neg]

/-- A uniform bound for arbitrary coefficient signs in finite depth one-dimensional
dyadic Haar polynomials, including the possible sign on the constant. -/
theorem HaarData.signed_power_le {p : ℝ} (hp : 2 < p) {n : ℕ} (t : HaarData n)
    (a b : ℝ) (h : |b| ≤ |a|) :
    wordMean (fun w => |b + t.signedValue w| ^ p) ≤
      (2 * p) ^ p * wordMean (fun w => |a + t.value w| ^ p) := by
  have hRun := (t.toRun a b).signed_terminal_power_le hp h
  simpa only [HaarData.average_toRun] using hRun

#print axioms HaarData.signed_power_le

theorem wordMean_mono {n : ℕ} {f g : Word n → ℝ} (h : ∀ w, f w ≤ g w) :
    wordMean f ≤ wordMean g := by
  induction n with
  | zero => exact h ()
  | succ n ih =>
    simp only [wordMean]
    exact div_le_div_of_nonneg_right (add_le_add (ih fun w => h (false, w)) (ih fun w => h (true, w))) (by norm_num)

theorem wordMean_const {n : ℕ} (x : ℝ) : wordMean (fun _ : Word n => x) = x := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [wordMean, ih]; ring

theorem wordMean_mul {n : ℕ} (c : ℝ) (f : Word n → ℝ) :
    wordMean (fun w => c * f w) = c * wordMean f := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [wordMean, ih]; ring

theorem wordMean_add {n : ℕ} (f g : Word n → ℝ) :
    wordMean (fun w => f w + g w) = wordMean f + wordMean g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [wordMean, ih]; ring

/-- A scalar Rademacher sum with independent signs indexed by a Boolean word. -/
def rademacherSum : {n : ℕ} → (Fin n → ℝ) → Word n → ℝ
  | 0, _, _ => 0
  | n + 1, a, (b, w) =>
      (if b = false then a 0 else -a 0) + rademacherSum (fun i : Fin n => a i.succ) w

def energy {n : ℕ} (a : Fin n → ℝ) : ℝ := ∑ i, (a i) ^ 2

theorem energy_nonneg {n : ℕ} (a : Fin n → ℝ) : 0 ≤ energy a := by
  unfold energy
  positivity

private theorem energy_succ {n : ℕ} (a : Fin (n + 1) → ℝ) :
    energy a = (a 0) ^ 2 + energy (fun i : Fin n => a i.succ) := by
  unfold energy
  exact Fin.sum_univ_succ (fun i => a i ^ 2)

theorem wordMean_exp_rademacher {n : ℕ} (a : Fin n → ℝ) (t : ℝ) :
    wordMean (fun w => Real.exp (t * rademacherSum a w)) ≤ Real.exp (t ^ 2 * energy a / 2) := by
  induction n with
  | zero => simp [wordMean, rademacherSum, energy]
  | succ n ih =>
    let a' : Fin n → ℝ := fun i => a i.succ
    let F : Word n → ℝ := fun w => Real.exp (t * rademacherSum a' w)
    simp only [wordMean, rademacherSum, Bool.true_eq_false, ↓reduceIte, mul_add, Real.exp_add, wordMean_mul]
    change (Real.exp (t * a 0) * wordMean F + Real.exp (t * -a 0) * wordMean F) / 2 ≤ _
    rw [show t * -a 0 = -(t * a 0) by ring]
    have hmean : 0 ≤ wordMean F := by
      rw [← wordMean_const (n := n) 0]
      exact wordMean_mono fun w => (Real.exp_pos _).le
    calc
      _ = Real.cosh (t * a 0) * wordMean F := by rw [Real.cosh_eq]; ring
      _ ≤ Real.exp ((t * a 0) ^ 2 / 2) * Real.exp (t ^ 2 * energy a' / 2) :=
        mul_le_mul (Real.cosh_le_exp_half_sq _) (ih a') hmean (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add, energy_succ]; congr 1; dsimp [a']; ring

private theorem rpow_le_scaled_exponentials {p : ℝ} (hp : 0 ≤ p) {m : ℕ} (hm : p ≤ m) (x : ℝ) :
    |x| ^ p ≤ ((m.factorial : ℝ) + 1) * (Real.exp x + Real.exp (-x)) := by
  have hE : Real.exp |x| ≤ Real.exp x + Real.exp (-x) := by
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h]
      exact le_add_of_nonneg_right (Real.exp_pos _).le
    · rw [abs_of_nonpos h]
      exact le_add_of_nonneg_left (Real.exp_pos _).le
  have h : |x| ^ p ≤ ((m.factorial : ℝ) + 1) * Real.exp |x| := by
    rcases le_total |x| 1 with hx | hx
    · calc _ ≤ 1 := Real.rpow_le_one (abs_nonneg _) hx hp
           _ = (1 : ℝ) * Real.exp 0 := by simp
           _ ≤ _ := mul_le_mul (by linarith [Nat.cast_nonneg (α := ℝ) m.factorial]) (Real.exp_le_exp.mpr (abs_nonneg _)) (by positivity) (by positivity)
    · calc
        _ ≤ |x| ^ (m : ℝ) := Real.rpow_le_rpow_of_exponent_le hx hm
        _ ≤ (m.factorial : ℝ) * Real.exp |x| := by
          rw [mul_comm, Real.rpow_natCast]
          exact (div_le_iff₀ (by positivity : (0 : ℝ) < m.factorial)).mp
            (Real.pow_div_factorial_le_exp |x| (abs_nonneg x) m)
        _ ≤ _ := by gcongr; linarith
  exact h.trans (mul_le_mul_of_nonneg_left hE (by positivity))

/-- A nonsharp uniform upper Khintchine estimate for independent fair signs. -/
theorem rademacher_upper {p : ℝ} (hp : 0 < p) {m : ℕ} (hm : p ≤ m) {n : ℕ} (a : Fin n → ℝ) :
    wordMean (fun w => |rademacherSum a w| ^ p) ≤
      (2 * ((m.factorial : ℝ) + 1) * Real.exp (1 / 2)) * energy a ^ (p / 2) := by
  by_cases ha : energy a = 0
  · have hz (i : Fin n) : a i = 0 := by
      have hsq : (a i) ^ 2 ≤ energy a :=
        Finset.single_le_sum (fun j _ => sq_nonneg (a j)) (Finset.mem_univ i)
      rw [ha] at hsq
      nlinarith
    have hzero (k : ℕ) (b : Fin k → ℝ) (hb : ∀ i, b i = 0) (w : Word k) :
        rademacherSum b w = 0 := by
      induction k with
      | zero => rfl
      | succ k ih =>
        rcases w with ⟨sgn, w⟩
        have h := ih (fun _ : Fin k => 0) (fun _ => rfl) w
        cases sgn <;> simp only [rademacherSum, Bool.true_eq_false, ↓reduceIte, hb, neg_zero, zero_add, h]
    simp [ha, hzero n a hz, hp.ne', show p / 2 ≠ 0 by linarith, wordMean_const]
  · let r := Real.sqrt (energy a)
    have hr : 0 < r := Real.sqrt_pos_of_pos (lt_of_le_of_ne (energy_nonneg a) (Ne.symm ha))
    have hr2 : r ^ 2 = energy a := Real.sq_sqrt (energy_nonneg a)
    have hrp : r ^ p = energy a ^ (p / 2) := by
      dsimp [r]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (energy_nonneg a)]
      congr 1
      ring
    have hE (t : ℝ) (ht : t = r⁻¹ ∨ t = -r⁻¹) :
        wordMean (fun w => Real.exp (t * rademacherSum a w)) ≤ Real.exp (1 / 2) := by
      have harg : t ^ 2 * energy a / 2 = 1 / 2 := by
        rw [← hr2]
        rcases ht with rfl | rfl <;> field_simp
      simpa only [harg] using wordMean_exp_rademacher a t
    let A : ℝ := (m.factorial : ℝ) + 1
    have hnorm : wordMean (fun w => |r⁻¹ * rademacherSum a w| ^ p) ≤ 2 * A * Real.exp (1 / 2) := by
      calc
        _ ≤ wordMean (fun w => A * (Real.exp (r⁻¹ * rademacherSum a w) +
              Real.exp (-(r⁻¹ * rademacherSum a w)))) :=
          wordMean_mono fun w => rpow_le_scaled_exponentials hp.le hm _
        _ ≤ _ := by
          rw [wordMean_mul, wordMean_add]
          simp only [← neg_mul]
          have h₁ := hE (r⁻¹) (Or.inl rfl)
          have h₂ := hE (-r⁻¹) (Or.inr rfl)
          have hA : 0 ≤ A := by dsimp [A]; positivity
          nlinarith only [mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hA]
    have hrescale (w : Word n) : |rademacherSum a w| ^ p =
        r ^ p * |r⁻¹ * rademacherSum a w| ^ p := by
      rw [← Real.mul_rpow hr.le (abs_nonneg _), abs_mul, abs_of_nonneg (inv_nonneg.mpr hr.le)]
      congr 1
      field_simp
    simp only [hrescale, wordMean_mul, ← hrp]
    have h := mul_le_mul_of_nonneg_left hnorm (Real.rpow_nonneg hr.le p)
    simpa only [A, mul_comm (r ^ p)] using h

#print axioms rademacher_upper

private theorem wordMean_congr {n : ℕ} {f g : Word n → ℝ} (h : ∀ w, f w = g w) :
    wordMean f = wordMean g := congrArg wordMean (funext h)

theorem wordMean_finset_sum {n : ℕ} {ι : Type*} (J : Finset ι) (f : ι → Word n → ℝ) :
    wordMean (fun w => ∑ i ∈ J, f i w) = ∑ i ∈ J, wordMean (f i) := by
  classical
  induction J using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, wordMean_const]
  | insert i S hi ih => simp only [Finset.sum_insert hi, wordMean_add, ih]

theorem wordMean_jensen {n : ℕ} {C : Set ℝ} {g : ℝ → ℝ} (hg : ConvexOn ℝ C g)
    (f : Word n → ℝ) (hf : ∀ w, f w ∈ C) :
    wordMean f ∈ C ∧ g (wordMean f) ≤ wordMean (fun w => g (f w)) := by
  induction n with
  | zero => exact ⟨hf (), le_rfl⟩
  | succ n ih =>
    let f₁ (w : Word n) := f (false, w)
    let f₂ (w : Word n) := f (true, w)
    obtain ⟨h₁, h₁'⟩ := ih f₁ (fun w => hf (false, w))
    obtain ⟨h₂, h₂'⟩ := ih f₂ (fun w => hf (true, w))
    have half_nonneg : 0 ≤ (1 / 2 : ℝ) := by norm_num
    have half_sum : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
    have hcombo : (1 / 2 : ℝ) • wordMean f₁ + (1 / 2 : ℝ) • wordMean f₂ =
        (wordMean f₁ + wordMean f₂) / 2 := by simp only [smul_eq_mul]; ring
    have hconv := hg.1 h₁ h₂ half_nonneg half_nonneg half_sum
    have hJ := hg.2 h₁ h₂ half_nonneg half_nonneg half_sum
    rw [hcombo] at hconv hJ
    refine ⟨hconv, hJ.trans ?_⟩
    change (1 / 2 : ℝ) * g (wordMean f₁) + (1 / 2 : ℝ) * g (wordMean f₂) ≤
      (wordMean (fun w => g (f₁ w)) + wordMean (fun w => g (f₂ w))) / 2
    linarith

theorem wordMean_rademacher_square {n : ℕ} (a : Fin n → ℝ) :
    wordMean (fun w => rademacherSum a w ^ 2) = energy a := by
  induction n with
  | zero => simp [wordMean, rademacherSum, energy]
  | succ n ih =>
    let a' : Fin n → ℝ := fun i => a i.succ
    let f : Word n → ℝ := rademacherSum a'
    have h₁ (u : ℝ) : (a 0 + u) ^ 2 = (a 0) ^ 2 + (2 * a 0 * u + u ^ 2) := by ring
    have h₂ (u : ℝ) : (-a 0 + u) ^ 2 = (a 0) ^ 2 + (-(2 * a 0) * u + u ^ 2) := by ring
    simp only [wordMean, rademacherSum, Bool.true_eq_false, ↓reduceIte]
    change (wordMean (fun w => (a 0 + f w) ^ 2) + wordMean (fun w => (-a 0 + f w) ^ 2)) / 2 = _
    simp only [h₁, h₂, wordMean_add, wordMean_mul, wordMean_const]
    rw [energy_succ, ← ih a']
    dsimp only [f]
    ring

/-- The lower Khintchine bound from the exact second moment and convexity. -/
theorem rademacher_lower {p : ℝ} (hp : 2 ≤ p) {n : ℕ} (a : Fin n → ℝ) :
    energy a ^ (p / 2) ≤ wordMean (fun w => |rademacherSum a w| ^ p) := by
  have h := (wordMean_jensen (convexOn_rpow (by linarith : 1 ≤ p / 2))
    (fun w => rademacherSum a w ^ 2) (fun w => mem_Ici.mpr (sq_nonneg _))).2
  rw [wordMean_rademacher_square] at h
  refine h.trans_eq (wordMean_congr fun w => ?_)
  rw [← sq_abs, ← Real.rpow_two, ← Real.rpow_mul (abs_nonneg _)]
  congr 1
  ring

#print axioms rademacher_lower

private theorem energy_eq_zero_iff {n : ℕ} (a : Fin n → ℝ) :
    energy a = 0 ↔ ∀ i, a i = 0 := by
  constructor
  · intro ha i
    have hsq : (a i) ^ 2 ≤ energy a :=
      Finset.single_le_sum (fun j _ => sq_nonneg (a j)) (Finset.mem_univ i)
    rw [ha] at hsq
    nlinarith
  · intro h
    simp [energy, h]

private theorem rademacher_eq_zero {n : ℕ} {a : Fin n → ℝ} (h : ∀ i, a i = 0) (w : Word n) :
    rademacherSum a w = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases w with ⟨sgn, w⟩
    have ht := ih (a := fun i : Fin n => a i.succ) (fun i => h i.succ) w
    have hzero : a 0 = 0 := h 0
    cases sgn <;> simp only [rademacherSum, Bool.true_eq_false, ↓reduceIte, hzero, ht, neg_zero, zero_add]

private theorem sq_rpow_half (x p : ℝ) : (x ^ 2) ^ (p / 2) = |x| ^ p := by
  rw [← sq_abs, ← Real.rpow_two, ← Real.rpow_mul (abs_nonneg _)]
  congr 1
  ring

private theorem mean_sum_sq_power_le {p K : ℝ} (hp : 2 ≤ p) (hK : 0 ≤ K)
    {n m : ℕ} (s : Fin n → ℝ) (f : Fin n → Word m → ℝ)
    (hs : ∀ i, 0 ≤ s i) (hzero : ∀ i, s i = 0 → ∀ w, f i w = 0)
    (hpow : ∀ i, wordMean (fun w => |f i w| ^ p) ≤ K * s i ^ (p / 2)) :
    wordMean (fun w => (∑ i, (f i w) ^ 2) ^ (p / 2)) ≤
      K * (∑ i, s i) ^ (p / 2) := by
  let S : ℝ := ∑ i, s i
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => hs i
  by_cases hS0 : S = 0
  · have hz (i : Fin n) : s i = 0 :=
      le_antisymm ((Finset.single_le_sum (fun j _ => hs j) (Finset.mem_univ i)).trans_eq hS0) (hs i)
    have h : ∀ i w, f i w = 0 := fun i w => hzero i (hz i) w
    simp [h, wordMean_const, show p / 2 ≠ 0 by linarith, show (∑ i, s i) = 0 from hS0]
  · let wgt (i : Fin n) := s i / S
    let value (i : Fin n) (w : Word m) := (f i w) ^ 2 / s i
    have hW : ∀ i, 0 ≤ wgt i := fun i => div_nonneg (hs i) hS
    have hV : ∀ i w, value i w ∈ Ici (0 : ℝ) :=
      fun i w => mem_Ici.mpr (div_nonneg (sq_nonneg _) (hs i))
    have hwSum : ∑ i, wgt i = 1 := by
      unfold wgt
      rw [← Finset.sum_div, div_self hS0]
    have hvalueSum (w : Word m) :
        ∑ i, wgt i * value i w = (∑ i, (f i w) ^ 2) / S := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      dsimp [wgt, value]
      by_cases hi : s i = 0
      · rw [hzero i hi w, hi]
        simp
      · field_simp
    have hJ (w : Word m) :
        ((∑ i, (f i w) ^ 2) / S) ^ (p / 2) ≤ ∑ i, wgt i * value i w ^ (p / 2) := by
      have h := (convexOn_rpow (by linarith : 1 ≤ p / 2)).map_sum_le
        (t := Finset.univ) (w := wgt) (p := fun i => value i w)
        (fun i _ => hW i) hwSum (fun i _ => hV i w)
      simp only [smul_eq_mul] at h
      rw [hvalueSum w] at h
      exact h
    have hpowV (i : Fin n) : wordMean (fun w => value i w ^ (p / 2)) ≤ K := by
      by_cases hi : s i = 0
      · simp [value, hi, wordMean_const, show p / 2 ≠ 0 by linarith, hK]
      · have hpos := Real.rpow_pos_of_pos (lt_of_le_of_ne (hs i) (Ne.symm hi)) (p / 2)
        have heq (w : Word m) : value i w ^ (p / 2) = (s i ^ (p / 2))⁻¹ * |f i w| ^ p := by
          unfold value
          rw [Real.div_rpow (sq_nonneg _) (hs i), sq_rpow_half, div_eq_inv_mul]
        simp only [heq, wordMean_mul]
        rw [← div_eq_inv_mul]
        exact (div_le_iff₀ hpos).2 (hpow i)
    have hbound :
        wordMean (fun w => ((∑ i, (f i w) ^ 2) / S) ^ (p / 2)) ≤ K := by
      refine (wordMean_mono hJ).trans ?_
      simp only [wordMean_finset_sum, wordMean_mul]
      calc
        _ ≤ ∑ i, wgt i * K := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hpowV i) (hW i)
        _ = K := by rw [← Finset.sum_mul, hwSum, one_mul]
    have heq (w : Word m) :
        ((∑ i, (f i w) ^ 2) / S) ^ (p / 2) =
          (S ^ (p / 2))⁻¹ * (∑ i, (f i w) ^ 2) ^ (p / 2) := by
      rw [Real.div_rpow (Finset.sum_nonneg fun i _ => sq_nonneg _) hS, div_eq_inv_mul]
    simp only [heq, wordMean_mul] at hbound
    rw [← div_eq_inv_mul] at hbound
    exact (div_le_iff₀ (Real.rpow_pos_of_pos (lt_of_le_of_ne hS (Ne.symm hS0)) _)).mp hbound

/-- The second moment in the inner randomization of a matrix of coefficients. -/
theorem matrix_energy_mean {n m : ℕ} (A : Fin n → Fin m → ℝ) :
    wordMean (fun u => energy (fun i => rademacherSum (A i) u)) = ∑ i, energy (A i) := by
  unfold energy at *
  rw [wordMean_finset_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact wordMean_rademacher_square (A i)

/-- Double independent randomization is bounded below by the matrix square function. -/
theorem matrix_rademacher_lower {p : ℝ} (hp : 2 ≤ p) {n m : ℕ} (A : Fin n → Fin m → ℝ) :
    (∑ i, energy (A i)) ^ (p / 2) ≤
      wordMean (fun v => wordMean (fun u =>
        |rademacherSum (fun i => rademacherSum (A i) v) u| ^ p)) := by
  have hJ := (wordMean_jensen (convexOn_rpow (by linarith : 1 ≤ p / 2))
    (fun v => energy (fun i => rademacherSum (A i) v))
    (fun v => mem_Ici.mpr (energy_nonneg _))).2
  rw [matrix_energy_mean] at hJ
  exact hJ.trans (wordMean_mono fun v => rademacher_lower hp _)

/-- Double independent randomization is bounded above by a constant times the matrix square function. -/
theorem matrix_rademacher_upper {p : ℝ} (hp : 2 ≤ p) {k : ℕ} (hk : p ≤ k)
    {n m : ℕ} (A : Fin n → Fin m → ℝ) :
    wordMean (fun v => wordMean (fun u => |rademacherSum (fun i => rademacherSum (A i) v) u| ^ p)) ≤
      (2 * ((k.factorial : ℝ) + 1) * Real.exp (1 / 2)) ^ 2 * (∑ i, energy (A i)) ^ (p / 2) := by
  let K : ℝ := 2 * ((k.factorial : ℝ) + 1) * Real.exp (1 / 2)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hp' : 0 < p := by linarith
  calc
    _ ≤ wordMean (fun v => K * energy (fun i => rademacherSum (A i) v) ^ (p / 2)) :=
      wordMean_mono fun v => rademacher_upper hp' hk _
    _ = K * wordMean (fun v => (∑ i, (rademacherSum (A i) v) ^ 2) ^ (p / 2)) := by rw [wordMean_mul]; rfl
    _ ≤ K * (K * (∑ i, energy (A i)) ^ (p / 2)) := by
      apply mul_le_mul_of_nonneg_left _ hK
      exact mean_sum_sq_power_le hp hK (fun i => energy (A i))
        (fun i => rademacherSum (A i)) (fun i => energy_nonneg (A i))
        (fun i h w => rademacher_eq_zero ((energy_eq_zero_iff (A i)).mp h) w)
        (fun i => rademacher_upper hp' hk (A i))
    _ = _ := by change _ = K ^ 2 * _; ring

#print axioms matrix_rademacher_lower
#print axioms matrix_rademacher_upper

theorem wordMean_swap {n m : ℕ} (f : Word n → Word m → ℝ) :
    wordMean (fun u => wordMean (fun v => f u v)) = wordMean (fun v => wordMean (fun u => f u v)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (wordMean (fun u : Word n => wordMean (fun v => f (false, u) v)) +
      wordMean (fun u : Word n => wordMean (fun v => f (true, u) v))) / 2 =
      wordMean (fun v => (wordMean (fun u : Word n => f (false, u) v) +
        wordMean (fun u : Word n => f (true, u) v)) / 2)
    rw [ih (fun u v => f (false, u) v), ih (fun u v => f (true, u) v)]
    simp only [div_eq_inv_mul, wordMean_mul, wordMean_add]

/-- The (i)-th independent sign sampled by a word. -/
def wordSign : {n : ℕ} → Word n → Fin n → ℝ
  | 0, _, i => Fin.elim0 i
  | _ + 1, (b, w), i => Fin.cases (if b = false then 1 else -1) (wordSign w) i

theorem wordSign_cases {n : ℕ} (u : Word n) (i : Fin n) :
    wordSign u i = 1 ∨ wordSign u i = -1 := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rcases u with ⟨b, w⟩
    refine Fin.cases ?_ (fun i => ?_) i
    · cases b <;> simp [wordSign]
    · simpa only [wordSign, Fin.cases_succ] using ih w i

theorem rademacherSum_eq_sum {n : ℕ} (a : Fin n → ℝ) (w : Word n) :
    rademacherSum a w = ∑ i, wordSign w i * a i := by
  induction n with
  | zero => simp [rademacherSum]
  | succ n ih =>
    rcases w with ⟨b, w⟩
    rw [Fin.sum_univ_succ]
    simp only [rademacherSum, wordSign, Fin.cases_zero, Fin.cases_succ, ih]
    cases b <;> simp

private theorem sign_sq {s : ℝ} (hs : s = 1 ∨ s = -1) : s ^ 2 = 1 := by
  rcases hs with rfl | rfl <;> norm_num

/-- Tensoring two one-dimensional families with uniform coefficient-sign bounds gives a
uniform coefficient-sign bound on their product family. The observations and randomizations
are uniform on finite Boolean words. All bounds are for the (p)-th power. -/
theorem tensor_signed_power_le {p CX CY : ℝ} (hp : 2 < p) (hCX : 0 ≤ CX) (hCY : 0 ≤ CY)
    {k : ℕ} (hk : p ≤ k) {nx ny mx my : ℕ}
    (H : Fin nx → Word mx → ℝ) (G : Fin ny → Word my → ℝ)
    (hH : ∀ (a s : Fin nx → ℝ), (∀ i, s i = 1 ∨ s i = -1) →
      wordMean (fun x => |∑ i, s i * a i * H i x| ^ p) ≤
        CX * wordMean (fun x => |∑ i, a i * H i x| ^ p))
    (hG : ∀ (a s : Fin ny → ℝ), (∀ j, s j = 1 ∨ s j = -1) →
      wordMean (fun y => |∑ j, s j * a j * G j y| ^ p) ≤
        CY * wordMean (fun y => |∑ j, a j * G j y| ^ p))
    (A ε : Fin nx → Fin ny → ℝ) (hε : ∀ i j, ε i j = 1 ∨ ε i j = -1) :
    wordMean (fun x => wordMean (fun y => |∑ i, ∑ j, (ε i j * A i j) * H i x * G j y| ^ p)) ≤
      (CX * CY) ^ 2 * (2 * ((k.factorial : ℝ) + 1) * Real.exp (1 / 2)) ^ 2 *
        wordMean (fun x => wordMean (fun y => |∑ i, ∑ j, A i j * H i x * G j y| ^ p)) := by
  let K : ℝ := 2 * ((k.factorial : ℝ) + 1) * Real.exp (1 / 2)
  let F (B : Fin nx → Fin ny → ℝ) (x : Word mx) (y : Word my) := ∑ i, ∑ j, B i j * H i x * G j y
  let P (B : Fin nx → Fin ny → ℝ) := wordMean (fun x => wordMean (fun y => |F B x y| ^ p))
  let row (s : Fin nx → ℝ) (B : Fin nx → Fin ny → ℝ) (i : Fin nx) (j : Fin ny) := s i * B i j
  let col (s : Fin ny → ℝ) (B : Fin nx → Fin ny → ℝ) (i : Fin nx) (j : Fin ny) := s j * B i j
  have Prow (B : Fin nx → Fin ny → ℝ) (s : Fin nx → ℝ) (hs : ∀ i, s i = 1 ∨ s i = -1) :
      P (row s B) ≤ CX * P B := by
    unfold P
    rw [wordMean_swap (fun x y => |F (row s B) x y| ^ p),
      wordMean_swap (fun x y => |F B x y| ^ p), ← wordMean_mul]
    apply wordMean_mono
    intro y
    have h₁ (x : Word mx) : F (row s B) x y = ∑ i, s i * (∑ j, B i j * G j y) * H i x := by
      unfold F row
      apply Finset.sum_congr rfl
      intro i _
      simp only [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      ring
    have h₂ (x : Word mx) : F B x y = ∑ i, (∑ j, B i j * G j y) * H i x := by
      unfold F
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      ring
    simpa only [h₁, h₂] using hH (fun i => ∑ j, B i j * G j y) s hs
  have Pcol (B : Fin nx → Fin ny → ℝ) (s : Fin ny → ℝ) (hs : ∀ j, s j = 1 ∨ s j = -1) :
      P (col s B) ≤ CY * P B := by
    unfold P
    rw [← wordMean_mul]
    apply wordMean_mono
    intro x
    have h₁ (y : Word my) : F (col s B) x y = ∑ j, s j * (∑ i, B i j * H i x) * G j y := by
      unfold F col
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      simp only [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring
    have h₂ (y : Word my) : F B x y = ∑ j, (∑ i, B i j * H i x) * G j y := by
      unfold F
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_mul]
    simpa only [h₁, h₂] using hG (fun j => ∑ i, B i j * H i x) s hs
  let Q (B : Fin nx → Fin ny → ℝ) :=
    wordMean (fun v : Word ny => wordMean (fun u : Word nx =>
      P (row (wordSign u) (col (wordSign v) B))))
  have hC : 0 ≤ CX * CY := mul_nonneg hCX hCY
  have Qupper (B : Fin nx → Fin ny → ℝ) : Q B ≤ (CX * CY) * P B := by
    unfold Q
    rw [← wordMean_const (n := ny) ((CX * CY) * P B)]
    apply wordMean_mono
    intro v
    rw [← wordMean_const (n := nx) ((CX * CY) * P B)]
    apply wordMean_mono
    intro u
    refine (Prow (col (wordSign v) B) (wordSign u) (wordSign_cases u)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (Pcol B (wordSign v) (wordSign_cases v)) hCX
  have Qlower (B : Fin nx → Fin ny → ℝ) : P B ≤ (CX * CY) * Q B := by
    unfold Q
    rw [← wordMean_mul]
    nth_rw 1 [← wordMean_const (n := ny) (P B)]
    apply wordMean_mono
    intro v
    rw [← wordMean_mul]
    nth_rw 1 [← wordMean_const (n := nx) (P B)]
    apply wordMean_mono
    intro u
    have hcol : col (wordSign v) (col (wordSign v) B) = B := by
      funext i j
      unfold col
      rw [← mul_assoc, ← pow_two, sign_sq (wordSign_cases v j), one_mul]
    have hrow : row (wordSign u) (row (wordSign u) (col (wordSign v) B)) = col (wordSign v) B := by
      funext i j
      unfold row
      rw [← mul_assoc, ← pow_two, sign_sq (wordSign_cases u i), one_mul]
    have h₁ := Pcol (col (wordSign v) B) (wordSign v) (wordSign_cases v)
    have h₂ := Prow (row (wordSign u) (col (wordSign v) B)) (wordSign u) (wordSign_cases u)
    rw [hcol] at h₁
    rw [hrow] at h₂
    rw [mul_comm CX CY, mul_assoc]
    exact h₁.trans (mul_le_mul_of_nonneg_left h₂ hCY)
  let point (B : Fin nx → Fin ny → ℝ) (x : Word mx) (y : Word my)
    (i : Fin nx) (j : Fin ny) := B i j * H i x * G j y
  let S (B : Fin nx → Fin ny → ℝ) :=
    wordMean (fun x => wordMean (fun y => (∑ i, energy (point B x y i)) ^ (p / 2)))
  have Qpoint (B : Fin nx → Fin ny → ℝ) :
      Q B = wordMean (fun x => wordMean (fun y => wordMean (fun v =>
        wordMean (fun u => |rademacherSum (fun i => rademacherSum (point B x y i) v) u| ^ p)))) := by
    have hEq (x : Word mx) (y : Word my) (u : Word nx) (v : Word ny) :
        F (row (wordSign u) (col (wordSign v) B)) x y =
          rademacherSum (fun i => rademacherSum (point B x y i) v) u := by
      simp only [F, row, col, rademacherSum_eq_sum, point, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    let R (v : Word ny) (u : Word nx) (x : Word mx) (y : Word my) :=
      |rademacherSum (fun i => rademacherSum (point B x y i) v) u| ^ p
    unfold Q P
    simp only [hEq]
    change wordMean (fun v => wordMean (fun u => wordMean (fun x => wordMean (fun y => R v u x y)))) =
      wordMean (fun x => wordMean (fun y => wordMean (fun v => wordMean (fun u => R v u x y))))
    calc
      _ = wordMean (fun v => wordMean (fun x => wordMean (fun u => wordMean (fun y => R v u x y)))) :=
        wordMean_congr fun v => wordMean_swap (fun u x => wordMean (fun y => R v u x y))
      _ = wordMean (fun v => wordMean (fun x => wordMean (fun y => wordMean (fun u => R v u x y)))) :=
        wordMean_congr fun v => wordMean_congr fun x => wordMean_swap (fun u y => R v u x y)
      _ = wordMean (fun x => wordMean (fun v => wordMean (fun y => wordMean (fun u => R v u x y)))) :=
        wordMean_swap (fun v x => wordMean (fun y => wordMean (fun u => R v u x y)))
      _ = _ := wordMean_congr fun x => wordMean_swap (fun v y => wordMean (fun u => R v u x y))
  have QS (B : Fin nx → Fin ny → ℝ) : S B ≤ Q B ∧ Q B ≤ K ^ 2 * S B := by
    rw [Qpoint]
    unfold S
    constructor
    · exact wordMean_mono fun x => wordMean_mono fun y => matrix_rademacher_lower hp.le (point B x y)
    · rw [← wordMean_mul]
      refine wordMean_mono fun x => ?_
      rw [← wordMean_mul]
      exact wordMean_mono fun y => matrix_rademacher_upper hp.le hk (point B x y)
  let AS := fun i j => ε i j * A i j
  have hS : S AS = S A := by
    unfold S
    refine wordMean_congr fun x => wordMean_congr fun y => ?_
    congr 1
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      dsimp [AS, point]
      rw [show ε i j * A i j * H i x * G j y = ε i j * (A i j * H i x * G j y) by ring,
        mul_pow, sign_sq (hε i j), one_mul]
  change P AS ≤ (CX * CY) ^ 2 * K ^ 2 * P A
  calc
    _ ≤ (CX * CY) * Q AS := Qlower AS
    _ ≤ (CX * CY) * (K ^ 2 * S AS) := mul_le_mul_of_nonneg_left (QS AS).2 hC
    _ = (CX * CY) * (K ^ 2 * S A) := by rw [hS]
    _ ≤ (CX * CY) * (K ^ 2 * Q A) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (QS A).1 (sq_nonneg _)) hC
    _ ≤ (CX * CY) * (K ^ 2 * ((CX * CY) * P A)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Qupper A) (sq_nonneg _)) hC
    _ = _ := by ring

#print axioms tensor_signed_power_le

/-- The internal nodes of the complete binary tree of depth (n). -/
def Node : ℕ → Type
  | 0 => Empty
  | n + 1 => Unit ⊕ (Node n ⊕ Node n)

instance nodeFintype : (n : ℕ) → Fintype (Node n)
  | 0 => inferInstanceAs (Fintype Empty)
  | n + 1 =>
    letI := nodeFintype n
    inferInstanceAs (Fintype (Unit ⊕ (Node n ⊕ Node n)))

/-- The unnormalized Haar wavelet at a finite dyadic node. -/
def wavelet : {n : ℕ} → Node n → Word n → ℝ
  | 0, i, _ => Empty.elim i
  | _ + 1, .inl (), (b, _) => if b = false then 1 else -1
  | _ + 1, .inr (.inl i), (b, w) => if b = false then wavelet i w else 0
  | _ + 1, .inr (.inr i), (b, w) => if b = false then 0 else wavelet i w

/-- The finite dyadic Haar system, including the constant. -/
def finiteHaar {n : ℕ} : Option (Node n) → Word n → ℝ
  | none, _ => 1
  | some i, w => wavelet i w

private def HaarData.ofArrays : {n : ℕ} → (a s : Node n → ℝ) →
    (∀ i, s i = 1 ∨ s i = -1) → HaarData n
  | 0, _, _, _ => .empty
  | _ + 1, a, s, hs => .node (a (.inl ())) (s (.inl ())) (hs (.inl ()))
      (HaarData.ofArrays (fun i => a (.inr (.inl i))) (fun i => s (.inr (.inl i))) (fun i => hs (.inr (.inl i))))
      (HaarData.ofArrays (fun i => a (.inr (.inr i))) (fun i => s (.inr (.inr i))) (fun i => hs (.inr (.inr i))))

theorem sum_wavelet_succ {n : ℕ} (a : Node (n + 1) → ℝ) (b : Bool) (w : Word n) :
    ∑ i, a i * wavelet i (b, w) =
      if b = false then
        a (.inl ()) + ∑ i, a (.inr (.inl i)) * wavelet i w
      else -a (.inl ()) + ∑ i, a (.inr (.inr i)) * wavelet i w := by
  let f (i : Unit ⊕ (Node n ⊕ Node n)) := a i * wavelet (n := n + 1) i (b, w)
  change ∑ i, f i = _
  rw [Fintype.sum_sum_type f, Fintype.sum_sum_type (fun i : Node n ⊕ Node n => f (.inr i)), Fintype.sum_unique]
  cases b <;> simp [f, wavelet]

private theorem HaarData.ofArrays_value {n : ℕ} (a s : Node n → ℝ)
    (hs : ∀ i, s i = 1 ∨ s i = -1) (w : Word n) :
    (HaarData.ofArrays a s hs).value w = ∑ i, a i * wavelet i w := by
  induction n with
  | zero =>
    have : IsEmpty (Node 0) := inferInstanceAs (IsEmpty Empty)
    rw [Fintype.sum_empty]
    rfl
  | succ n ih =>
    rcases w with ⟨b, w⟩
    rw [sum_wavelet_succ]
    cases b <;> simp only [HaarData.ofArrays, HaarData.value, Bool.true_eq_false, ↓reduceIte, ih]

private theorem HaarData.ofArrays_signedValue {n : ℕ} (a s : Node n → ℝ)
    (hs : ∀ i, s i = 1 ∨ s i = -1) (w : Word n) :
    (HaarData.ofArrays a s hs).signedValue w = ∑ i, (s i * a i) * wavelet i w := by
  induction n with
  | zero =>
    have : IsEmpty (Node 0) := inferInstanceAs (IsEmpty Empty)
    rw [Fintype.sum_empty]
    rfl
  | succ n ih =>
    rcases w with ⟨b, w⟩
    rw [sum_wavelet_succ]
    cases b <;> simp only [HaarData.ofArrays, HaarData.signedValue, Bool.true_eq_false, ↓reduceIte, ih]

/-- The coefficient-sign power inequality for the complete 1D dyadic Haar system at any depth. -/
theorem finiteHaar_signed_power_le {p : ℝ} (hp : 2 < p) {n : ℕ}
    (a s : Option (Node n) → ℝ) (hs : ∀ i, s i = 1 ∨ s i = -1) :
    wordMean (fun w => |∑ i, (s i * a i) * finiteHaar i w| ^ p) ≤
      (2 * p) ^ p * wordMean (fun w => |∑ i, a i * finiteHaar i w| ^ p) := by
  let t := HaarData.ofArrays (fun i => a (some i)) (fun i => s (some i)) (fun i => hs (some i))
  have hconst : |s none * a none| ≤ |a none| := by
    rcases hs none with h | h <;> simp [h]
  have h := t.signed_power_le hp (a none) (s none * a none) hconst
  simp only [Fintype.sum_option, finiteHaar, mul_one]
  simpa only [t, HaarData.ofArrays_signedValue, HaarData.ofArrays_value] using h

private theorem fintype_reindexed_sum {α : Type*} [Fintype α] (f : α → ℝ) :
    ∑ i, f ((Fintype.equivFin α).symm i) = ∑ i, f i :=
  Equiv.sum_comp (Fintype.equivFin α).symm f

/-- The uniform coefficient-sign power estimate for all finite-depth two-parameter dyadic
Haar polynomials. The bound depends on the exponent only. -/
theorem productHaar_signed_power_le {p : ℝ} (hp : 2 < p) {k : ℕ} (hk : p ≤ k)
    {nx ny : ℕ} (A ε : Option (Node nx) → Option (Node ny) → ℝ)
    (hε : ∀ i j, ε i j = 1 ∨ ε i j = -1) :
    wordMean (fun x => wordMean (fun y =>
      |∑ i, ∑ j, (ε i j * A i j) * finiteHaar i x * finiteHaar j y| ^ p)) ≤
      (((2 * p) ^ p) * (2 * p) ^ p) ^ 2 * (2 * ((k.factorial : ℝ) + 1) * Real.exp (1 / 2)) ^ 2 *
        wordMean (fun x => wordMean (fun y => |∑ i, ∑ j, A i j * finiteHaar i x * finiteHaar j y| ^ p)) := by
  let ex := (Fintype.equivFin (Option (Node nx))).symm
  let ey := (Fintype.equivFin (Option (Node ny))).symm
  have hC : 0 ≤ (2 * p) ^ p := by positivity
  have hOne (n : ℕ) (a s : Fin (Fintype.card (Option (Node n))) → ℝ)
      (hs : ∀ i, s i = 1 ∨ s i = -1) :
      wordMean (fun w => |∑ i, s i * a i * finiteHaar ((Fintype.equivFin _).symm i) w| ^ p) ≤
        (2 * p) ^ p * wordMean (fun w => |∑ i, a i * finiteHaar ((Fintype.equivFin _).symm i) w| ^ p) := by
    let e := Fintype.equivFin (Option (Node n))
    have h := finiteHaar_signed_power_le hp (fun i => a (e i)) (fun i => s (e i)) (fun i => hs (e i))
    have h₁ (w : Word n) :
        ∑ i, s i * a i * finiteHaar (e.symm i) w =
          ∑ i, s (e i) * a (e i) * finiteHaar i w := by
      simpa only [Equiv.apply_symm_apply, e] using
        (fintype_reindexed_sum (fun i => s (e i) * a (e i) * finiteHaar i w))
    have h₂ (w : Word n) :
        ∑ i, a i * finiteHaar (e.symm i) w =
          ∑ i, a (e i) * finiteHaar i w := by
      simpa only [Equiv.apply_symm_apply, e] using
        (fintype_reindexed_sum (fun i => a (e i) * finiteHaar i w))
    simpa only [← h₁, ← h₂] using h
  have h := tensor_signed_power_le hp hC hC hk
    (fun i => finiteHaar (ex i)) (fun j => finiteHaar (ey j)) (hOne nx) (hOne ny)
    (fun i j => A (ex i) (ey j)) (fun i j => ε (ex i) (ey j)) (fun i j => hε (ex i) (ey j))
  have hsum (B : Option (Node nx) → Option (Node ny) → ℝ) (x : Word nx) (y : Word ny) :
      ∑ i, ∑ j, B (ex i) (ey j) * finiteHaar (ex i) x * finiteHaar (ey j) y =
        ∑ i, ∑ j, B i j * finiteHaar i x * finiteHaar j y := by
    rw [Equiv.sum_comp ex (fun i => ∑ j, B i (ey j) * finiteHaar i x * finiteHaar (ey j) y)]
    apply Finset.sum_congr rfl
    intro i _
    exact Equiv.sum_comp ey (fun j => B i j * finiteHaar i x * finiteHaar j y)
  simpa only [hsum (fun i j => ε i j * A i j), hsum A] using h

#print axioms productHaar_signed_power_le

theorem wordMean_neg {n : ℕ} (f : Word n → ℝ) :
    wordMean (fun w => -f w) = -wordMean f := by
  simpa only [neg_one_mul] using wordMean_mul (-1) f

theorem wavelet_mean_zero {n : ℕ} (i : Node n) : wordMean (fun x => wavelet i x) = 0 := by
  induction n with
  | zero => exact Empty.elim i
  | succ n ih =>
    change Unit ⊕ (Node n ⊕ Node n) at i
    rcases i with ⟨⟩ | (i | i)
    · simp [wordMean, wavelet, wordMean_const]
    · simp only [wordMean, wavelet, Bool.true_eq_false, ↓reduceIte, wordMean_const, ih, add_zero, zero_div]
    · simp only [wordMean, wavelet, Bool.true_eq_false, ↓reduceIte, wordMean_const, ih, add_zero, zero_div]

theorem wavelet_orthogonal {n : ℕ} {i j : Node n} (hij : i ≠ j) :
    wordMean (fun w => wavelet i w * wavelet j w) = 0 := by
  induction n with
  | zero => exact Empty.elim i
  | succ n ih =>
    change Unit ⊕ (Node n ⊕ Node n) at i j
    rcases i with ⟨⟩ | (i | i) <;> rcases j with ⟨⟩ | (j | j)
    · exact (hij rfl).elim
    · simp [wordMean, wavelet, wordMean_const, wavelet_mean_zero]
    · simp [wordMean, wavelet, wordMean_const, wordMean_neg, wavelet_mean_zero]
    · simp [wordMean, wavelet, wordMean_const, wavelet_mean_zero]
    · have h : i ≠ j := fun he => hij (congrArg (fun t : Node n => Sum.inr (Sum.inl t)) he)
      simp [wordMean, wavelet, wordMean_const, ih h]
    · simp [wordMean, wavelet, wordMean_const]
    · simp [wordMean, wavelet, wordMean_const, wordMean_neg, wavelet_mean_zero]
    · simp [wordMean, wavelet, wordMean_const]
    · have h : i ≠ j := fun he => hij (congrArg (fun t : Node n => Sum.inr (Sum.inr t)) he)
      simp [wordMean, wavelet, wordMean_const, ih h]

theorem finiteHaar_mean {n : ℕ} (i : Option (Node n)) :
    wordMean (fun x => finiteHaar i x) = if i = none then 1 else 0 := by
  classical
  cases i <;> simp [finiteHaar, wordMean_const, wavelet_mean_zero]

theorem finiteHaar_orthogonal {n : ℕ} {i j : Option (Node n)} (hij : i ≠ j) :
    wordMean (fun x => finiteHaar i x * finiteHaar j x) = 0 := by
  rcases i with - | i <;> rcases j with - | j
  · exact (hij rfl).elim
  · simpa only [finiteHaar, one_mul] using wavelet_mean_zero j
  · simpa only [finiteHaar, mul_one] using wavelet_mean_zero i
  · have h : i ≠ j := fun he => hij (congrArg Option.some he)
    exact wavelet_orthogonal h

/-- Product basis vectors on the finite dyadic rectangle, with the constant included. -/
def tensorHaar {m n : ℕ} (i : Option (Node m) × Option (Node n)) (x : Word m) (y : Word n) : ℝ :=
  finiteHaar i.1 x * finiteHaar i.2 y

private theorem wordMean_prod_factor {m n : ℕ} (f : Word m → ℝ) (g : Word n → ℝ) :
    wordMean (fun x => wordMean (fun y => f x * g y)) = wordMean f * wordMean g := by
  calc
    _ = wordMean (fun x => f x * wordMean g) := wordMean_congr fun x => wordMean_mul (f x) g
    _ = wordMean (fun x => wordMean g * f x) := wordMean_congr fun x => mul_comm _ _
    _ = _ := by rw [wordMean_mul, mul_comm]

theorem tensorHaar_mean_zero {m n : ℕ} (i : Option (Node m) × Option (Node n))
    (hi : i ≠ (none, none)) :
    wordMean (fun x => wordMean (fun y => tensorHaar i x y)) = 0 := by
  classical
  simp only [tensorHaar, wordMean_prod_factor, finiteHaar_mean]
  rcases i with ⟨i, j⟩
  rcases i with - | i <;> rcases j with - | j <;> simp_all

theorem tensorHaar_orthogonal {m n : ℕ} {i j : Option (Node m) × Option (Node n)}
    (hij : i ≠ j) :
    wordMean (fun x => wordMean (fun y => tensorHaar i x y * tensorHaar j x y)) = 0 := by
  have hEq (x : Word m) (y : Word n) : tensorHaar i x y * tensorHaar j x y =
      (finiteHaar i.1 x * finiteHaar j.1 x) * (finiteHaar i.2 y * finiteHaar j.2 y) := by
    unfold tensorHaar
    ring
  simp only [hEq, wordMean_prod_factor]
  by_cases hx : i.1 = j.1
  · have hy : i.2 ≠ j.2 := fun he => hij (Prod.ext hx he)
    rw [finiteHaar_orthogonal hy, mul_zero]
  · rw [finiteHaar_orthogonal hx, zero_mul]

#print axioms tensorHaar_mean_zero
#print axioms tensorHaar_orthogonal

end PopovDyadic
end

end DyadicTransform

section DyadicLebesgue

open Set MeasureTheory
open scoped Interval

noncomputable section
namespace PopovDyadic

/-- The first (n) choices in binary bisection of ((0,1]). -/
def wordAt : (n : ℕ) → ℝ → Word n
  | 0, _ => ()
  | n + 1, x =>
    if x ≤ 1 / 2 then (false, wordAt n (2 * x))
    else (true, wordAt n (2 * x - 1))

theorem wordAt_left (n : ℕ) {x : ℝ} (hx : x ≤ 1 / 2) :
    wordAt (n + 1) x = (false, wordAt n (2 * x)) := by
  show (if x ≤ 1 / 2 then (false, wordAt n (2 * x)) else (true, wordAt n (2 * x - 1))) = _
  exact ite_eq_left hx

theorem wordAt_right (n : ℕ) {x : ℝ} (hx : ¬x ≤ 1 / 2) :
    wordAt (n + 1) x = (true, wordAt n (2 * x - 1)) := by
  show (if x ≤ 1 / 2 then (false, wordAt n (2 * x)) else (true, wordAt n (2 * x - 1))) = _
  exact ite_eq_right hx

theorem measurable_eval_word {n : ℕ} (f : Word n → ℝ) :
    Measurable (fun x : ℝ => f (wordAt n x)) := by
  classical
  induction n with
  | zero => simpa only [wordAt] using (measurable_const (a := f ()))
  | succ n ih =>
    have hL : Measurable (fun x : ℝ => f (false, wordAt n (2 * x))) :=
      (ih (fun w => f (false, w))).comp (by fun_prop)
    have hR : Measurable (fun x : ℝ => f (true, wordAt n (2 * x - 1))) :=
      (ih (fun w => f (true, w))).comp (by fun_prop)
    have hPiece : Measurable (fun x : ℝ => if x ≤ 1 / 2 then f (false, wordAt n (2 * x))
        else f (true, wordAt n (2 * x - 1))) :=
      Measurable.ite (measurableSet_Iic (a := (1 / 2 : ℝ))) hL hR
    convert hPiece using 1
    funext x
    split
    · rename_i hx
      exact congrArg f (wordAt_left n hx)
    · rename_i hx
      exact congrArg f (wordAt_right n hx)

private theorem word_bound {n : ℕ} (f : Word n → ℝ) : ∃ M : ℝ, ∀ w, |f w| ≤ M := by
  induction n with
  | zero =>
    refine ⟨|f ()|, ?_⟩
    intro w
    cases w
    exact le_rfl
  | succ n ih =>
    obtain ⟨L, hL⟩ := ih (fun w => f (false, w))
    obtain ⟨R, hR⟩ := ih (fun w => f (true, w))
    refine ⟨max L R, ?_⟩
    rintro ⟨b, w⟩
    cases b
    · exact (hL w).trans (le_max_left _ _)
    · exact (hR w).trans (le_max_right _ _)

private theorem intervalIntegrable_eval_word {n : ℕ} (f : Word n → ℝ)
    {a b : ℝ} (hab : a ≤ b) : IntervalIntegrable (fun x => f (wordAt n x)) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  obtain ⟨M, hM⟩ := word_bound f
  exact Integrable.of_bound (measurable_eval_word f).aestronglyMeasurable M
    (Filter.Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hM (wordAt n x))

theorem intervalIntegral_eval_word {n : ℕ} (f : Word n → ℝ) :
    (∫ x in (0 : ℝ)..1, f (wordAt n x)) = wordMean f := by
  induction n with
  | zero => simp [wordAt, wordMean]
  | succ n ih =>
    let fL (w : Word n) := f (false, w)
    let fR (w : Word n) := f (true, w)
    have h01 : (0 : ℝ) ≤ 1 / 2 := by norm_num
    have h12 : (1 / 2 : ℝ) ≤ 1 := by norm_num
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_eval_word f h01) (intervalIntegrable_eval_word f h12)]
    have hL : (∫ x in (0 : ℝ)..1 / 2, f (wordAt (n + 1) x)) =
        ∫ x in (0 : ℝ)..1 / 2, fL (wordAt n (2 * x)) := by
      simp only [intervalIntegral.integral_of_le h01]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro x hx
      exact congrArg f (wordAt_left n hx.2)
    have hR : (∫ x in (1 / 2 : ℝ)..1, f (wordAt (n + 1) x)) =
        ∫ x in (1 / 2 : ℝ)..1, fR (wordAt n (2 * x - 1)) := by
      simp only [intervalIntegral.integral_of_le h12]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro x hx
      exact congrArg f (wordAt_right n (not_le.mpr hx.1))
    rw [hL, hR]
    simp only [sub_eq_add_neg]
    rw [intervalIntegral.integral_comp_mul_left (fun t => fL (wordAt n t)) (by norm_num : (2 : ℝ) ≠ 0),
      intervalIntegral.integral_comp_mul_add (fun t => fR (wordAt n t)) (by norm_num : (2 : ℝ) ≠ 0) (-1)]
    norm_num [smul_eq_mul]
    rw [ih fL, ih fR]
    change (1 / 2 : ℝ) * wordMean fL + 1 / 2 * wordMean fR = (wordMean fL + wordMean fR) / 2
    ring

/-- Borel Lebesgue measure on the unit interval, viewed as a measure on the real line. -/
def unitVolume : Measure ℝ := volume.restrict (Icc 0 1)

instance : IsProbabilityMeasure unitVolume where
  measure_univ := by simp [unitVolume, Real.volume_Icc]

theorem integral_eval_word {n : ℕ} (f : Word n → ℝ) :
    (∫ x, f (wordAt n x) ∂unitVolume) = wordMean f := by
  rw [unitVolume, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  exact intervalIntegral_eval_word f

/-- The concrete finite dyadic Haar functions on the unit interval. -/
def lebesgueHaar {n : ℕ} (i : Option (Node n)) (x : ℝ) : ℝ :=
  finiteHaar i (wordAt n x)

/-- The exact correspondence between finite dyadic averages and the square's Lebesgue integral
for bounded dyadic-rectangle step functions. -/
theorem integral_eval_word_prod {m n : ℕ} (f : Word m → Word n → ℝ)
    (hf : Measurable (fun xy : ℝ × ℝ => f (wordAt m xy.1) (wordAt n xy.2)))
    {M : ℝ} (hM : ∀ u v, |f u v| ≤ M) :
    (∫ xy, f (wordAt m xy.1) (wordAt n xy.2) ∂unitVolume.prod unitVolume) =
      wordMean (fun u => wordMean (fun v => f u v)) := by
  have hInt : Integrable (fun xy : ℝ × ℝ => f (wordAt m xy.1) (wordAt n xy.2))
      (unitVolume.prod unitVolume) :=
    Integrable.of_bound hf.aestronglyMeasurable M (Filter.Eventually.of_forall fun xy => by
      simpa only [Real.norm_eq_abs] using hM (wordAt m xy.1) (wordAt n xy.2))
  rw [integral_prod _ hInt]
  simp_rw [integral_eval_word]
  exact integral_eval_word (fun u => wordMean (fun v => f u v))

#print axioms intervalIntegral_eval_word
#print axioms integral_eval_word_prod

theorem word_prod_bound {m n : ℕ} (f : Word m → Word n → ℝ) :
    ∃ M : ℝ, ∀ u v, |f u v| ≤ M := by
  classical
  choose M hM using fun u => word_bound (f u)
  obtain ⟨K, hK⟩ := word_bound M
  exact ⟨K, fun u v => (hM u v).trans ((le_abs_self _).trans (hK u))⟩

theorem measurable_eval_word_prod {m n : ℕ} (f : Word m → Word n → ℝ) :
    Measurable (fun xy : ℝ × ℝ => f (wordAt m xy.1) (wordAt n xy.2)) := by
  classical
  induction m with
  | zero =>
    change Measurable ((fun x : ℝ => f () (wordAt n x)) ∘ Prod.snd)
    exact (measurable_eval_word (f ())).comp measurable_snd
  | succ m ih =>
    have hMapL : Measurable (fun xy : ℝ × ℝ => (2 * xy.1, xy.2)) := by fun_prop
    have hMapR : Measurable (fun xy : ℝ × ℝ => (2 * xy.1 - 1, xy.2)) := by fun_prop
    have hL := (ih (fun u v => f (false, u) v)).comp hMapL
    have hR := (ih (fun u v => f (true, u) v)).comp hMapR
    have hs : MeasurableSet {xy : ℝ × ℝ | xy.1 ≤ 1 / 2} :=
      measurable_fst (measurableSet_Iic (a := (1 / 2 : ℝ)))
    have hPiece : Measurable (fun xy : ℝ × ℝ => if xy.1 ≤ 1 / 2 then
        f (false, wordAt m (2 * xy.1)) (wordAt n xy.2) else
        f (true, wordAt m (2 * xy.1 - 1)) (wordAt n xy.2)) := Measurable.ite hs hL hR
    convert hPiece using 1
    funext xy
    split
    · rename_i hx
      exact congrArg (fun u => f u (wordAt n xy.2)) (wordAt_left m hx)
    · rename_i hx
      exact congrArg (fun u => f u (wordAt n xy.2)) (wordAt_right m hx)

theorem integral_eval_words {m n : ℕ} (f : Word m → Word n → ℝ) :
    (∫ xy, f (wordAt m xy.1) (wordAt n xy.2) ∂unitVolume.prod unitVolume) =
      wordMean (fun u => wordMean (fun v => f u v)) := by
  obtain ⟨M, hM⟩ := word_prod_bound f
  exact integral_eval_word_prod f (measurable_eval_word_prod f) hM

/-- The uniform sign-power estimate for the ordinary finite dyadic tensor Haar polynomials
on the square with product Lebesgue probability measure. -/
theorem lebesgue_productHaar_signed_power_le {p : ℝ} (hp : 2 < p) {k : ℕ} (hk : p ≤ k)
    {m n : ℕ} (A ε : Option (Node m) → Option (Node n) → ℝ)
    (hε : ∀ i j, ε i j = 1 ∨ ε i j = -1) :
    (∫ xy : ℝ × ℝ, |∑ i, ∑ j, (ε i j * A i j) * lebesgueHaar i xy.1 * lebesgueHaar j xy.2| ^ p
      ∂unitVolume.prod unitVolume) ≤
      (((2 * p) ^ p) * (2 * p) ^ p) ^ 2 * (2 * ((k.factorial : ℝ) + 1) * Real.exp (1 / 2)) ^ 2 *
      (∫ xy : ℝ × ℝ, |∑ i, ∑ j, A i j * lebesgueHaar i xy.1 * lebesgueHaar j xy.2| ^ p
        ∂unitVolume.prod unitVolume) := by
  simp only [lebesgueHaar]
  rw [integral_eval_words (fun x y => |∑ i, ∑ j, (ε i j * A i j) * finiteHaar i x * finiteHaar j y| ^ p),
    integral_eval_words (fun x y => |∑ i, ∑ j, A i j * finiteHaar i x * finiteHaar j y| ^ p)]
  exact productHaar_signed_power_le hp hk A ε hε

#print axioms lebesgue_productHaar_signed_power_le

end PopovDyadic
end

end DyadicLebesgue

section DyadicExact

open MeasureTheory
noncomputable section
namespace PopovDyadic

abbrev PairIndex (m n : ℕ) := Option (Node m) × Option (Node n)

def rectMean {m n : ℕ} (f : Word m → Word n → ℝ) : ℝ :=
  wordMean (fun x => wordMean (f x))

theorem rectMean_sum {m n : ℕ} {ι : Type*} (J : Finset ι) (f : ι → Word m → Word n → ℝ) :
    rectMean (fun x y => ∑ i ∈ J, f i x y) = ∑ i ∈ J, rectMean (f i) := by
  simp only [rectMean, wordMean_finset_sum]

theorem rectMean_const_mul {m n : ℕ} (c : ℝ) (f : Word m → Word n → ℝ) :
    rectMean (fun x y => c * f x y) = c * rectMean f := by
  simp only [rectMean, wordMean_mul]

/-- A finite dyadic tensor Haar expansion on the dyadic leaves. -/
def polynomial {m n : ℕ} (A : PairIndex m n → ℝ) (x : Word m) (y : Word n) : ℝ :=
  ∑ i, A i * tensorHaar i x y

theorem polynomial_mean_zero {m n : ℕ} (A : PairIndex m n → ℝ) (hA : A (none, none) = 0) :
    rectMean (polynomial A) = 0 := by
  classical
  unfold polynomial
  rw [rectMean_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [rectMean_const_mul]
  by_cases hi : i = (none, none)
  · rw [hi, hA, zero_mul]
  · rw [show rectMean (tensorHaar i) = 0 from tensorHaar_mean_zero i hi, mul_zero]

theorem polynomial_rect_second_moment {m n : ℕ} (A : PairIndex m n → ℝ) :
    rectMean (fun x y => polynomial A x y ^ 2) =
      ∑ i, (A i) ^ 2 * rectMean (fun x y => tensorHaar i x y ^ 2) := by
  classical
  have hprod (i j : PairIndex m n) (x : Word m) (y : Word n) :
      (A i * tensorHaar i x y) * (A j * tensorHaar j x y) =
        (A i * A j) * (tensorHaar i x y * tensorHaar j x y) := by ring
  simp only [polynomial, pow_two, Finset.sum_mul, Finset.mul_sum, hprod, rectMean_sum, rectMean_const_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · intro j _ hij
    rw [show rectMean (fun x y => tensorHaar j x y * tensorHaar i x y) = 0 from
      tensorHaar_orthogonal hij, mul_zero]
  · simp

/-- A finite dyadic tensor Haar expansion on the Lebesgue square. -/
def lebesguePolynomial {m n : ℕ} (A : PairIndex m n → ℝ) (xy : ℝ × ℝ) : ℝ :=
  polynomial A (wordAt m xy.1) (wordAt n xy.2)

theorem lebesguePolynomial_mean_zero {m n : ℕ} (A : PairIndex m n → ℝ) (hA : A (none, none) = 0) :
    (∫ xy, lebesguePolynomial A xy ∂unitVolume.prod unitVolume) = 0 := by
  unfold lebesguePolynomial
  rw [integral_eval_words]
  exact polynomial_mean_zero A hA

theorem lebesguePolynomial_variance_sign {m n : ℕ}
    (A ε : PairIndex m n → ℝ) (hε : ∀ i, ε i = 1 ∨ ε i = -1) :
    (∫ xy, (lebesguePolynomial (fun i => ε i * A i) xy) ^ 2 ∂unitVolume.prod unitVolume) =
      ∫ xy, (lebesguePolynomial A xy) ^ 2 ∂unitVolume.prod unitVolume := by
  simp only [lebesguePolynomial]
  rw [integral_eval_words (fun x y => polynomial (fun i => ε i * A i) x y ^ 2),
    integral_eval_words (fun x y => polynomial A x y ^ 2)]
  change rectMean _ = rectMean _
  rw [polynomial_rect_second_moment, polynomial_rect_second_moment]
  apply Finset.sum_congr rfl
  intro i _
  rcases hε i with h | h <;> simp [h]

private theorem lebesguePolynomial_power_sign {p : ℝ} (hp : 2 < p) {k : ℕ} (hk : p ≤ k)
    {m n : ℕ} (A ε : PairIndex m n → ℝ) (hε : ∀ i, ε i = 1 ∨ ε i = -1) :
    (∫ xy, |lebesguePolynomial (fun i => ε i * A i) xy| ^ p ∂unitVolume.prod unitVolume) ≤
      (((2 * p) ^ p) * (2 * p) ^ p) ^ 2 * (2 * ((k.factorial : ℝ) + 1) * Real.exp (1 / 2)) ^ 2 *
      (∫ xy, |lebesguePolynomial A xy| ^ p ∂unitVolume.prod unitVolume) := by
  have h := lebesgue_productHaar_signed_power_le hp hk (fun i j => A (i, j)) (fun i j => ε (i, j))
    (fun i j => hε (i, j))
  simpa only [lebesguePolynomial, polynomial, tensorHaar, lebesgueHaar, Fintype.sum_prod_type, mul_assoc] using h

/-- For each (p>2), one scale works simultaneously for all finite dyadic tensor Haar
polynomials and all signs on both cells, including the four possible mean-plane signs. -/
theorem exact_finite_lebesgueHaar_sign_bound {p τ : ℝ} (hp : 2 < p) (hτ : 0 < τ) :
    ∃ s : ℝ, 0 < s ∧ s ≤ τ ∧
      ∀ (sign : EqualSigns.MeanSign) (a : Fin 2 → ℝ) (m n : ℕ)
        (A ε : Fin 2 → PairIndex m n → ℝ)
        (_ : ∀ i j, ε i j = 1 ∨ ε i j = -1) (_ : ∀ i, A i (none, none) = 0),
      (∑ i, ∫ xy,
        |EqualSigns.normalizedSign s sign a i + s * lebesguePolynomial (fun j => ε i j * A i j) xy| ^ p
          ∂unitVolume.prod unitVolume) ≤
      ∑ i, ∫ xy, |a i + lebesguePolynomial (A i) xy| ^ p ∂unitVolume.prod unitVolume := by
  obtain ⟨k, hk⟩ := exists_nat_ge p
  let C := (((2 * p) ^ p) * (2 * p) ^ p) ^ 2 * (2 * ((k.factorial : ℝ) + 1) * Real.exp (1 / 2)) ^ 2
  let K := C ^ (1 / p)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hK : 0 ≤ K := Real.rpow_nonneg hC _
  have hKC : K ^ p = C := by
    dsimp only [K]
    rw [← Real.rpow_mul hC, show 1 / p * p = 1 by field_simp [show p ≠ 0 by linarith],
      Real.rpow_one]
  obtain ⟨s, hs, hsτ, _, hMain⟩ := EqualSigns.sign_integral_bound (unitVolume.prod unitVolume) hp hK hτ
  refine ⟨s, hs, hsτ, fun sign a m n A ε hε hA => ?_⟩
  let B (i : Fin 2) : PairIndex m n → ℝ := fun j => ε i j * A i j
  have hB (i : Fin 2) : B i (none, none) = 0 := by simp [B, hA i]
  have hM (D : PairIndex m n → ℝ) : Measurable (lebesguePolynomial D) :=
    measurable_eval_word_prod (polynomial D)
  have hL (D : PairIndex m n → ℝ) : ∃ M, ∀ xy, |lebesguePolynomial D xy| ≤ M := by
    obtain ⟨M, hM⟩ := word_prod_bound (polynomial D)
    exact ⟨M, fun xy => hM (wordAt m xy.1) (wordAt n xy.2)⟩
  apply hMain sign a (fun i => lebesguePolynomial (A i)) (fun i => lebesguePolynomial (B i))
    (fun i => hM (A i)) (fun i => hM (B i)) (fun i => hL (A i)) (fun i => hL (B i))
    (fun i => lebesguePolynomial_mean_zero (A i) (hA i))
    (fun i => lebesguePolynomial_mean_zero (B i) (hB i))
    (fun i => lebesguePolynomial_variance_sign (A i) (ε i) (hε i))
  intro i
  rw [hKC]
  exact lebesguePolynomial_power_sign hp hk (A i) (ε i) (hε i)

/-- The normalized bound is attained by a nonzero antisymmetric mean pair.
The witnessing functions depend only on the first coordinate. -/
theorem exact_finite_lebesgueHaar_sign_attains (s p : ℝ) :
    let a : Fin 2 → ℝ := fun i => if i = 0 then 1 else -1
    (∑ i, ∫ _ : ℝ × ℝ, |EqualSigns.normalizedSign s .stretch a i| ^ p
      ∂unitVolume.prod unitVolume) =
      ∑ i, ∫ _ : ℝ × ℝ, |a i| ^ p ∂unitVolume.prod unitVolume := by
  dsimp only
  simp only [integral_const, probReal_univ, one_smul]
  exact EqualSigns.antisymmetric_sign_attains s p 1

#print axioms exact_finite_lebesgueHaar_sign_attains

#print axioms exact_finite_lebesgueHaar_sign_bound

end PopovDyadic
end

end DyadicExact

section BasisCompletion

open Filter Set
open scoped Topology

noncomputable section
namespace PopovCompletion

variable {I X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Boolean coefficient signs. -/
def sign (b : Bool) : ℝ := if b then 1 else -1

def e (v : I → X) : (I →₀ ℝ) →ₗ[ℝ] X := Finsupp.linearCombination ℝ v

private def projection (v : I → X) (S : Finset I) [DecidableEq I] :
    (I →₀ ℝ) →ₗ[ℝ] X :=
  ∑ i ∈ S, (Finsupp.lapply i).smulRight (v i)

private theorem projection_apply (v : I → X) (S : Finset I) [DecidableEq I] (a : I →₀ ℝ) :
    projection v S a = ∑ i ∈ S, a i • v i := by
  simp [projection, LinearMap.sum_apply]

def signed (v : I → X) (σ : I → Bool) : (I →₀ ℝ) →ₗ[ℝ] X :=
  e (fun i => sign (σ i) • v i)

private theorem projection_eq_average (v : I → X) (S : Finset I) [DecidableEq I] (a : I →₀ ℝ) :
    projection v S a = (1 / 2 : ℝ) • (e v a + signed v (fun i => decide (i ∈ S)) a) := by
  have h : projection v S = (1 / 2 : ℝ) • (e v + signed v (fun i => decide (i ∈ S))) := by
    ext i
    change projection v S (Finsupp.single i 1) =
      (1 / 2 : ℝ) • (e v (Finsupp.single i 1) + signed v (fun j => decide (j ∈ S)) (Finsupp.single i 1))
    simp only [projection_apply, Finsupp.single_apply, e, signed, Finsupp.linearCombination_single]
    by_cases hi : i ∈ S
    · rw [Finset.sum_eq_single i]
      · simp only [ite_true, hi, decide_true, sign, one_smul]
        rw [← two_smul ℝ (v i), smul_smul]
        norm_num
      · intro j _ hj
        simp [Ne.symm hj]
      · exact fun h => (h hi).elim
    · have hz : ∑ j ∈ S, (if i = j then (1 : ℝ) else 0) • v j = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        have hij : i ≠ j := fun h => hi (h.symm ▸ hj)
        simp [hij]
      rw [hz]
      simp [hi, sign]
  exact congrArg (fun f : (I →₀ ℝ) →ₗ[ℝ] X => f a) h

private theorem projection_norm_le (v : I → X) {K : ℝ} (hK : 1 ≤ K)
    (hSign : ∀ σ a, ‖signed v σ a‖ ≤ K * ‖e v a‖)
    (S : Finset I) [DecidableEq I] (a : I →₀ ℝ) :
    ‖projection v S a‖ ≤ K * ‖e v a‖ := by
  rw [projection_eq_average, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hSum := norm_add_le (e v a) (signed v (fun i => decide (i ∈ S)) a)
  have hSign := hSign (fun i => decide (i ∈ S)) a
  have hK' := mul_le_mul_of_nonneg_right hK (norm_nonneg (e v a))
  nlinarith

private theorem projection_singleton (v : I → X) (i : I) [DecidableEq I] (a : I →₀ ℝ) :
    projection v {i} a = a i • v i := by
  simp [projection_apply]

private theorem projection_eq_self_of_support (v : I → X) [DecidableEq I]
    (S : Finset I) (a : I →₀ ℝ) (h : a.support ⊆ S) : projection v S a = e v a := by
  rw [projection_apply, e, Finsupp.linearCombination_apply, Finsupp.sum]
  exact (Finset.sum_subset h (fun i _ hi => by simp [Finsupp.notMem_support_iff.mp hi])).symm

variable [CompleteSpace X]

/-- Dense span, nonzero vectors, and a uniform finite coefficient sign bound yield
an unconditional Schauder basis. The exact bound persists for its sign operators. -/
theorem complete_sign_basis (v : I → X) {K : ℝ} (hK : 1 ≤ K)
    (hne : ∀ i, v i ≠ 0) (hDense : DenseRange (e v))
    (hSign : ∀ σ a, ‖signed v σ a‖ ≤ K * ‖e v a‖) :
    ∃ b : UnconditionalSchauderBasis I ℝ X, b.basis = v ∧
      ∃ S : (I → Bool) → X →L[ℝ] X,
        (∀ σ i, S σ (v i) = sign (σ i) • v i) ∧
        (∀ σ x, ‖S σ x‖ ≤ K * ‖x‖) := by
  classical
  let d (i : I) : X →L[ℝ] ℝ := (Finsupp.lapply i).extendOfNorm (e v)
  let Q (A : Finset I) : X →L[ℝ] X := (projection v A).extendOfNorm (e v)
  have hAd (i : I) (a : I →₀ ℝ) : ‖Finsupp.lapply (R := ℝ) i a‖ ≤ (K / ‖v i‖) * ‖e v a‖ := by
    have hh := projection_norm_le v hK hSign {i} a
    rw [projection_singleton, norm_smul] at hh
    have hpos := norm_pos_iff.mpr (hne i)
    change ‖a i‖ ≤ _
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ hpos).2 hh
  have hd (i : I) (a : I →₀ ℝ) : d i (e v a) = a i :=
    LinearMap.extendOfNorm_eq hDense ⟨K / ‖v i‖, hAd i⟩ a
  have hQ (A : Finset I) (a : I →₀ ℝ) : Q A (e v a) = projection v A a :=
    LinearMap.extendOfNorm_eq hDense ⟨K, projection_norm_le v hK hSign A⟩ a
  have hQnorm (A : Finset I) (x : X) : ‖Q A x‖ ≤ K * ‖x‖ :=
    LinearMap.norm_extendOfNorm_apply_le hDense K (projection_norm_le v hK hSign A) x
  have hQsum (A : Finset I) (x : X) : Q A x = ∑ i ∈ A, d i x • v i := by
    refine hDense.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) (fun a => ?_)
    simp only [hQ, hd, projection_apply]
  have hExpansion (x : X) : HasSum (fun i => d i x • v i) x (SummationFilter.unconditional I) := by
    change Tendsto (fun A : Finset I => ∑ i ∈ A, d i x • v i) atTop (𝓝 x)
    simp_rw [← hQsum]
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hKp : 0 < K + 1 := by linarith
    obtain ⟨a, ha⟩ := Metric.denseRange_iff.mp hDense x (ε / (K + 1)) (div_pos hε hKp)
    filter_upwards [eventually_finset_atTop_subset a.support] with A hA
    have hqa : Q A (e v a) = e v a := (hQ A a).trans (projection_eq_self_of_support v A a hA)
    have hDist : dist x (e v a) < ε / (K + 1) := by simpa [dist_comm] using ha
    rw [dist_eq_norm] at hDist ⊢
    have hn := hQnorm A (x - e v a)
    rw [map_sub, hqa] at hn
    calc
      _ ≤ ‖Q A x - e v a‖ + ‖e v a - x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ K * ‖x - e v a‖ + ‖x - e v a‖ := by rw [norm_sub_rev (e v a) x]; gcongr
      _ = ‖x - e v a‖ * (K + 1) := by ring
      _ < ε := (lt_div_iff₀ hKp).mp hDist
  let b : UnconditionalSchauderBasis I ℝ X := {
    basis := v
    coord := d
    ortho := fun i j => by
      have hh := hd i (Finsupp.single j 1)
      simpa [e, Finsupp.single_apply, Pi.single_apply, eq_comm] using hh
    expansion := hExpansion }
  let S (σ : I → Bool) : X →L[ℝ] X := (signed v σ).extendOfNorm (e v)
  refine ⟨b, rfl, S, ?_, ?_⟩
  · intro σ i
    have hh := LinearMap.extendOfNorm_eq hDense ⟨K, hSign σ⟩ (Finsupp.single i 1)
    simpa [e, signed, S] using hh
  · intro σ x
    exact LinearMap.norm_extendOfNorm_apply_le hDense K (hSign σ) x

#print axioms complete_sign_basis

end PopovCompletion
end

end BasisCompletion

section DyadicRepresentation

open Set MeasureTheory

noncomputable section
namespace PopovDyadic

/-- A representative of each dyadic cell, at its midpoint. -/
def wordMidpoint : {n : ℕ} → Word n → ℝ
  | 0, _ => 1 / 2
  | _ + 1, (b, w) =>
    if b = false then wordMidpoint w / 2 else (wordMidpoint w + 1) / 2

theorem wordMidpoint_mem {n : ℕ} (w : Word n) : wordMidpoint w ∈ Icc (0 : ℝ) 1 := by
  induction n with
  | zero => change (1 / 2 : ℝ) ∈ Icc 0 1; constructor <;> norm_num
  | succ n ih =>
    rcases w with ⟨b, w⟩
    have h := ih w
    cases b <;> simp only [wordMidpoint, Bool.true_eq_false, ↓reduceIte]
       <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩

theorem wordAt_midpoint_error (n : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |x - wordMidpoint (wordAt n x)| ≤ (1 / 2 : ℝ) ^ n := by
  induction n generalizing x with
  | zero =>
    change |x - 1 / 2| ≤ (1 / 2 : ℝ) ^ 0
    rw [pow_zero, abs_le]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  | succ n ih =>
    by_cases h : x ≤ 1 / 2
    · rw [wordAt_left n h]
      simp only [wordMidpoint, ↓reduceIte, pow_succ]
      have h' := ih (x := 2 * x) ⟨by linarith [hx.1], by linarith⟩
      rw [abs_le] at h' ⊢
      constructor <;> linarith [h'.1, h'.2]
    · rw [wordAt_right n h]
      simp only [wordMidpoint, Bool.true_eq_false, ↓reduceIte, pow_succ]
      have h' := ih (x := 2 * x - 1) ⟨by linarith, by linarith [hx.2]⟩
      rw [abs_le] at h' ⊢
      constructor <;> linarith [h'.1, h'.2]

/-- The dyadic path represented by each internal node. -/
def nodePath : {n : ℕ} → Node n → List Bool
  | 0, i => Empty.elim i
  | _ + 1, .inl () => []
  | _ + 1, .inr (.inl i) => false :: nodePath i
  | _ + 1, .inr (.inr i) => true :: nodePath i

theorem nodePath_length {n : ℕ} (i : Node n) : (nodePath i).length < n := by
  induction n with
  | zero => exact Empty.elim i
  | succ n ih =>
    change Unit ⊕ (Node n ⊕ Node n) at i
    rcases i with ⟨⟩ | (i | i)
    · simp [nodePath]
    · exact Nat.succ_lt_succ (ih i)
    · exact Nat.succ_lt_succ (ih i)

theorem nodePath_injective (n : ℕ) : Function.Injective (@nodePath n) := by
  induction n with
  | zero => intro i; exact Empty.elim i
  | succ n ih =>
    intro i j h
    change Unit ⊕ (Node n ⊕ Node n) at i j
    rcases i with ⟨⟩ | (i | i) <;> rcases j with ⟨⟩ | (j | j)
    all_goals simp [nodePath] at h
    · rfl
    · exact congrArg (fun t : Node n => Sum.inr (Sum.inl t)) (ih h)
    · exact congrArg (fun t : Node n => Sum.inr (Sum.inr t)) (ih h)

theorem nodePath_surjective_short {n : ℕ} {path : List Bool} (h : path.length < n) :
    ∃ i : Node n, nodePath i = path := by
  induction n generalizing path with
  | zero => omega
  | succ n ih =>
    rcases path with _ | ⟨b, path⟩
    · exact ⟨Sum.inl (), rfl⟩
    · obtain ⟨i, hi⟩ := ih (by simpa using h : path.length < n)
      cases b
      · exact ⟨Sum.inr (Sum.inl i), by simp [nodePath, hi]⟩
      · exact ⟨Sum.inr (Sum.inr i), by simp [nodePath, hi]⟩

/-- A fixed Haar function for each dyadic path, with no depth parameter. -/
def globalWavelet : List Bool → ℝ → ℝ
  | [], x => if x ≤ 1 / 2 then 1 else -1
  | false :: path, x => if x ≤ 1 / 2 then globalWavelet path (2 * x) else 0
  | true :: path, x => if x ≤ 1 / 2 then 0 else globalWavelet path (2 * x - 1)

def globalHaar : Option (List Bool) → ℝ → ℝ
  | none, _ => 1
  | some path, x => globalWavelet path x

theorem wavelet_wordAt_eq_global {n : ℕ} (i : Node n) (x : ℝ) :
    wavelet i (wordAt n x) = globalWavelet (nodePath i) x := by
  induction n generalizing x with
  | zero => exact Empty.elim i
  | succ n ih =>
    change Unit ⊕ (Node n ⊕ Node n) at i
    by_cases h : x ≤ 1 / 2
    · rw [wordAt_left n h]
      rcases i with ⟨⟩ | (i | i) <;> simp only [wavelet, nodePath, globalWavelet, ↓reduceIte, ite_eq_left h, ih]
    · rw [wordAt_right n h]
      rcases i with ⟨⟩ | (i | i) <;> simp only [wavelet, nodePath, globalWavelet, Bool.true_eq_false,
        ↓reduceIte, ite_eq_right h, ih]

theorem lebesgueHaar_eq_global {n : ℕ} (i : Option (Node n)) (x : ℝ) :
    lebesgueHaar i x = globalHaar (i.map nodePath) x := by
  rcases i with _ | i
  · rfl
  · exact wavelet_wordAt_eq_global i x

theorem measurable_globalHaar (i : Option (List Bool)) : Measurable (globalHaar i) := by
  rcases i with _ | path
  · exact measurable_const
  · obtain ⟨j, hj⟩ := nodePath_surjective_short (Nat.lt_succ_self path.length)
    have heq (x : ℝ) : globalHaar (some path) x = lebesgueHaar (some j) x := by
      rw [lebesgueHaar_eq_global]
      simp only [Option.map_some, hj]
    have hh : Measurable (fun x => lebesgueHaar (some j) x) := measurable_eval_word (finiteHaar (some j))
    rwa [show globalHaar (some path) = fun x => lebesgueHaar (some j) x from funext heq]

theorem globalHaar_bound (i : Option (List Bool)) (x : ℝ) : |globalHaar i x| ≤ 1 := by
  rcases i with _ | path
  · norm_num [globalHaar]
  · change |globalWavelet path x| ≤ 1
    induction path generalizing x with
    | nil => simp only [globalWavelet]; split <;> norm_num
    | cons b path ih =>
      cases b <;> simp only [globalWavelet] <;> split <;> first | exact ih _ | norm_num

theorem exists_finiteHaar_expansion {n : ℕ} (f : Word n → ℝ) :
    ∃ A : Option (Node n) → ℝ, ∀ w, (∑ i, A i * finiteHaar i w) = f w := by
  classical
  induction n with
  | zero =>
    have : IsEmpty (Node 0) := inferInstanceAs (IsEmpty Empty)
    refine ⟨fun _ => f (), fun w => ?_⟩
    cases w
    rw [Fintype.sum_option, Fintype.sum_empty]
    simp only [finiteHaar, mul_one, add_zero]
  | succ n ih =>
    obtain ⟨L, hL⟩ := ih (fun w => f (false, w))
    obtain ⟨R, hR⟩ := ih (fun w => f (true, w))
    let A : Option (Node (n + 1)) → ℝ
      | none => (L none + R none) / 2
      | some (.inl ()) => (L none - R none) / 2
      | some (.inr (.inl i)) => L (some i)
      | some (.inr (.inr i)) => R (some i)
    refine ⟨A, fun ⟨b, w⟩ => ?_⟩
    have hl := hL w
    have hr := hR w
    simp only [Fintype.sum_option, finiteHaar, mul_one] at hl hr ⊢
    rw [sum_wavelet_succ]
    cases b <;> simp only [A, Bool.true_eq_false, ↓reduceIte] <;> linarith

/-- Every function on two finite grids has a tensor Haar expansion. -/
theorem exists_tensorHaar_expansion {m n : ℕ} (f : Word m → Word n → ℝ) :
    ∃ A : Option (Node m) → Option (Node n) → ℝ,
      ∀ x y, (∑ i, ∑ j, A i j * finiteHaar i x * finiteHaar j y) = f x y := by
  classical
  choose B hB using fun x => exists_finiteHaar_expansion (f x)
  choose A hA using fun j => exists_finiteHaar_expansion (fun x => B x j)
  refine ⟨fun i j => A j i, fun x y => ?_⟩
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, hA]
  exact hB x y

#print axioms lebesgueHaar_eq_global
#print axioms exists_tensorHaar_expansion
#print axioms wordAt_midpoint_error

end PopovDyadic
end

end DyadicRepresentation

section DyadicDensity

open Set Filter MeasureTheory ENNReal
open scoped Topology

noncomputable section
namespace PopovDyadic

/-- Product Lebesgue measure on the unit square. -/
abbrev squareVolume := unitVolume.prod unitVolume

abbrev SquareLp (p : ℝ≥0∞) := Lp ℝ p squareVolume

theorem squareVolume_eq_restrict :
    squareVolume = (volume : Measure (ℝ × ℝ)).restrict (Icc 0 1 ×ˢ Icc 0 1) := by
  exact Measure.prod_restrict (μ := volume) (ν := volume) _ _

instance squareVolume_weaklyRegular : squareVolume.WeaklyRegular := by
  rw [squareVolume_eq_restrict]
  apply Measure.WeaklyRegular.restrict_of_measure_ne_top
  exact ((isCompact_Icc.prod isCompact_Icc).measure_lt_top (μ := (volume : Measure (ℝ × ℝ)))).ne

private theorem ae_square : ∀ᵐ xy ∂squareVolume, xy ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
  rw [squareVolume_eq_restrict]
  exact ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)

theorem memLp_wordStep (p : ℝ≥0∞) {m n : ℕ} (f : Word m → Word n → ℝ) :
    MemLp (fun xy : ℝ × ℝ => f (wordAt m xy.1) (wordAt n xy.2)) p squareVolume := by
  obtain ⟨M, hM⟩ := word_prod_bound f
  exact MemLp.of_bound (measurable_eval_word_prod f).aestronglyMeasurable M (Eventually.of_forall fun xy => by
    simpa only [Real.norm_eq_abs] using hM (wordAt m xy.1) (wordAt n xy.2))

def wordStep (p : ℝ≥0∞) {m n : ℕ} (f : Word m → Word n → ℝ) : SquareLp p :=
  (memLp_wordStep p f).toLp _

theorem wordStep_ae (p : ℝ≥0∞) {m n : ℕ} (f : Word m → Word n → ℝ) :
    ((wordStep p f : SquareLp p) : ℝ × ℝ → ℝ) =ᵐ[squareVolume]
      (fun xy : ℝ × ℝ => f (wordAt m xy.1) (wordAt n xy.2)) :=
  (memLp_wordStep p f).coeFn_toLp

private theorem norm_le_ae_square {p : ℝ≥0∞} [Fact (1 ≤ p)] {f : SquareLp p}
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ᵐ xy ∂squareVolume, ‖f xy‖ ≤ C) : ‖f‖ ≤ C := by
  have hh := Lp.norm_le_of_ae_bound hC h
  simpa [measureUnivNNReal] using hh

/-- The dyadic rectangle step functions are dense in finite-exponent Lebesgue Lp.
The first-coordinate grid can always be refined at least once. -/
theorem dense_wordStep {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    Dense {f : SquareLp p | ∃ (m n : ℕ) (g : Word (m + 1) → Word n → ℝ), f = wordStep p g} := by
  rw [Metric.dense_iff]
  intro f ε hε
  have hcont := BoundedContinuousFunction.toLp_denseRange ℝ squareVolume ℝ (p := p) hp
  obtain ⟨g, hg⟩ := Metric.denseRange_iff.mp hcont f (ε / 2) (by linarith)
  let G : SquareLp p := BoundedContinuousFunction.toLp p squareVolume ℝ g
  have g_ae : ((G : SquareLp p) : ℝ × ℝ → ℝ) =ᵐ[squareVolume] (g : ℝ × ℝ → ℝ) :=
    BoundedContinuousFunction.coeFn_toLp _ _ _ _
  have hu : UniformContinuousOn (g : ℝ × ℝ → ℝ) (Icc 0 1 ×ˢ Icc 0 1) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous g.continuous.continuousOn
  obtain ⟨δ, hδ, hClose⟩ := Metric.uniformContinuousOn_iff.mp hu (ε / 4) (by linarith)
  have hlim : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have eventuallySmall : ∀ᶠ n : ℕ in atTop, (1 / 2 : ℝ) ^ n < δ :=
    hlim.eventually (gt_mem_nhds hδ)
  obtain ⟨N, hN⟩ := eventually_atTop.mp eventuallySmall
  let sample (x : Word (N + 1)) (y : Word N) := g (wordMidpoint x, wordMidpoint y)
  let H : SquareLp p := wordStep p sample
  have hHG : ‖H - G‖ ≤ ε / 4 := by
    apply norm_le_ae_square (by linarith)
    filter_upwards [ae_square, wordStep_ae p sample, g_ae, Lp.coeFn_sub H G] with xy hxy hH hG hsub
    have hpoint : (wordMidpoint (wordAt (N + 1) xy.1), wordMidpoint (wordAt N xy.2)) ∈
        Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
      ⟨wordMidpoint_mem _, wordMidpoint_mem _⟩
    have hd₁ := (wordAt_midpoint_error (N + 1) hxy.1).trans_lt (hN (N + 1) (by omega))
    have hd₂ := (wordAt_midpoint_error N hxy.2).trans_lt (hN N le_rfl)
    have hd : dist xy (wordMidpoint (wordAt (N + 1) xy.1), wordMidpoint (wordAt N xy.2)) < δ := by
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
      exact ⟨hd₁, hd₂⟩
    have hh := hClose xy hxy _ hpoint hd
    rw [Real.dist_eq, abs_sub_comm] at hh
    rw [hsub]
    change ‖H xy - G xy‖ ≤ ε / 4
    change H xy = _ at hH
    rw [hH, hG, Real.norm_eq_abs]
    exact hh.le
  refine ⟨H, ?_, ⟨N, N, sample, rfl⟩⟩
  have hdist : dist H G ≤ ε / 4 := dist_eq_norm H G ▸ hHG
  have hg' : dist f G < ε / 2 := hg
  change dist H f < ε
  rw [dist_comm H f]
  calc
    _ ≤ dist f G + dist G H := dist_triangle _ _ _
    _ < ε := by rw [dist_comm G H]; linarith

#print axioms dense_wordStep

end PopovDyadic
end

end DyadicDensity

section DyadicInterval

open Set Filter MeasureTheory ENNReal
open scoped Topology

noncomputable section
namespace PopovDyadic

abbrev IntervalLp (p : ℝ≥0∞) := Lp ℝ p unitVolume

instance unitVolume_weaklyRegular : unitVolume.WeaklyRegular := by
  rw [unitVolume]
  apply Measure.WeaklyRegular.restrict_of_measure_ne_top
  exact (isCompact_Icc (a := (0 : ℝ)) (b := 1)).measure_lt_top.ne

theorem ae_unit : ∀ᵐ x ∂unitVolume, x ∈ Icc (0 : ℝ) 1 :=
  ae_restrict_mem measurableSet_Icc

theorem memLp_intervalWordStep (p : ℝ≥0∞) {m : ℕ} (f : Word m → ℝ) :
    MemLp (fun x : ℝ => f (wordAt m x)) p unitVolume := by
  obtain ⟨M, hM⟩ := word_prod_bound (fun (x : Word m) (_ : Word 0) => f x)
  exact MemLp.of_bound (measurable_eval_word f).aestronglyMeasurable M (Eventually.of_forall fun x => by
    simpa only [Real.norm_eq_abs] using hM (wordAt m x) ())

def intervalWordStep (p : ℝ≥0∞) {m : ℕ} (f : Word m → ℝ) : IntervalLp p :=
  (memLp_intervalWordStep p f).toLp _

theorem intervalWordStep_ae (p : ℝ≥0∞) {m : ℕ} (f : Word m → ℝ) :
    ⇑(intervalWordStep p f) =ᵐ[unitVolume] (fun x : ℝ => f (wordAt m x)) :=
  (memLp_intervalWordStep p f).coeFn_toLp

/-- The one-dimensional dyadic steps are dense in the unit interval. -/
theorem dense_intervalWordStep {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    Dense {f : IntervalLp p | ∃ (m : ℕ) (g : Word (m + 1) → ℝ), f = intervalWordStep p g} := by
  rw [Metric.dense_iff]
  intro f ε hε
  have hcont := BoundedContinuousFunction.toLp_denseRange ℝ unitVolume ℝ (p := p) hp
  obtain ⟨g, hg⟩ := Metric.denseRange_iff.mp hcont f (ε / 2) (by linarith)
  let G := BoundedContinuousFunction.toLp p unitVolume ℝ g
  have g_ae : ⇑G =ᵐ[unitVolume] (g : ℝ → ℝ) :=
    BoundedContinuousFunction.coeFn_toLp _ _ _ _
  have hu : UniformContinuousOn (g : ℝ → ℝ) (Icc 0 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous g.continuous.continuousOn
  obtain ⟨δ, hδ, hClose⟩ := Metric.uniformContinuousOn_iff.mp hu (ε / 4) (by linarith)
  have hlim : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hδ))
  let sample (x : Word (N + 1)) := g (wordMidpoint x)
  let H : IntervalLp p := intervalWordStep p sample
  have hHG : ‖H - G‖ ≤ ε / 4 := by
    have hpointwise : ∀ᵐ x ∂unitVolume, ‖(H - G) x‖ ≤ ε / 4 := by
      filter_upwards [ae_unit, intervalWordStep_ae p sample, g_ae, Lp.coeFn_sub H G]
        with x hx hH hG hsub
      have hclose : dist x (wordMidpoint (wordAt (N + 1) x)) < δ := by
        rw [Real.dist_eq]
        exact (wordAt_midpoint_error (N + 1) hx).trans_lt (hN (N + 1) (by omega))
      have hh := hClose x hx _ (wordMidpoint_mem _) hclose
      rw [Real.dist_eq, abs_sub_comm] at hh
      rw [hsub]
      change ‖H x - G x‖ ≤ ε / 4
      change H x = _ at hH
      rw [hH, hG, Real.norm_eq_abs]
      exact hh.le
    simpa [measureUnivNNReal] using Lp.norm_le_of_ae_bound (by linarith : 0 ≤ ε / 4) hpointwise
  refine ⟨H, ?_, ⟨N, sample, rfl⟩⟩
  change dist H f < ε
  have hg' : dist f G < ε / 2 := hg
  have hdist : dist H G ≤ ε / 4 := dist_eq_norm H G ▸ hHG
  calc
    _ ≤ dist H G + dist G f := dist_triangle _ _ _
    _ < ε := by rw [dist_comm G f]; linarith

#print axioms dense_intervalWordStep

end PopovDyadic
end

end DyadicInterval

section DyadicSplit

open MeasureTheory Set
noncomputable section
namespace PopovDyadic

/-- Fluctuations have a wavelet in the second coordinate, or have a wavelet
in the first coordinate and the constant in the second. -/
abbrev Mode (A B : Type*) := (Option A × B) ⊕ A

abbrev SplitIndex (A B : Type*) := Bool ⊕ (Bool × Mode A B)

def modeIndex {A B : Type*} : Mode A B → Option A × Option B
  | .inl (i, j) => (i, some j)
  | .inr i => (some i, none)

def pairIndexEquiv (A B : Type*) : Option (Mode A B) ≃ Option A × Option B where
  toFun
    | none => (none, none)
    | some i => modeIndex i
  invFun
    | (i, some j) => some (.inl (i, j))
    | (some i, none) => some (.inr i)
    | (none, none) => none
  left_inv := by
    rintro (_ | (⟨i, j⟩ | i)) <;> rfl
  right_inv := by
    rintro ⟨(_ | i), (_ | j)⟩ <;> rfl

@[simp] theorem pairIndexEquiv_none (A B : Type*) :
    pairIndexEquiv A B none = (none, none) := rfl

@[simp] theorem pairIndexEquiv_some (A B : Type*) (i : Mode A B) :
    pairIndexEquiv A B (some i) = modeIndex i := rfl

@[simp] theorem pairIndexEquiv_symm_none (A B : Type*) :
    (pairIndexEquiv A B).symm (none, none) = none := rfl

@[simp] theorem pairIndexEquiv_symm_modeIndex (A B : Type*) (i : Mode A B) :
    (pairIndexEquiv A B).symm (modeIndex i) = some i :=
  (pairIndexEquiv A B).symm_apply_apply (some i)

/-- The (+1) and (-1) eigenvectors of the mean involution. -/
def meanEigen (s : ℝ) (plus cell : Bool) : ℝ :=
  if plus = cell then 1 - s else 1 + s

def meanPair (s : ℝ) (a : Bool → ℝ) : Fin 2 → ℝ :=
  fun i => a true * meanEigen s true (decide (i ≠ 0)) +
    a false * meanEigen s false (decide (i ≠ 0))

def meanSign (pos neg : Bool) : EqualSigns.MeanSign :=
  match pos, neg with
  | true, true => .keep
  | false, false => .negate
  | true, false => .stretch
  | false, true => .stretchNegate

theorem meanPair_sign (s : ℝ) (a : Bool → ℝ) (σ : Bool → Bool) (i : Fin 2) :
    EqualSigns.normalizedSign s (meanSign (σ true) (σ false)) (meanPair s a) i =
      s * meanPair s (fun j => PopovCompletion.sign (σ j) * a j) i := by
  fin_cases i <;> cases h₁ : σ true <;> cases h₂ : σ false <;>
    norm_num [EqualSigns.normalizedSign, meanSign, meanPair, meanEigen, PopovCompletion.sign, h₁, h₂] <;> ring

theorem meanPair_surjective (s : ℝ) (hs : s ≠ 0) (b : Fin 2 → ℝ) :
    ∃ c, meanPair s c = b := by
  let c (plus : Bool) :=
    if plus then ((b 0 + b 1) + (b 0 - b 1) / s) / 4
    else ((b 0 + b 1) - (b 0 - b 1) / s) / 4
  refine ⟨c, ?_⟩
  funext i
  fin_cases i <;> norm_num [meanPair, meanEigen, c] <;> field_simp [hs] <;> ring

abbrev FiniteSplitIndex (m n : ℕ) := SplitIndex (Node m) (Node n)

def finiteSplitValue (s : ℝ) {m n : ℕ} (i : FiniteSplitIndex m n) :
    Word (m + 1) → Word n → ℝ
  | (cell, x), y =>
    match i with
    | .inl plus => meanEigen s plus cell
    | .inr (j, k) => if j = cell then tensorHaar (modeIndex k) x y else 0

def splitPolynomial (s : ℝ) {m n : ℕ} (a : FiniteSplitIndex m n → ℝ) :
    Word (m + 1) → Word n → ℝ :=
  fun x y => ∑ i, a i * finiteSplitValue s i x y

def cellArray {m n : ℕ} (a : FiniteSplitIndex m n → ℝ) (cell : Bool) : PairIndex m n → ℝ :=
  fun ij => ((pairIndexEquiv (Node m) (Node n)).symm ij).elim 0 fun i => a (.inr (cell, i))

theorem cellArray_const {m n : ℕ} (a : FiniteSplitIndex m n → ℝ) (cell : Bool) :
    cellArray a cell (none, none) = 0 := rfl

theorem splitPolynomial_cell (s : ℝ) {m n : ℕ} (a : FiniteSplitIndex m n → ℝ) (k : Fin 2)
    (x : Word m) (y : Word n) :
    splitPolynomial s a (decide (k ≠ 0), x) y =
      meanPair s (fun b => a (.inl b)) k + polynomial (cellArray a (decide (k ≠ 0))) x y := by
  classical
  let b := decide (k ≠ 0)
  unfold splitPolynomial polynomial
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  have hmean : (∑ i : Bool, a (.inl i) * finiteSplitValue s (Sum.inl i) (b, x) y) =
      meanPair s (fun j => a (.inl j)) k := by
    simp [meanPair, b, finiteSplitValue, add_comm]
  rw [hmean]
  congr 1
  have htot : (∑ cell : Bool, ∑ j : Mode (Node m) (Node n),
        a (.inr (cell, j)) * finiteSplitValue s (Sum.inr (cell, j)) (b, x) y) =
      ∑ j : Mode (Node m) (Node n), a (.inr (b, j)) * tensorHaar (modeIndex j) x y := by
    cases b <;> simp [finiteSplitValue]
  rw [htot, ← Equiv.sum_comp (pairIndexEquiv (Node m) (Node n))
    (fun j => cellArray a b j * tensorHaar j x y), Fintype.sum_option]
  simp only [cellArray, pairIndexEquiv_none, pairIndexEquiv_some, pairIndexEquiv_symm_none,
    pairIndexEquiv_symm_modeIndex, Option.elim, zero_mul, zero_add]

theorem splitPolynomial_surjective (s : ℝ) (hs : s ≠ 0) {m n : ℕ} (f : Word (m + 1) → Word n → ℝ) :
    ∃ a : FiniteSplitIndex m n → ℝ, splitPolynomial s a = f := by
  classical
  choose A hA using fun b : Bool => exists_tensorHaar_expansion (fun x y => f (b, x) y)
  obtain ⟨c, hc⟩ := meanPair_surjective s hs (fun k => A (decide (k ≠ 0)) none none)
  let a : FiniteSplitIndex m n → ℝ :=
    fun i => match i with
    | .inl plus => c plus
    | .inr (b, j) => A b (modeIndex j).1 (modeIndex j).2
  refine ⟨a, ?_⟩
  funext ⟨b, x⟩ y
  let k : Fin 2 := if b then 1 else 0
  have hb : decide (k ≠ 0) = b := by cases b <;> decide
  rw [← hb, splitPolynomial_cell]
  have heq : (fun b => a (Sum.inl b)) = c := rfl
  rw [heq, hc]
  have hpol :
      A (decide (k ≠ 0)) none none + polynomial (cellArray a (decide (k ≠ 0))) x y =
      ∑ i, ∑ j, A (decide (k ≠ 0)) i j * finiteHaar i x * finiteHaar j y := by
    unfold polynomial
    rw [← Fintype.sum_prod_type
      (fun ij : PairIndex m n => A (decide (k ≠ 0)) ij.1 ij.2 * finiteHaar ij.1 x * finiteHaar ij.2 y)]
    rw [← Equiv.sum_comp (pairIndexEquiv (Node m) (Node n))
      (fun ij => cellArray a (decide (k ≠ 0)) ij * tensorHaar ij x y),
      ← Equiv.sum_comp (pairIndexEquiv (Node m) (Node n))
      (fun (ij : PairIndex m n) => A (decide (k ≠ 0)) ij.1 ij.2 * finiteHaar ij.1 x * finiteHaar ij.2 y)]
    simp only [Fintype.sum_option]
    simp only [cellArray, a, pairIndexEquiv_none, pairIndexEquiv_some, pairIndexEquiv_symm_none,
      pairIndexEquiv_symm_modeIndex, tensorHaar, finiteHaar, Option.elim,
      mul_assoc, mul_one, zero_mul, zero_add]
  rw [hpol, hA]

#print axioms meanPair_sign
#print axioms splitPolynomial_surjective

def signedCoefficients {I : Type*} (σ : I → Bool) (a : I → ℝ) (i : I) : ℝ :=
  PopovCompletion.sign (σ i) * a i

def cellSigns {m n : ℕ} (σ : FiniteSplitIndex m n → Bool) (cell : Bool) : PairIndex m n → ℝ :=
  fun ij => ((pairIndexEquiv (Node m) (Node n)).symm ij).elim 1
    fun i => PopovCompletion.sign (σ (Sum.inr (cell, i)))

theorem cellSigns_cases {m n : ℕ} (σ : FiniteSplitIndex m n → Bool) (cell : Bool) (ij : PairIndex m n) :
    cellSigns σ cell ij = 1 ∨ cellSigns σ cell ij = -1 := by
  unfold cellSigns
  cases (pairIndexEquiv (Node m) (Node n)).symm ij with
  | none => simp
  | some i => cases h : σ (Sum.inr (cell, i)) <;> simp [h, PopovCompletion.sign]

theorem cellArray_signed {m n : ℕ} (σ : FiniteSplitIndex m n → Bool) (a : FiniteSplitIndex m n → ℝ)
    (cell : Bool) :
    cellArray (signedCoefficients σ a) cell = fun ij => cellSigns σ cell ij * cellArray a cell ij := by
  funext ij
  unfold cellArray cellSigns
  cases (pairIndexEquiv (Node m) (Node n)).symm ij <;> simp [signedCoefficients]

theorem rectMean_succ_eq {m n : ℕ} (F : Word (m + 1) → Word n → ℝ) :
    rectMean F = (∑ k : Fin 2, rectMean (fun x y => F (decide (k ≠ 0), x) y)) / 2 := by
  rw [Fin.sum_univ_two]
  rfl

/-- The normalized sign transform is contractive on the entire finite grid
for one scale that works for every depth. -/
theorem finite_split_signed_power_le {p τ : ℝ} (hp : 2 < p) (hτ : 0 < τ) :
    ∃ s : ℝ, 0 < s ∧ s ≤ τ ∧ ∀ (m n : ℕ) (a : FiniteSplitIndex m n → ℝ)
      (σ : FiniteSplitIndex m n → Bool),
      rectMean (fun x y => |s * splitPolynomial s (signedCoefficients σ a) x y| ^ p) ≤
        rectMean (fun x y => |splitPolynomial s a x y| ^ p) := by
  obtain ⟨s, hs, hsτ, hbound⟩ := exact_finite_lebesgueHaar_sign_bound hp hτ
  refine ⟨s, hs, hsτ, fun m n a σ => ?_⟩
  let A (k : Fin 2) := cellArray a (decide (k ≠ 0))
  let ε (k : Fin 2) := cellSigns σ (decide (k ≠ 0))
  let e (k : Bool) := a (Sum.inl k)
  let g (k : Bool) := σ (Sum.inl k)
  have h := hbound (meanSign (g true) (g false)) (meanPair s e) m n A ε
    (fun k => cellSigns_cases σ (decide (k ≠ 0))) (fun k => cellArray_const a (decide (k ≠ 0)))
  rw [rectMean_succ_eq, rectMean_succ_eq]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  simp only [splitPolynomial_cell, cellArray_signed, mul_add]
  have he : (fun j => signedCoefficients σ a (Sum.inl j)) =
      (fun j => PopovCompletion.sign (g j) * e j) := rfl
  rw [he]
  simp_rw [← meanPair_sign s e g]
  let T := EqualSigns.normalizedSign s (meanSign (g true) (g false)) (meanPair s e)
  have h₁ (k : Fin 2) :
      (∫ xy, |T k + s * lebesguePolynomial (fun j => ε k j * A k j) xy| ^ p
        ∂unitVolume.prod unitVolume) =
        rectMean (fun x y => |T k + s * polynomial (fun j => ε k j * A k j) x y| ^ p) :=
    integral_eval_words (fun x y => |T k + s * polynomial (fun j => ε k j * A k j) x y| ^ p)
  have h₂ (k : Fin 2) :
      (∫ xy, |meanPair s e k + lebesguePolynomial (A k) xy| ^ p ∂unitVolume.prod unitVolume) =
        rectMean (fun x y => |meanPair s e k + polynomial (A k) x y| ^ p) :=
    integral_eval_words (fun x y => |meanPair s e k + polynomial (A k) x y| ^ p)
  change (∑ k, ∫ xy, |T k + s * lebesguePolynomial (fun j => ε k j * A k j) xy| ^ p
      ∂unitVolume.prod unitVolume) ≤ _ at h
  simp_rw [h₁, h₂] at h
  exact h

#print axioms finite_split_signed_power_le

end PopovDyadic
end

end DyadicSplit

section DyadicCountable

open MeasureTheory Set Filter ENNReal
open scoped Topology
noncomputable section
namespace PopovDyadic

abbrev GlobalIndex := SplitIndex (List Bool) (List Bool)

instance : Countable GlobalIndex := inferInstanceAs (Countable (SplitIndex (List Bool) (List Bool)))

private theorem optionNodePath_injective (n : ℕ) :
    Function.Injective (Option.map (@nodePath n)) := by
  intro i j hij
  cases i <;> cases j <;> simp_all
  exact nodePath_injective n hij

def finiteModeMap (m n : ℕ) : Mode (Node m) (Node n) → Mode (List Bool) (List Bool) :=
  Sum.map (Prod.map (Option.map (@nodePath m)) (@nodePath n)) (@nodePath m)

def finiteIndexEmb (m n : ℕ) : FiniteSplitIndex m n ↪ GlobalIndex :=
  ⟨Sum.map id (Prod.map id (finiteModeMap m n)),
    Function.injective_id.sumMap (Function.injective_id.prodMap
      (((optionNodePath_injective m).prodMap (nodePath_injective n)).sumMap (nodePath_injective m)))⟩

private def globalDepth : GlobalIndex → ℕ
  | .inl _ => 0
  | .inr (_, .inl (i, j)) => max (i.elim 0 List.length) j.length
  | .inr (_, .inr i) => i.length

theorem finiteIndex_cover {n : ℕ} (i : GlobalIndex) (hi : globalDepth i < n) :
    i ∈ range (finiteIndexEmb n n) := by
  rcases i with b | ⟨b, (⟨i, j⟩ | i)⟩
  · exact ⟨.inl b, rfl⟩
  · have hj : j.length < n := (le_max_right _ _).trans_lt hi
    obtain ⟨J, hJ⟩ := nodePath_surjective_short hj
    have hxi : ∃ I : Option (Node n), I.map nodePath = i := by
      rcases i with _ | i
      · exact ⟨none, rfl⟩
      · obtain ⟨I, hI⟩ := nodePath_surjective_short ((le_max_left _ _).trans_lt hi :
          i.length < n)
        exact ⟨some I, congrArg Option.some hI⟩
    obtain ⟨I, hI⟩ := hxi
    refine ⟨.inr (b, .inl (I, J)), ?_⟩
    simp [finiteIndexEmb, finiteModeMap, hI, hJ]
  · obtain ⟨I, hI⟩ := nodePath_surjective_short hi
    exact ⟨.inr (b, .inr I), by simp [finiteIndexEmb, finiteModeMap, hI]⟩

theorem finiteIndex_support (a : GlobalIndex →₀ ℝ) :
    ∃ n, (↑a.support : Set GlobalIndex) ⊆ range (finiteIndexEmb n n) := by
  refine ⟨a.support.sup globalDepth + 1, fun i hi => finiteIndex_cover i ?_⟩
  exact Nat.lt_succ_of_le (Finset.le_sup (f := globalDepth) hi)

private def globalCellValue (s : ℝ) (cell : Bool) (x y : ℝ) : GlobalIndex → ℝ
  | .inl plus => meanEigen s plus cell
  | .inr (j, i) =>
    if j = cell then globalHaar (modeIndex i).1 x * globalHaar (modeIndex i).2 y else 0

def globalSplitValue (s : ℝ) (i : GlobalIndex) (xy : ℝ × ℝ) : ℝ :=
  if xy.1 ≤ 1 / 2 then globalCellValue s false (2 * xy.1) xy.2 i
  else globalCellValue s true (2 * xy.1 - 1) xy.2 i

theorem globalSplitValue_eq_word (s : ℝ) {m n : ℕ} (i : FiniteSplitIndex m n) (xy : ℝ × ℝ) :
    globalSplitValue s (finiteIndexEmb m n i) xy =
      finiteSplitValue s i (wordAt (m + 1) xy.1) (wordAt n xy.2) := by
  by_cases h : xy.1 ≤ 1 / 2
  · rw [wordAt_left m h]
    unfold globalSplitValue
    rw [ite_eq_left h]
    rcases i with b | ⟨cell, (⟨a, b⟩ | a)⟩
    · rfl
    · simp only [finiteIndexEmb, finiteModeMap, Function.Embedding.coeFn_mk, Sum.map_inr, Prod.map_apply,
        id_eq, globalCellValue, modeIndex, finiteSplitValue, tensorHaar]
      split
      · change globalHaar (a.map nodePath) (2 * xy.1) * globalHaar (some (nodePath b)) xy.2 = _
        rw [← lebesgueHaar_eq_global a (2 * xy.1)]
        have hz : globalHaar (some (nodePath b)) xy.2 = finiteHaar (some b) (wordAt n xy.2) :=
          (lebesgueHaar_eq_global (some b) xy.2).symm
        rw [hz]
        rfl
      · rfl
    · simp only [finiteIndexEmb, finiteModeMap, Function.Embedding.coeFn_mk, Sum.map_inr, Prod.map_apply,
        id_eq, globalCellValue, modeIndex, finiteSplitValue, tensorHaar]
      split <;> simp [wavelet_wordAt_eq_global, finiteHaar, globalHaar]
  · rw [wordAt_right m h]
    unfold globalSplitValue
    rw [ite_eq_right h]
    rcases i with b | ⟨cell, (⟨a, b⟩ | a)⟩
    · rfl
    · simp only [finiteIndexEmb, finiteModeMap, Function.Embedding.coeFn_mk, Sum.map_inr, Prod.map_apply,
        id_eq, globalCellValue, modeIndex, finiteSplitValue, tensorHaar]
      split
      · change globalHaar (a.map nodePath) (2 * xy.1 - 1) * globalHaar (some (nodePath b)) xy.2 = _
        rw [← lebesgueHaar_eq_global a (2 * xy.1 - 1)]
        have hz : globalHaar (some (nodePath b)) xy.2 = finiteHaar (some b) (wordAt n xy.2) :=
          (lebesgueHaar_eq_global (some b) xy.2).symm
        rw [hz]
        rfl
      · rfl
    · simp only [finiteIndexEmb, finiteModeMap, Function.Embedding.coeFn_mk, Sum.map_inr, Prod.map_apply,
        id_eq, globalCellValue, modeIndex, finiteSplitValue, tensorHaar]
      split <;> simp [wavelet_wordAt_eq_global, finiteHaar, globalHaar]

theorem memLp_globalSplitValue (p : ℝ≥0∞) (s : ℝ) (i : GlobalIndex) :
    MemLp (globalSplitValue s i) p squareVolume := by
  obtain ⟨j, hj⟩ := finiteIndex_cover i (Nat.lt_succ_self (globalDepth i))
  rw [← hj, show globalSplitValue s (finiteIndexEmb _ _ j) =
    (fun xy => finiteSplitValue s j (wordAt _ xy.1) (wordAt _ xy.2)) from
    funext (globalSplitValue_eq_word s j)]
  exact memLp_wordStep p (finiteSplitValue s j)

def globalSplitLp (p : ℝ≥0∞) (s : ℝ) (i : GlobalIndex) : SquareLp p :=
  (memLp_globalSplitValue p s i).toLp _

theorem globalSplitLp_ae (p : ℝ≥0∞) (s : ℝ) (i : GlobalIndex) :
    ⇑(globalSplitLp p s i) =ᵐ[squareVolume] globalSplitValue s i :=
  (memLp_globalSplitValue p s i).coeFn_toLp

theorem globalSplitLp_wordStep (p : ℝ≥0∞) (s : ℝ) {m n : ℕ} (i : FiniteSplitIndex m n) :
    globalSplitLp p s (finiteIndexEmb m n i) = wordStep p (finiteSplitValue s i) := by
  apply Lp.ext
  filter_upwards [globalSplitLp_ae p s (finiteIndexEmb m n i), wordStep_ae p (finiteSplitValue s i)]
    with xy h₁ h₂
  exact h₁.trans ((globalSplitValue_eq_word s i xy).trans h₂.symm)

private def finsuppArray {J : Type*} [Fintype J] (a : J → ℝ) : J →₀ ℝ :=
  Finsupp.onFinset Finset.univ a (fun _ _ => Finset.mem_univ _)

private theorem finsuppArray_apply {J : Type*} [Fintype J] (a : J → ℝ) (i : J) :
    finsuppArray a i = a i := Finsupp.onFinset_apply

private theorem finsuppArray_embDomain {I J : Type*} [Fintype J]
    (emb : J ↪ I) (a : I →₀ ℝ) (hs : (↑a.support : Set I) ⊆ range emb) :
    (finsuppArray (fun j => a (emb j))).embDomain emb = a := by
  classical
  ext i
  by_cases hi : i ∈ range emb
  · obtain ⟨j, rfl⟩ := hi
    rw [Finsupp.embDomain_apply_self, finsuppArray_apply]
  · have hz : a i = 0 := Finsupp.notMem_support_iff.mp (fun hh => hi (hs hh))
    rw [Finsupp.embDomain_of_notMem_range _ _ _ hi, hz]

theorem wordStep_linearCombination (p : ℝ≥0∞) {J : Type*} [Fintype J] {m n : ℕ}
    (a : J → ℝ) (F : J → Word m → Word n → ℝ) :
    (∑ j, a j • wordStep p (F j)) = wordStep p (fun x y => ∑ j, a j * F j x y) := by
  apply Lp.ext
  have hTerm (j : J) : ⇑(a j • wordStep p (F j)) =ᵐ[squareVolume]
      (fun xy => a j * F j (wordAt m xy.1) (wordAt n xy.2)) :=
    (Lp.coeFn_smul (a j) (wordStep p (F j))).trans ((wordStep_ae p (F j)).const_smul (a j))
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun j => a j • wordStep p (F j)),
    ae_all_iff.mpr hTerm, wordStep_ae p (fun x y => ∑ j, a j * F j x y)] with xy h₁ h₂ h₃
  rw [h₁, h₃]
  exact Finset.sum_congr rfl (fun j _ => h₂ j)

theorem splitLp_combination (p : ℝ≥0∞) [Fact (1 ≤ p)] (s : ℝ) {m n : ℕ} (a : FiniteSplitIndex m n → ℝ) :
    PopovCompletion.e (globalSplitLp p s) ((finsuppArray a).embDomain (finiteIndexEmb m n)) =
      wordStep p (splitPolynomial s a) := by
  unfold PopovCompletion.e
  rw [Finsupp.linearCombination_embDomain]
  unfold finsuppArray
  rw [Finsupp.linearCombination_onFinset]
  simp only [Function.comp_apply, globalSplitLp_wordStep]
  exact wordStep_linearCombination p a (finiteSplitValue s)

theorem splitLp_dense {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {s : ℝ} (hs : s ≠ 0) :
    DenseRange (PopovCompletion.e (globalSplitLp p s)) := by
  refine (dense_wordStep hp).mono ?_
  rintro z ⟨m, n, F, rfl⟩
  obtain ⟨a, rfl⟩ := splitPolynomial_surjective s hs F
  exact ⟨_, splitLp_combination p s a⟩

#print axioms splitLp_dense

theorem norm_wordStep_rpow {p : ℝ} (hp : 0 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    {m n : ℕ} (F : Word m → Word n → ℝ) :
    ‖wordStep (ENNReal.ofReal p) F‖ ^ p = rectMean (fun x y => |F x y| ^ p) := by
  let f : ℝ × ℝ → ℝ := fun xy => F (wordAt m xy.1) (wordAt n xy.2)
  let μ := squareVolume
  have hf := memLp_wordStep (ENNReal.ofReal p) F
  have hnonneg : 0 ≤ ∫ xy, ‖f xy‖ ^ p ∂μ :=
    integral_nonneg fun xy => Real.rpow_nonneg (norm_nonneg _) _
  change ‖hf.toLp f‖ ^ p = _
  rw [Lp.norm_toLp, hf.eLpNorm_eq_integral_rpow_norm
    (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top]
  rw [ENNReal.toReal_ofReal hp.le, ENNReal.toReal_ofReal (Real.rpow_nonneg hnonneg _)]
  rw [← Real.rpow_mul hnonneg, show p⁻¹ * p = 1 by field_simp [hp.ne'], Real.rpow_one]
  exact integral_eval_words (fun x y => |F x y| ^ p)

theorem splitLp_signed_combination (p : ℝ≥0∞) [Fact (1 ≤ p)] (s : ℝ) {m n : ℕ}
    (a : FiniteSplitIndex m n → ℝ) (σ : GlobalIndex → Bool) :
    PopovCompletion.signed (globalSplitLp p s) σ ((finsuppArray a).embDomain (finiteIndexEmb m n)) =
      wordStep p (splitPolynomial s (signedCoefficients (σ ∘ finiteIndexEmb m n) a)) := by
  unfold PopovCompletion.signed PopovCompletion.e
  rw [Finsupp.linearCombination_embDomain]
  unfold finsuppArray
  rw [Finsupp.linearCombination_onFinset]
  simp only [Function.comp_apply, globalSplitLp_wordStep, smul_smul]
  simp_rw [mul_comm (a _) (PopovCompletion.sign _)]
  exact wordStep_linearCombination p _ (finiteSplitValue s)

private theorem rectMean_scaled_power {p s : ℝ} (hs : 0 ≤ s) {m n : ℕ} (h : Word m → Word n → ℝ) :
    rectMean (fun x y => |s * h x y| ^ p) = s ^ p * rectMean (fun x y => |h x y| ^ p) := by
  simp_rw [abs_mul, abs_of_nonneg hs, Real.mul_rpow hs (abs_nonneg _)]
  exact rectMean_const_mul _ _

theorem splitLp_sign_norm_bound {p r s : ℝ} (hp : 0 < p) (hr : 0 < r)
    [Fact (1 ≤ ENNReal.ofReal p)]
    (hfinite : ∀ (m n : ℕ) (a : FiniteSplitIndex m n → ℝ) (σ : FiniteSplitIndex m n → Bool),
      rectMean (fun x y => |r * splitPolynomial s (signedCoefficients σ a) x y| ^ p) ≤
      rectMean (fun x y => |splitPolynomial s a x y| ^ p))
    (σ : GlobalIndex → Bool) (a : GlobalIndex →₀ ℝ) :
    ‖PopovCompletion.signed (globalSplitLp (ENNReal.ofReal p) s) σ a‖ ≤
      r⁻¹ * ‖PopovCompletion.e (globalSplitLp (ENNReal.ofReal p) s) a‖ := by
  obtain ⟨n, hn⟩ := finiteIndex_support a
  let B (i : FiniteSplitIndex n n) := a (finiteIndexEmb n n i)
  have ha : (finsuppArray B).embDomain (finiteIndexEmb n n) = a := finsuppArray_embDomain _ a hn
  rw [← ha, splitLp_combination, splitLp_signed_combination, inv_mul_eq_div]
  apply (le_div_iff₀ hr).2
  rw [mul_comm _ r]
  have h := hfinite n n B (σ ∘ finiteIndexEmb n n)
  rw [rectMean_scaled_power hr.le, ← norm_wordStep_rpow hp, ← norm_wordStep_rpow hp,
    ← Real.mul_rpow hr.le (norm_nonneg _)] at h
  exact (Real.rpow_le_rpow_iff (mul_nonneg hr.le (norm_nonneg _)) (norm_nonneg _) hp).mp h

private theorem wordMean_nonneg {n : ℕ} {f : Word n → ℝ}
    (hf : ∀ w, 0 ≤ f w) : 0 ≤ wordMean f := by
  rw [← wordMean_const (n := n) 0]
  exact wordMean_mono hf

private theorem wordMean_pos {n : ℕ} {f : Word n → ℝ}
    (hf : ∀ w, 0 ≤ f w) (w : Word n) (hw : 0 < f w) : 0 < wordMean f := by
  induction n with
  | zero => cases w; exact hw
  | succ n ih =>
    rcases w with ⟨b, w⟩
    have h₁ := wordMean_nonneg (fun w : Word n => hf (false, w))
    have h₂ := wordMean_nonneg (fun w : Word n => hf (true, w))
    cases b
    · have h := ih (fun w => hf (false, w)) w hw
      exact div_pos (add_pos_of_pos_of_nonneg h h₂) (by norm_num)
    · have h := ih (fun w => hf (true, w)) w hw
      exact div_pos (add_pos_of_nonneg_of_pos h₁ h) (by norm_num)

private theorem wavelet_ne_zero_at {n : ℕ} (i : Node n) : ∃ x, wavelet i x ≠ 0 := by
  induction n with
  | zero => exact Empty.elim i
  | succ n ih =>
    change Unit ⊕ (Node n ⊕ Node n) at i
    rcases i with ⟨⟩ | (i | i)
    · exact ⟨(false, wordAt n 0), by norm_num [wavelet]⟩
    · obtain ⟨x, hx⟩ := ih i
      exact ⟨(false, x), by simpa only [wavelet, ↓reduceIte] using hx⟩
    · obtain ⟨x, hx⟩ := ih i
      exact ⟨(true, x), by simpa only [wavelet, Bool.true_eq_false, ↓reduceIte] using hx⟩

private theorem finiteHaar_ne_zero_at {n : ℕ} (i : Option (Node n)) : ∃ x, finiteHaar i x ≠ 0 := by
  cases i
  · exact ⟨wordAt n 0, one_ne_zero⟩
  · exact wavelet_ne_zero_at _

theorem splitLp_ne_zero {p s : ℝ} (hp : 0 < p) (hs : 0 < s)
    [Fact (1 ≤ ENNReal.ofReal p)] (i : GlobalIndex) :
    globalSplitLp (ENNReal.ofReal p) s i ≠ 0 := by
  obtain ⟨j, hj⟩ := finiteIndex_cover i (Nat.lt_succ_self (globalDepth i))
  rw [← hj, globalSplitLp_wordStep]
  have hPoint : ∃ x y, finiteSplitValue s j x y ≠ 0 := by
    rcases j with b | ⟨b, mode⟩
    · refine ⟨(!b, wordAt _ 0), wordAt _ 0, ?_⟩
      change meanEigen s b (!b) ≠ 0
      cases b <;> simp [meanEigen] <;> linarith
    · obtain ⟨x, hx⟩ := finiteHaar_ne_zero_at (modeIndex mode).1
      obtain ⟨y, hy⟩ := finiteHaar_ne_zero_at (modeIndex mode).2
      refine ⟨(b, x), y, ?_⟩
      simpa only [finiteSplitValue, ite_true, tensorHaar] using mul_ne_zero hx hy
  obtain ⟨x, y, hxy⟩ := hPoint
  have hPos : 0 < rectMean (fun x y => |finiteSplitValue s j x y| ^ p) := by
    unfold rectMean
    refine wordMean_pos (fun a => wordMean_nonneg (fun _ => Real.rpow_nonneg (abs_nonneg _) _)) x ?_
    exact wordMean_pos (fun _ => Real.rpow_nonneg (abs_nonneg _) _) y
      (Real.rpow_pos_of_pos (abs_pos.mpr hxy) _)
  rw [← norm_wordStep_rpow hp] at hPos
  intro h
  rw [h, norm_zero, Real.zero_rpow hp.ne'] at hPos
  exact (lt_irrefl 0) hPos

#print axioms splitLp_sign_norm_bound
#print axioms splitLp_ne_zero

end PopovDyadic
end

end DyadicCountable

section DyadicFirst

open Set Filter MeasureTheory ENNReal
open scoped Topology
noncomputable section
namespace PopovDyadic

/-- The measure-preserving lift of an interval function by the first projection. -/
def firstPullback (p : ℝ≥0∞) [Fact (1 ≤ p)] : IntervalLp p →ₗᵢ[ℝ] SquareLp p :=
  Lp.compMeasurePreservingₗᵢ ℝ Prod.fst (measurePreserving_fst (μ := unitVolume) (ν := unitVolume))

/-- The closed subspace of classes of functions depending on the first variable. -/
def firstCoordinate (p : ℝ≥0∞) [Fact (1 ≤ p)] : Submodule ℝ (SquareLp p) :=
  (firstPullback p).toLinearMap.range

theorem firstCoordinate_closed {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    IsClosed (firstCoordinate p : Set (SquareLp p)) :=
  (firstPullback p).isometry.antilipschitzWith.isClosed_range (firstPullback p).isometry.uniformContinuous

def firstIndices : Set GlobalIndex :=
  {i | match i with
    | .inl _ => True
    | .inr (_, .inl _) => False
    | .inr (_, .inr _) => True}

theorem firstIndices_finiteEmb (m : ℕ) (j : FiniteSplitIndex m 0) :
    finiteIndexEmb m 0 j ∈ firstIndices := by
  rcases j with b | ⟨b, (⟨i, j⟩ | i)⟩
  · trivial
  · exact Empty.elim j
  · trivial

theorem firstIndex_covered (i : GlobalIndex) (hi : i ∈ firstIndices) :
    ∃ (m : ℕ) (j : FiniteSplitIndex m 0), finiteIndexEmb m 0 j = i := by
  rcases i with b | ⟨b, (⟨i, j⟩ | i)⟩
  · exact ⟨0, .inl b, rfl⟩
  · exact False.elim hi
  · obtain ⟨I, hI⟩ := nodePath_surjective_short (Nat.lt_succ_self i.length)
    exact ⟨_, .inr (b, .inr I), by simp [finiteIndexEmb, finiteModeMap, hI]⟩

theorem firstPullback_wordStep (p : ℝ≥0∞) [Fact (1 ≤ p)] {m : ℕ} (f : Word m → ℝ) :
    firstPullback p (intervalWordStep p f) = wordStep p (fun x (_ : Word 0) => f x) := by
  apply Lp.ext
  let hf : MeasurePreserving Prod.fst squareVolume unitVolume := measurePreserving_fst
  have hEq := hf.quasiMeasurePreserving.ae_eq_comp (intervalWordStep_ae p f)
  exact (Lp.coeFn_compMeasurePreserving (intervalWordStep p f) hf).trans
    (hEq.trans (wordStep_ae p (fun x (_ : Word 0) => f x)).symm)

theorem firstBasis_mem (p : ℝ≥0∞) [Fact (1 ≤ p)] (s : ℝ) (i : GlobalIndex) (hi : i ∈ firstIndices) :
    globalSplitLp p s i ∈ firstCoordinate p := by
  obtain ⟨m, j, hj⟩ := firstIndex_covered i hi
  refine ⟨intervalWordStep p (fun x => finiteSplitValue s j x ()), ?_⟩
  change firstPullback p (intervalWordStep p (fun x => finiteSplitValue s j x ())) = globalSplitLp p s i
  rw [← hj, globalSplitLp_wordStep, firstPullback_wordStep]
  congr 1

/-- The chosen subfamily spans exactly the space of functions of the first coordinate. -/
theorem firstBasis_closedSpan {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {s : ℝ} (hs : s ≠ 0) :
    (Submodule.span ℝ (globalSplitLp p s '' firstIndices)).topologicalClosure = firstCoordinate p := by
  let W := Submodule.span ℝ (globalSplitLp p s '' firstIndices)
  have hW : W ≤ firstCoordinate p := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    exact firstBasis_mem p s i hi
  apply le_antisymm (Submodule.topologicalClosure_minimal W hW firstCoordinate_closed)
  rintro u ⟨f, rfl⟩
  change firstPullback p f ∈ W.topologicalClosure
  have hClosed : IsClosed (firstPullback p ⁻¹' (W.topologicalClosure : Set (SquareLp p))) :=
    W.isClosed_topologicalClosure.preimage (firstPullback p).continuous
  have hSteps : {f : IntervalLp p | ∃ (m : ℕ) (g : Word (m + 1) → ℝ), f = intervalWordStep p g} ⊆
      firstPullback p ⁻¹' (W.topologicalClosure : Set (SquareLp p)) := by
    rintro _ ⟨m, g, rfl⟩
    change firstPullback p (intervalWordStep p g) ∈ W.topologicalClosure
    rw [firstPullback_wordStep]
    obtain ⟨a, ha⟩ := splitPolynomial_surjective s hs (fun x (_ : Word 0) => g x)
    rw [← ha]
    have hStep : (∑ j : FiniteSplitIndex m 0, a j • globalSplitLp p s (finiteIndexEmb m 0 j)) =
        wordStep p (splitPolynomial s a) := by
      simp only [globalSplitLp_wordStep]
      exact wordStep_linearCombination p a (finiteSplitValue s)
    rw [← hStep]
    apply W.le_topologicalClosure
    apply Submodule.sum_mem
    intro j _
    exact W.smul_mem _ (Submodule.subset_span
      ⟨finiteIndexEmb m 0 j, firstIndices_finiteEmb m j, rfl⟩)
  exact (closure_minimal hSteps hClosed) (dense_intervalWordStep hp f)

#print axioms firstBasis_closedSpan

end PopovDyadic
end

end DyadicFirst

section DyadicBelowTwo

open Set
noncomputable section
namespace PopovDyadic

theorem rectMean_mono {m n : ℕ} {F G : Word m → Word n → ℝ}
    (h : ∀ x y, F x y ≤ G x y) : rectMean F ≤ rectMean G :=
  wordMean_mono fun x => wordMean_mono (h x)

theorem rectMean_const {m n : ℕ} (c : ℝ) :
    rectMean (fun (_ : Word m) (_ : Word n) => c) = c := by
  simp only [rectMean, wordMean_const]

theorem rectMean_add {m n : ℕ} (F G : Word m → Word n → ℝ) :
    rectMean (fun x y => F x y + G x y) = rectMean F + rectMean G := by
  simp only [rectMean, wordMean_add]

private theorem modeIndex_ne_zero {A B : Type*} (j : Mode A B) :
    modeIndex j ≠ (none, none) := by
  rcases j with ⟨i, j⟩ | i <;> simp [modeIndex]

private theorem modeIndex_inj {A B : Type*} : Function.Injective (@modeIndex A B) := by
  intro i j h
  exact Option.some.inj ((pairIndexEquiv A B).injective h)

private theorem rectMean_scaled_tensor_zero {m n : ℕ} (c : ℝ) (i : Mode (Node m) (Node n)) :
    rectMean (fun x y => c * tensorHaar (modeIndex i) x y) = 0 := by
  rw [rectMean_const_mul, show rectMean (tensorHaar (modeIndex i)) = 0 from
    tensorHaar_mean_zero (modeIndex i) (modeIndex_ne_zero i), mul_zero]

private theorem rectMean_tensor_scaled_zero {m n : ℕ} (c : ℝ) (i : Mode (Node m) (Node n)) :
    rectMean (fun x y => tensorHaar (modeIndex i) x y * c) = 0 := by
  simp_rw [mul_comm _ c]
  exact rectMean_scaled_tensor_zero c i

/-- At reciprocal scales the two systems diagonalize the finite integral pairing. -/
theorem finiteSplit_biorthogonal {s : ℝ} (hs : s ≠ 0) {m n : ℕ}
    {i j : FiniteSplitIndex m n} (hij : i ≠ j) :
    rectMean (fun x y => finiteSplitValue s⁻¹ i x y * finiteSplitValue s j x y) = 0 := by
  rw [rectMean_succ_eq, Fin.sum_univ_two]
  change ((rectMean (fun x y => finiteSplitValue s⁻¹ i (false, x) y * finiteSplitValue s j (false, x) y)) +
    (rectMean (fun x y => finiteSplitValue s⁻¹ i (true, x) y * finiteSplitValue s j (true, x) y))) / 2 = 0
  rcases i with a | ⟨a, i⟩ <;> rcases j with b | ⟨b, j⟩
  · cases a <;> cases b <;> simp_all [finiteSplitValue, rectMean_const, meanEigen] <;>
      field_simp [hs] <;> ring
  · cases b <;> simp [finiteSplitValue, rectMean_const, rectMean_scaled_tensor_zero]
  · cases a <;> simp [finiteSplitValue, rectMean_const, rectMean_tensor_scaled_zero]
  · by_cases hc : a = b
    · subst b
      have hn : i ≠ j := fun h => hij (congrArg (fun k => Sum.inr (a, k)) h)
      have hZ : rectMean (fun x y => tensorHaar (modeIndex i) x y * tensorHaar (modeIndex j) x y) = 0 :=
        tensorHaar_orthogonal (fun h => hn (modeIndex_inj h))
      cases a <;> simp [finiteSplitValue, rectMean_const, hZ]
    · cases a <;> cases b <;> simp_all [finiteSplitValue, rectMean_const]

private theorem rectMean_split_pair {s : ℝ} (hs : s ≠ 0) {m n : ℕ}
    (a b : FiniteSplitIndex m n → ℝ) :
    rectMean (fun x y => splitPolynomial s⁻¹ a x y * splitPolynomial s b x y) =
      ∑ i, (a i * b i) * rectMean (fun x y => finiteSplitValue s⁻¹ i x y * finiteSplitValue s i x y) := by
  classical
  have hprod (i j : FiniteSplitIndex m n) (x : Word (m + 1)) (y : Word n) :
      (a i * finiteSplitValue s⁻¹ i x y) * (b j * finiteSplitValue s j x y) =
      (a i * b j) * (finiteSplitValue s⁻¹ i x y * finiteSplitValue s j x y) := by ring
  simp only [splitPolynomial, Finset.mul_sum, Finset.sum_mul, hprod, rectMean_sum, rectMean_const_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_eq_single j]
  · intro i _ hij
    rw [finiteSplit_biorthogonal hs hij, mul_zero]
  · simp

theorem rectMean_split_adjoint {s : ℝ} (hs : s ≠ 0) {m n : ℕ}
    (a b : FiniteSplitIndex m n → ℝ) (σ : FiniteSplitIndex m n → Bool) :
    rectMean (fun x y => splitPolynomial s⁻¹ (signedCoefficients σ a) x y * splitPolynomial s b x y) =
      rectMean (fun x y => splitPolynomial s⁻¹ a x y * splitPolynomial s (signedCoefficients σ b) x y) := by
  rw [rectMean_split_pair hs, rectMean_split_pair hs]
  apply Finset.sum_congr rfl
  intro i _
  unfold signedCoefficients
  ring

private def norming (p x : ℝ) : ℝ :=
  if 0 ≤ x then |x| ^ (p - 1) else -(|x| ^ (p - 1))

private theorem norming_pair {p : ℝ} (hp : 1 < p) (x : ℝ) : x * norming p x = |x| ^ p := by
  have h₁ : x * norming p x = |x| * |x| ^ (p - 1) := by
    by_cases h : 0 ≤ x
    · simp only [norming, ite_eq_left h, abs_of_nonneg h]
    · unfold norming
      rw [ite_eq_right h, abs_of_neg (lt_of_not_ge h)]
      ring
  calc
    _ = |x| * |x| ^ (p - 1) := h₁
    _ = |x| ^ (1 : ℝ) * |x| ^ (p - 1) := by rw [Real.rpow_one]
    _ = _ := by
      rw [← Real.rpow_add_of_nonneg (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1) (by linarith : 0 ≤ p - 1)]
      congr 1
      ring

private theorem norming_power {p q : ℝ} (h : (p - 1) * q = p) (x : ℝ) :
    |norming p x| ^ q = |x| ^ p := by
  have he : |norming p x| = |x| ^ (p - 1) := by
    unfold norming
    split <;> simp [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) (p - 1))]
  rw [he, ← Real.rpow_mul (abs_nonneg _), h]

/-- The finite sharp estimate below exponent two follows from transposition, using
the exact same uniform scale furnished by the conjugate exponent. -/
theorem finite_split_below_two {p τ : ℝ} (hp : 1 < p) (hp₂ : p < 2) (hτ : 0 < τ) :
    ∃ s : ℝ, 0 < s ∧ s ≤ τ ∧ ∀ (m n : ℕ) (a : FiniteSplitIndex m n → ℝ)
      (σ : FiniteSplitIndex m n → Bool),
      rectMean (fun x y => |s * splitPolynomial s⁻¹ (signedCoefficients σ a) x y| ^ p) ≤
        rectMean (fun x y => |splitPolynomial s⁻¹ a x y| ^ p) := by
  let q := Real.conjExponent p
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp
  have hq : 2 < q := by
    change 2 < p / (p - 1)
    exact (lt_div_iff₀ (by linarith)).2 (by linarith)
  have hpq' : (p - 1) * q = p := by
    change (p - 1) * (p / (p - 1)) = p
    field_simp [show p - 1 ≠ 0 by linarith]
  obtain ⟨s, hs, hsτ, hqBound⟩ := finite_split_signed_power_le hq hτ
  refine ⟨s, hs, hsτ, fun m n a σ => ?_⟩
  let F := splitPolynomial s⁻¹ a
  let U (x : Word (m + 1)) (y : Word n) := s * splitPolynomial s⁻¹ (signedCoefficients σ a) x y
  let H (x : Word (m + 1)) (y : Word n) := norming p (U x y)
  obtain ⟨b, hb⟩ := splitPolynomial_surjective s hs.ne' H
  let V (x : Word (m + 1)) (y : Word n) := s * splitPolynomial s (signedCoefficients σ b) x y
  let A := rectMean (fun x y => |U x y| ^ p)
  let B := rectMean (fun x y => |F x y| ^ p)
  have hAdj : rectMean (fun x y => U x y * H x y) = rectMean (fun x y => F x y * V x y) := by
    have hL (x : Word (m + 1)) (y : Word n) :
        U x y * H x y =
        s * (splitPolynomial s⁻¹ (signedCoefficients σ a) x y * splitPolynomial s b x y) := by
      rw [← hb]
      unfold U
      ring
    have hR (x : Word (m + 1)) (y : Word n) :
        F x y * V x y =
        s * (splitPolynomial s⁻¹ a x y * splitPolynomial s (signedCoefficients σ b) x y) := by
      unfold F V
      ring
    simp only [hL, hR, rectMean_const_mul, rectMean_split_adjoint hs.ne']
  have hA : A = rectMean (fun x y => F x y * V x y) := by
    rw [← hAdj]
    simp only [A, H, norming_pair hp]
  have hV : rectMean (fun x y => |V x y| ^ q) ≤ A := by
    have h := hqBound m n b σ
    rw [hb] at h
    simpa only [V, H, A, norming_power hpq'] using h
  have hYoung := rectMean_mono (fun x y => Real.young_inequality (F x y) (V x y) hpq)
  simp only [← hA, div_eq_inv_mul, rectMean_add, rectMean_const_mul] at hYoung
  have hBound := hYoung.trans
    (add_le_add_right (mul_le_mul_of_nonneg_left hV hpq.symm.inv_nonneg)
      (p⁻¹ * rectMean (fun x y => |F x y| ^ p)))
  have hInv := hpq.inv_add_inv_eq_one
  have hpos := inv_pos.mpr hpq.pos
  have hMul : p⁻¹ * A ≤ p⁻¹ * B := by
    change A ≤ p⁻¹ * B + q⁻¹ * A at hBound
    nlinarith [congrArg (fun t : ℝ => t * A) hInv]
  change A ≤ B
  exact le_of_mul_le_mul_left hMul hpos

#print axioms finite_split_below_two

end PopovDyadic
end

end DyadicBelowTwo

section DyadicMain

open Set Filter MeasureTheory ENNReal
open scoped Topology
noncomputable section
namespace PopovDyadic

private theorem meanLp_eq_wordStep (p : ℝ≥0∞) [Fact (1 ≤ p)] (s : ℝ) (a : Bool → ℝ) :
    (∑ b, a b • globalSplitLp p s (Sum.inl b)) =
      wordStep p (fun x : Word 1 => fun _ : Word 0 => ∑ b, a b * meanEigen s b x.1) := by
  let F (b : Bool) := finiteSplitValue s (.inl b : FiniteSplitIndex 0 0)
  calc
    _ = ∑ b, a b • wordStep p (F b) := by
      apply Finset.sum_congr rfl
      intro b _
      congr 1
      exact globalSplitLp_wordStep p s (.inl b : FiniteSplitIndex 0 0)
    _ = wordStep p (fun x y => ∑ b, a b * F b x y) :=
      wordStep_linearCombination p a F
    _ = _ := by congr 1

private def meanStretchSigns : GlobalIndex → Bool
  | .inl false => false
  | _ => true

private theorem norm_eq_of_rpow_eq {p x y : ℝ} (hp : 0 < p) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : x ^ p = y ^ p) : x = y :=
  le_antisymm ((Real.rpow_le_rpow_iff hx hy hp).mp h.le)
    ((Real.rpow_le_rpow_iff hy hx hp).mp h.ge)

/-- The antisymmetric first-coordinate means attain the full sign bound. -/
theorem splitLp_norm_attains {p s : ℝ} (hp : 0 < p) (hs : 0 < s) [Fact (1 ≤ ENNReal.ofReal p)]
    (S : (GlobalIndex → Bool) → SquareLp (ENNReal.ofReal p) →L[ℝ] SquareLp (ENNReal.ofReal p))
    (hS : ∀ σ i, S σ (globalSplitLp (ENNReal.ofReal p) s i) =
      PopovCompletion.sign (σ i) • globalSplitLp (ENNReal.ofReal p) s i) :
    ∃ σ x, x ∈ firstCoordinate (ENNReal.ofReal p) ∧ ‖x‖ = 1 ∧ ‖S σ x‖ = s⁻¹ := by
  let c (b : Bool) := if b then (2 * s)⁻¹ else -(2 * s)⁻¹
  let x : SquareLp (ENNReal.ofReal p) := ∑ b, c b • globalSplitLp (ENNReal.ofReal p) s (.inl b)
  have hX : x ∈ firstCoordinate (ENNReal.ofReal p) := by
    apply Submodule.sum_mem
    intro b _
    apply Submodule.smul_mem
    exact firstBasis_mem _ _ _ trivial
  have hxWord : x = wordStep (ENNReal.ofReal p) (fun w : Word 1 => fun _ : Word 0 => if w.1 then -1 else 1) := by
    unfold x
    rw [meanLp_eq_wordStep]
    congr 1
    funext ⟨b, w⟩ y
    cases b <;> norm_num [c, meanEigen] <;> field_simp [hs.ne'] <;> ring
  have hx : ‖x‖ = 1 := by
    apply norm_eq_of_rpow_eq hp (norm_nonneg _) zero_le_one
    rw [hxWord, norm_wordStep_rpow hp]
    have hconst (w : Word 1) : |(if w.1 then -1 else 1 : ℝ)| ^ p = 1 := by
      rcases w with ⟨b, w⟩
      cases b <;> norm_num
    simp only [hconst, rectMean, wordMean_const, Real.one_rpow]
  have hSg : S meanStretchSigns x =
      ∑ b, (c b * PopovCompletion.sign (meanStretchSigns (.inl b))) •
        globalSplitLp (ENNReal.ofReal p) s (.inl b) := by
    simp only [x, map_sum, map_smul, hS, smul_smul]
  have hSWord : S meanStretchSigns x =
      wordStep (ENNReal.ofReal p) (fun (_ : Word 1) (_ : Word 0) => s⁻¹) := by
    rw [hSg, meanLp_eq_wordStep]
    congr 1
    funext ⟨b, w⟩ y
    cases b <;> norm_num [c, meanEigen, meanStretchSigns, PopovCompletion.sign] <;>
      field_simp [hs.ne'] <;> ring
  have hSnorm : ‖S meanStretchSigns x‖ = s⁻¹ := by
    apply norm_eq_of_rpow_eq hp (norm_nonneg _) (inv_nonneg.mpr hs.le)
    rw [hSWord, norm_wordStep_rpow hp]
    simp only [rectMean, wordMean_const, abs_of_nonneg (inv_nonneg.mpr hs.le)]
  exact ⟨meanStretchSigns, x, hX, hx, hSnorm⟩

theorem sign_maps_first {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {s : ℝ} (hs : s ≠ 0)
    (S : (GlobalIndex → Bool) → SquareLp p →L[ℝ] SquareLp p)
    (hS : ∀ σ i, S σ (globalSplitLp p s i) = PopovCompletion.sign (σ i) • globalSplitLp p s i)
    (σ : GlobalIndex → Bool) : MapsTo (S σ) (firstCoordinate p) (firstCoordinate p) := by
  intro x hx
  let W := Submodule.span ℝ (globalSplitLp p s '' firstIndices)
  have hSpan : W ≤ (firstCoordinate p).comap (S σ).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    change S σ (globalSplitLp p s i) ∈ firstCoordinate p
    rw [hS]
    exact (firstCoordinate p).smul_mem _ (firstBasis_mem p s i hi)
  have hClosed : IsClosed (((firstCoordinate p).comap (S σ).toLinearMap : Submodule ℝ (SquareLp p)) :
      Set (SquareLp p)) := firstCoordinate_closed.preimage (S σ).continuous
  have h := Submodule.topologicalClosure_minimal W hSpan hClosed
  have hF : W.topologicalClosure = firstCoordinate p := firstBasis_closedSpan hp hs
  exact h (hF.symm ▸ hx)

/-- A split unconditional basis with one sharp sign bound and a unit witness
in the first-coordinate subspace. -/
def RealSquareEqualSigns (p : ℝ≥0∞) [Fact (1 ≤ p)] : Prop :=
    ∃ (K : ℝ) (b : UnconditionalSchauderBasis GlobalIndex ℝ (SquareLp p))
      (S : (GlobalIndex → Bool) → SquareLp p →L[ℝ] SquareLp p),
      1 ≤ K ∧
      (Submodule.span ℝ (b.basis '' firstIndices)).topologicalClosure = firstCoordinate p ∧
      (∀ σ i, S σ (b.basis i) = PopovCompletion.sign (σ i) • b.basis i) ∧
      (∀ σ, MapsTo (S σ) (firstCoordinate p) (firstCoordinate p)) ∧
      (∀ σ x, ‖S σ x‖ ≤ K * ‖x‖) ∧
      (∃ σ x, x ∈ firstCoordinate p ∧ ‖x‖ = 1 ∧ ‖S σ x‖ = K)

/-- The real case above exponent two of Popov's Problem 7. -/
theorem popov_problem7_real_above_two {p : ℝ} (hp : 2 < p) [Fact (1 ≤ ENNReal.ofReal p)] :
    RealSquareEqualSigns (ENNReal.ofReal p) := by
  have hp₀ : 0 < p := by linarith
  obtain ⟨s, hs, _, hFinite⟩ := finite_split_signed_power_le hp (by norm_num : (0 : ℝ) < 1 / 2)
  have hK : 1 ≤ s⁻¹ := by
    rw [one_le_inv₀ hs]
    linarith
  obtain ⟨b, hb, S, hS, hBound⟩ := PopovCompletion.complete_sign_basis
    (globalSplitLp (ENNReal.ofReal p) s) hK (splitLp_ne_zero hp₀ hs)
    (splitLp_dense ENNReal.ofReal_ne_top hs.ne') (splitLp_sign_norm_bound hp₀ hs hFinite)
  refine ⟨s⁻¹, b, S, hK, ?_, ?_, ?_, hBound, ?_⟩
  · rw [hb]
    exact firstBasis_closedSpan ENNReal.ofReal_ne_top hs.ne'
  · simpa only [hb] using hS
  · exact sign_maps_first ENNReal.ofReal_ne_top hs.ne' S hS
  · exact splitLp_norm_attains hp₀ hs S hS

#print axioms popov_problem7_real_above_two

/-- In the reciprocal mean basis the symmetric input attains the adjoint sign norm. -/
theorem splitLp_norm_attains_reciprocal {p s : ℝ} (hp : 0 < p) (hs : 0 < s)
    [Fact (1 ≤ ENNReal.ofReal p)]
    (S : (GlobalIndex → Bool) → SquareLp (ENNReal.ofReal p) →L[ℝ] SquareLp (ENNReal.ofReal p))
    (hS : ∀ σ i, S σ (globalSplitLp (ENNReal.ofReal p) s⁻¹ i) =
      PopovCompletion.sign (σ i) • globalSplitLp (ENNReal.ofReal p) s⁻¹ i) :
    ∃ σ x, x ∈ firstCoordinate (ENNReal.ofReal p) ∧ ‖x‖ = 1 ∧ ‖S σ x‖ = s⁻¹ := by
  let v := globalSplitLp (ENNReal.ofReal p) s⁻¹
  let x : SquareLp (ENNReal.ofReal p) := ∑ b : Bool, (1 / 2 : ℝ) • v (.inl b)
  have hX : x ∈ firstCoordinate (ENNReal.ofReal p) := by
    apply Submodule.sum_mem
    intro b _
    apply Submodule.smul_mem
    exact firstBasis_mem _ _ _ trivial
  have hxWord : x = wordStep (ENNReal.ofReal p) (fun (_ : Word 1) (_ : Word 0) => 1) := by
    unfold x v
    rw [meanLp_eq_wordStep]
    congr 1
    funext ⟨b, w⟩ y
    cases b <;> norm_num [meanEigen] <;> ring
  have hx : ‖x‖ = 1 := by
    apply norm_eq_of_rpow_eq hp (norm_nonneg _) zero_le_one
    rw [hxWord, norm_wordStep_rpow hp]
    simp [rectMean, wordMean_const]
  have hSg : S meanStretchSigns x =
      ∑ b, ((1 / 2 : ℝ) * PopovCompletion.sign (meanStretchSigns (.inl b))) • v (.inl b) := by
    simp only [x, v, map_sum, map_smul, hS, smul_smul]
  have hSWord : S meanStretchSigns x =
      wordStep (ENNReal.ofReal p) (fun w : Word 1 => fun _ : Word 0 => if w.1 then -s⁻¹ else s⁻¹) := by
    rw [hSg]
    unfold v
    rw [meanLp_eq_wordStep]
    congr 1
    funext ⟨b, w⟩ y
    cases b <;> norm_num [meanEigen, meanStretchSigns, PopovCompletion.sign] <;> ring
  have hSNorm : ‖S meanStretchSigns x‖ = s⁻¹ := by
    apply norm_eq_of_rpow_eq hp (norm_nonneg _) (inv_nonneg.mpr hs.le)
    rw [hSWord, norm_wordStep_rpow hp]
    have he (w : Word 1) : |(if w.1 then -s⁻¹ else s⁻¹ : ℝ)| = s⁻¹ := by
      rcases w with ⟨b, w⟩
      cases b <;> simp [abs_of_nonneg (inv_nonneg.mpr hs.le)]
    simp only [he, rectMean, wordMean_const]
  exact ⟨meanStretchSigns, x, hX, hx, hSNorm⟩

/-- The real case below exponent two of Popov's Problem 7. -/
theorem popov_problem7_real_below_two {p : ℝ} (hp : 1 < p) (hp₂ : p < 2)
    [Fact (1 ≤ ENNReal.ofReal p)] : RealSquareEqualSigns (ENNReal.ofReal p) := by
  have hp₀ : 0 < p := by linarith
  obtain ⟨s, hs, hs₂, hFinite⟩ := finite_split_below_two hp hp₂ (by norm_num : (0 : ℝ) < 1 / 2)
  have hK : 1 ≤ s⁻¹ := by
    rw [one_le_inv₀ hs]
    linarith
  have ht : 0 < s⁻¹ := inv_pos.mpr hs
  obtain ⟨b, hb, S, hS, hBound⟩ := PopovCompletion.complete_sign_basis
    (globalSplitLp (ENNReal.ofReal p) s⁻¹) hK (splitLp_ne_zero hp₀ ht)
    (splitLp_dense ENNReal.ofReal_ne_top ht.ne') (splitLp_sign_norm_bound hp₀ hs hFinite)
  refine ⟨s⁻¹, b, S, hK, ?_, ?_, ?_, hBound, ?_⟩
  · rw [hb]
    exact firstBasis_closedSpan ENNReal.ofReal_ne_top ht.ne'
  · simpa only [hb] using hS
  · exact sign_maps_first ENNReal.ofReal_ne_top ht.ne' S hS
  · exact splitLp_norm_attains_reciprocal hp₀ hs S hS

/-- The real Lebesgue square admits the requested split unconditional basis
for every exponent strictly between one and infinity other than two. -/
theorem popov_problem7_real_interior {p : ℝ} (hp : 1 < p) (hp₂ : p ≠ 2) :
    let : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp.le⟩
    RealSquareEqualSigns (ENNReal.ofReal p) := by
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp.le⟩
  rcases lt_or_gt_of_ne hp₂ with h | h
  · exact popov_problem7_real_below_two hp h
  · exact popov_problem7_real_above_two h

#print axioms popov_problem7_real_interior

theorem signTransform_hasSum {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (b : UnconditionalSchauderBasis GlobalIndex ℝ (SquareLp p))
    (S : (GlobalIndex → Bool) → SquareLp p →L[ℝ] SquareLp p)
    (hS : ∀ σ i, S σ (b.basis i) = PopovCompletion.sign (σ i) • b.basis i)
    (σ : GlobalIndex → Bool) (x : SquareLp p) :
    HasSum (fun i => (PopovCompletion.sign (σ i) * b.coord i x) • b.basis i)
      (S σ x) (SummationFilter.unconditional GlobalIndex) := by
  simpa only [map_smul, hS, smul_smul, mul_comm (b.coord _ _)] using
    (S σ).hasSum (b.expansion x)

def signNormValues {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (S : (GlobalIndex → Bool) → SquareLp p →L[ℝ] SquareLp p) (Y : Set (SquareLp p)) : Set ℝ :=
  {r | ∃ σ x, x ∈ Y ∧ ‖x‖ = 1 ∧ r = ‖S σ x‖}

theorem signNormValues_sup_eq {p : ℝ≥0∞} [Fact (1 ≤ p)] {K : ℝ}
    (S : (GlobalIndex → Bool) → SquareLp p →L[ℝ] SquareLp p)
    (hBound : ∀ σ x, ‖S σ x‖ ≤ K * ‖x‖)
    (hSharp : ∃ σ x, x ∈ firstCoordinate p ∧ ‖x‖ = 1 ∧ ‖S σ x‖ = K) :
    sSup (signNormValues S (firstCoordinate p : Set (SquareLp p))) = K ∧
      sSup (signNormValues S Set.univ) = K := by
  obtain ⟨σ, x, hx, h₀, hK⟩ := hSharp
  have hh (Y : Set (SquareLp p)) (hY : x ∈ Y) : sSup (signNormValues S Y) = K := by
    have hmem : K ∈ signNormValues S Y := ⟨σ, x, hY, h₀, hK.symm⟩
    have hup : ∀ z ∈ signNormValues S Y, z ≤ K := by
      rintro z ⟨σ', x', -, hunit, rfl⟩
      simpa only [hunit, mul_one] using hBound σ' x'
    exact le_antisymm (csSup_le ⟨K, hmem⟩ hup) (le_csSup ⟨K, hup⟩ hmem)
  exact ⟨hh _ hx, hh _ (mem_univ x)⟩

private def extractFirstLength : GlobalIndex → ℕ
  | .inr (_, .inr w) => w.length
  | _ => 0

private def extractSecondLength : GlobalIndex → ℕ
  | .inr (_, .inl (_, w)) => w.length
  | _ => 0

/-- Both parts of the basis can be individually enumerated by the natural numbers. -/
theorem popov_index_enumerations :
    Nonempty (ℕ ≃ (firstIndices : Type)) ∧ Nonempty (ℕ ≃ (firstIndicesᶜ : Set GlobalIndex)) := by
  let f (n : ℕ) : firstIndices := ⟨.inr (false, .inr (List.replicate n false)), trivial⟩
  let g (n : ℕ) : (firstIndicesᶜ : Set GlobalIndex) :=
    ⟨.inr (false, .inl (none, List.replicate n false)), by simp [firstIndices]⟩
  have hf : Function.Injective f := by
    intro x y h
    simpa [f, extractFirstLength] using congrArg (fun z : firstIndices => extractFirstLength z.1) h
  have hg : Function.Injective g := by
    intro x y h
    simpa [g, extractSecondLength] using congrArg (fun z : (firstIndicesᶜ : Set GlobalIndex) => extractSecondLength z.1) h
  have : Infinite (firstIndices : Type) := Infinite.of_injective f hf
  have : Infinite (firstIndicesᶜ : Set GlobalIndex) := Infinite.of_injective g hg
  exact ⟨nonempty_equiv_of_countable, nonempty_equiv_of_countable⟩

#print axioms signNormValues_sup_eq
#print axioms popov_index_enumerations

end PopovDyadic
end

end DyadicMain

section DyadicEndpoint

open MeasureTheory Set Filter ENNReal
open scoped Topology
noncomputable section
namespace PopovDyadic

theorem countable_word (n : ℕ) : Countable (Word n) := by
  induction n with
  | zero => exact inferInstanceAs (Countable Unit)
  | succ n ih =>
    let := ih
    exact inferInstanceAs (Countable (Bool × Word n))

private def wordIndicator : {n : ℕ} → Word n → Word n → ℝ
  | 0, _, _ => 1
  | _ + 1, (b, w), (c, u) => if b = c then wordIndicator w u else 0

private theorem wordIndicator_self {n : ℕ} (w : Word n) : wordIndicator w w = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases w with ⟨b, w⟩
    simp only [wordIndicator, ite_true, ih]

private theorem wordIndicator_cases {n : ℕ} (w u : Word n) :
    wordIndicator w u = 0 ∨ wordIndicator w u = 1 := by
  induction n with
  | zero => exact Or.inr rfl
  | succ n ih =>
    rcases w with ⟨b, w⟩
    rcases u with ⟨c, u⟩
    by_cases h : b = c
    · simpa only [wordIndicator, ite_eq_left h] using ih w u
    · simp only [wordIndicator, ite_eq_right h, true_or]

private theorem wordMean_indicator {n : ℕ} (w : Word n) :
    wordMean (wordIndicator w) = (1 / 2 : ℝ) ^ n := by
  induction n with
  | zero => change (1 : ℝ) = (1 / 2 : ℝ) ^ 0; norm_num
  | succ n ih =>
    rcases w with ⟨b, w⟩
    cases b <;> simp only [wordMean, wordIndicator, Bool.false_eq_true, Bool.true_eq_false,
      ↓reduceIte, wordMean_const, ih, add_zero, zero_add, pow_succ] <;> ring

def verticalStrip {n : ℕ} (w : Word n) : Set (ℝ × ℝ) :=
  {xy | wordIndicator w (wordAt n xy.1) = 1}

theorem verticalStrip_measurable {n : ℕ} (w : Word n) :
    MeasurableSet (verticalStrip w) :=
  ((measurable_eval_word (wordIndicator w)).comp measurable_fst) (measurableSet_singleton 1)

theorem verticalStrip_measure {n : ℕ} (w : Word n) :
    squareVolume (verticalStrip w) = (1 / 2 : ℝ≥0∞) ^ n := by
  classical
  have hI := integral_eval_words (fun u (_ : Word 0) => wordIndicator w u)
  simp only [wordMean_const, wordMean_indicator] at hI
  have he : (fun xy : ℝ × ℝ => wordIndicator w (wordAt n xy.1)) =
      (verticalStrip w).indicator (fun _ => (1 : ℝ)) := by
    funext xy
    rcases wordIndicator_cases w (wordAt n xy.1) with h | h <;>
      simp [h, verticalStrip]
  rw [he] at hI
  change (∫ xy, (verticalStrip w).indicator (1 : ℝ × ℝ → ℝ) xy ∂squareVolume) = _ at hI
  rw [integral_indicator_one (verticalStrip_measurable w)] at hI
  rw [← ofReal_measureReal (μ := squareVolume) (s := verticalStrip w), hI,
    ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  norm_num [ENNReal.ofReal_div_of_pos]

/-- Lebesgue identity on the square cannot be represented by an integrable joint kernel.
It already suffices to reproduce all indicators of vertical dyadic strips. -/
theorem no_integrable_identity_kernel (K : (ℝ × ℝ) × (ℝ × ℝ) → ℝ)
    (hK : Integrable K (squareVolume.prod squareVolume))
    (hId : ∀ n (w : Word n), ∀ᵐ y ∂squareVolume,
      (∫ x in verticalStrip w, K (x, y) ∂squareVolume) =
        (verticalStrip w).indicator (fun _ => (1 : ℝ)) y) :
    False := by
  classical
  let (n : ℕ) : Countable (Word n) := countable_word n
  have hAll : ∀ᵐ y ∂squareVolume, ∀ n (w : Word n),
      (∫ x in verticalStrip w, K (x, y) ∂squareVolume) =
        (verticalStrip w).indicator (fun _ => (1 : ℝ)) y :=
    ae_all_iff.mpr fun n => ae_all_iff.mpr fun w => hId n w
  have hBoth : ∀ᵐ y ∂squareVolume,
      Integrable (fun x => K (x, y)) squareVolume ∧
      ∀ n (w : Word n), (∫ x in verticalStrip w, K (x, y) ∂squareVolume) =
        (verticalStrip w).indicator (fun _ => (1 : ℝ)) y :=
    hK.prod_left_ae.and hAll
  obtain ⟨y, hInt, hy⟩ := hBoth.exists
  let D (n : ℕ) := verticalStrip (wordAt n y.1)
  have hD : Tendsto (squareVolume ∘ D) atTop (𝓝 0) := by
    have he : squareVolume ∘ D = (fun n => (1 / 2 : ℝ≥0∞) ^ n) :=
      funext fun n => verticalStrip_measure (wordAt n y.1)
    rw [he]
    exact ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
  have hLim := hInt.tendsto_setIntegral_nhds_zero hD
  have hEq (n : ℕ) : (∫ x in D n, K (x, y) ∂squareVolume) = 1 := by
    rw [hy n (wordAt n y.1)]
    exact indicator_of_mem (wordIndicator_self (wordAt n y.1)) _
  simp_rw [hEq] at hLim
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hLim)

#print axioms no_integrable_identity_kernel

end PopovDyadic
end

end DyadicEndpoint

section DyadicEndpointDual

open MeasureTheory Set Filter ENNReal
open scoped Topology Classical
noncomputable section
namespace PopovEndpoint

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]

local instance : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩

def indicatorL1 (s : Set X) (hs : MeasurableSet s) : Lp ℝ 1 μ :=
  indicatorConstLp 1 hs (measure_ne_top μ s) 1

theorem indicatorL1_norm (s : Set X) (hs : MeasurableSet s) :
    ‖indicatorL1 μ s hs‖ = μ.real s := by
  simp [indicatorL1, norm_indicatorConstLp one_ne_zero ENNReal.one_ne_top]

theorem indicatorL1_ae (s : Set X) (hs : MeasurableSet s) :
    ⇑(indicatorL1 μ s hs) =ᵐ[μ] s.indicator (fun _ => (1 : ℝ)) :=
  indicatorConstLp_coeFn

private theorem indicatorL1_hasSum (s : ℕ → Set X) (hs : ∀ i, MeasurableSet (s i))
    (hd : Pairwise (fun i j => Disjoint (s i) (s j))) :
    HasSum (fun i => indicatorL1 μ (s i) (hs i)) (indicatorL1 μ (⋃ i, s i) (MeasurableSet.iUnion hs)) := by
  let a : ℕ → Lp ℝ 1 μ := fun i => indicatorL1 μ (s i) (hs i)
  have ha (i : ℕ) : ‖a i‖ₑ = μ (s i) := by
    rw [← ofReal_norm, indicatorL1_norm, ofReal_measureReal]
  have hfin : (∑' i, ‖a i‖ₑ) ≠ ∞ := by
    simp_rw [ha]
    rw [← measure_iUnion hd hs]
    exact measure_ne_top _ _
  have hsum : HasSum a (∑' i, a i) := (Summable.of_eNorm hfin).hasSum
  have hgoal : (∑' i, a i) = indicatorL1 μ (⋃ i, s i) (MeasurableSet.iUnion hs) := by
    apply Lp.ext
    filter_upwards [Lp.hasSum_coeFn_tsum hfin,
      ae_all_iff.mpr (fun i => indicatorL1_ae μ (s i) (hs i)),
      indicatorL1_ae μ (⋃ i, s i) (MeasurableSet.iUnion hs)] with x hlim hterm hunion
    rw [hunion]
    have h : HasSum (fun i => (s i).indicator (fun _ => (1 : ℝ)) x)
        ((⋃ i, s i).indicator (fun _ => (1 : ℝ)) x) := by
      by_cases hx : x ∈ ⋃ i, s i
      · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx
        have hh : HasSum (fun i => (s i).indicator (fun _ => (1 : ℝ)) x)
            ((s j).indicator (fun _ => (1 : ℝ)) x) :=
          hasSum_single j fun i hi => indicator_of_notMem
            (fun hi' => Set.disjoint_left.mp (hd hi) hi' hj) _
        rw [indicator_of_mem hj] at hh
        simpa only [indicator_of_mem hx] using hh
      · have hz (i : ℕ) : x ∉ s i := fun hh => hx (Set.mem_iUnion.mpr ⟨i, hh⟩)
        simp only [indicator_of_notMem hx, indicator_of_notMem (hz _), hasSum_zero]
    have hfun : (fun i => a i x) = (fun i => (s i).indicator (fun _ => (1 : ℝ)) x) :=
      funext hterm
    rw [hfun] at hlim
    exact hlim.unique h
  exact hgoal ▸ hsum

def inducedSignedMeasure (L : Lp ℝ 1 μ →L[ℝ] ℝ) : SignedMeasure X where
  measureOf' s := if hs : MeasurableSet s then L (indicatorL1 μ s hs) else 0
  empty' := by
    rw [dite_eq_left MeasurableSet.empty]
    have h : indicatorL1 μ ∅ MeasurableSet.empty = 0 := by
      apply norm_eq_zero.mp
      simp [indicatorL1_norm]
    simp [h]
  not_measurable' _ h := dite_eq_right h
  m_iUnion' s hM hD := by
    simp only [dite_eq_left (hM _), dite_eq_left (MeasurableSet.iUnion hM)]
    exact L.hasSum (indicatorL1_hasSum μ s hM hD)

theorem inducedSignedMeasure_apply (L : Lp ℝ 1 μ →L[ℝ] ℝ) {s : Set X}
    (hs : MeasurableSet s) : inducedSignedMeasure μ L s = L (indicatorL1 μ s hs) := by
  change (if hs : MeasurableSet s then L (indicatorL1 μ s hs) else 0) = _
  rw [dite_eq_left hs]

theorem inducedSignedMeasure_ac (L : Lp ℝ 1 μ →L[ℝ] ℝ) :
    inducedSignedMeasure μ L ≪ᵥ μ.toENNRealVectorMeasure := by
  intro s hs
  by_cases hm : MeasurableSet s
  · rw [Measure.toENNRealVectorMeasure_apply_measurable hm] at hs
    rw [inducedSignedMeasure_apply μ L hm]
    have hz : indicatorL1 μ s hm = 0 := by
      apply norm_eq_zero.mp
      simp [indicatorL1_norm, measureReal_def, hs]
    simp [hz]
  · exact VectorMeasure.not_measurable _ hm

/-- On a finite measure space, a continuous functional on real L¹ is represented on
the indicator functions by an integrable Radon–Nikodym density. -/
theorem l1_functional_on_indicators (L : Lp ℝ 1 μ →L[ℝ] ℝ) :
    ∃ g : X → ℝ, Measurable g ∧ Integrable g μ ∧
      ∀ s (hs : MeasurableSet s), L (indicatorL1 μ s hs) = ∫ x in s, g x ∂μ := by
  let ν := inducedSignedMeasure μ L
  let g := ν.rnDeriv μ
  have hg : Integrable g μ := ν.integrable_rnDeriv μ
  refine ⟨g, ν.measurable_rnDeriv μ, hg, fun s hs => ?_⟩
  have h := ν.withDensityᵥ_rnDeriv_eq μ (inducedSignedMeasure_ac μ L)
  rw [← inducedSignedMeasure_apply μ L hs, ← show μ.withDensityᵥ g = inducedSignedMeasure μ L from h]
  exact withDensityᵥ_apply hg hs

#print axioms l1_functional_on_indicators

end PopovEndpoint
end

end DyadicEndpointDual

section DyadicEndpointSigns

open Set
noncomputable section
namespace PopovDyadic

private theorem wordMean_nonneg_endpoint {n : ℕ} {f : Word n → ℝ}
    (h : ∀ w, 0 ≤ f w) : 0 ≤ wordMean f := by
  rw [← wordMean_const (n := n) 0]
  exact wordMean_mono h

/-- Cauchy–Schwarz for a finite fair-sign average. -/
theorem rademacher_l1_upper {n : ℕ} (a : Fin n → ℝ) :
    wordMean (fun w => |rademacherSum a w|) ≤ Real.sqrt (energy a) := by
  let u := wordMean (fun w => |rademacherSum a w|)
  have hu : 0 ≤ u := wordMean_nonneg_endpoint (fun _ => abs_nonneg _)
  have h := (wordMean_jensen (convexOn_rpow (by norm_num : (1 : ℝ) ≤ 2))
    (fun w => |rademacherSum a w|) (fun w => mem_Ici.mpr (abs_nonneg _))).2
  simp only [Real.rpow_two, sq_abs, wordMean_rademacher_square] at h
  have hs := Real.sq_sqrt (energy_nonneg a)
  change u ≤ _
  nlinarith [Real.sqrt_nonneg (energy a)]

private theorem square_le_linear_plus_fourth {M x : ℝ} (hM : 0 < M) (hx : 0 ≤ x) :
    x ^ 2 ≤ M * x + x ^ 4 / M ^ 2 := by
  rcases le_total x M with h | h
  · have ht : x * x ≤ M * x := mul_le_mul_of_nonneg_right h hx
    nlinarith [show 0 ≤ x ^ 4 / M ^ 2 by positivity]
  · have ht : x ^ 2 * M ^ 2 ≤ x ^ 4 := by
      calc
        _ ≤ x ^ 2 * x ^ 2 := by gcongr
        _ = _ := by ring
    exact ((le_div_iff₀ (sq_pos_of_pos hM)).2 ht).trans
      (le_add_of_nonneg_left (mul_nonneg hM.le hx))

/-- A nonsharp lower Khintchine estimate at the endpoint exponent one. -/
theorem rademacher_l1_lower {n : ℕ} (a : Fin n → ℝ) :
    Real.sqrt (energy a) ≤
      2 * Real.sqrt (100 * Real.exp (1 / 2)) * wordMean (fun w => |rademacherSum a w|) := by
  let C : ℝ := 50 * Real.exp (1 / 2)
  let e := energy a
  let R := rademacherSum a
  let u := wordMean (fun w => |R w|)
  have hC : 0 < C := by dsimp [C]; positivity
  have he : 0 ≤ e := energy_nonneg a
  have hu : 0 ≤ u := wordMean_nonneg_endpoint (fun _ => abs_nonneg _)
  have hc : 2 * C = 100 * Real.exp (1 / 2) := by dsimp [C]; ring
  rw [← hc]
  change Real.sqrt e ≤ 2 * Real.sqrt (2 * C) * u
  by_cases hz : e = 0
  · rw [hz, Real.sqrt_zero]
    positivity
  · have he' : 0 < e := lt_of_le_of_ne he (Ne.symm hz)
    let M := Real.sqrt (2 * C * e)
    have hM : 0 < M := Real.sqrt_pos_of_pos (by positivity)
    have hMsq : M ^ 2 = 2 * C * e := Real.sq_sqrt (by positivity)
    have h4 : wordMean (fun w => |R w| ^ 4) ≤ C * e ^ 2 := by
      have h := rademacher_upper (p := (4 : ℝ)) (m := 4) (by norm_num) (by norm_num) a
      norm_num [Real.rpow_natCast] at h
      simpa [R, C, e] using h
    have h := wordMean_mono (fun w => square_le_linear_plus_fourth hM (abs_nonneg (R w)))
    simp only [sq_abs, R, wordMean_rademacher_square, wordMean_add] at h
    rw [show (fun w => |rademacherSum a w| ^ 4 / M ^ 2) =
      (fun w => (M ^ 2)⁻¹ * |R w| ^ 4) by funext w; rw [div_eq_inv_mul],
      wordMean_mul, wordMean_mul] at h
    change e ≤ M * u + (M ^ 2)⁻¹ * wordMean (fun w => |R w| ^ 4) at h
    have hterm : (M ^ 2)⁻¹ * (C * e ^ 2) = e / 2 := by
      rw [hMsq]
      field_simp [hC.ne', he'.ne']
    have hhalf : e / 2 ≤ M * u := by
      have hh := h.trans (add_le_add_right (mul_le_mul_of_nonneg_left h4 (by positivity)) _)
      rw [hterm] at hh
      linarith
    have hr : 0 < Real.sqrt e := Real.sqrt_pos_of_pos he'
    apply (mul_le_mul_iff_right₀ hr).mp
    rw [show Real.sqrt e * Real.sqrt e = e by rw [← pow_two, Real.sq_sqrt he]]
    have hMFactor : M = Real.sqrt (2 * C) * Real.sqrt e := by
      unfold M
      rw [Real.sqrt_mul (by positivity)]
    rw [hMFactor] at hhalf
    nlinarith

#print axioms rademacher_l1_upper
#print axioms rademacher_l1_lower

end PopovDyadic
end

end DyadicEndpointSigns

section DyadicKernelBounds

open MeasureTheory Set Filter ENNReal
open scoped Topology
noncomputable section
namespace PopovEndpoint

/-- A uniform bound on the integrals of a vector-valued function over measurable sets
bounds the norm of the integrand almost everywhere. -/
theorem ae_norm_le_of_setIntegral_bound {X V : Type*} [MeasurableSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {μ : Measure X} [IsFiniteMeasure μ] {f : X → V} {C : ℝ} (hf : Integrable f μ)
    (hBound : ∀ s : Set X, MeasurableSet s → ‖∫ x in s, f x ∂μ‖ ≤ C * μ.real s) :
    ∀ᵐ x ∂μ, ‖f x‖ ≤ C := by
  obtain ⟨t, ⟨d, hdCount, hdDense⟩, ht⟩ := hf.aestronglyMeasurable.isSeparable_ae_range
  have : Encodable d := hdCount.toEncodable
  choose L hL hEq using fun x : d => exists_dual_vector'' ℝ (x : V)
  have hDual (y : d) : ∀ᵐ x ∂μ, L y (f x) ≤ C := by
    apply ae_le_of_forall_setIntegral_le ((L y).integrable_comp hf) (integrable_const _)
    intro s hs _
    rw [(L y).integral_comp_comm hf.integrableOn, setIntegral_const, smul_eq_mul, mul_comm (μ.real s)]
    exact (le_abs_self _).trans (((L y).le_of_opNorm_le (hL y) _).trans (by
      rw [one_mul]
      exact hBound s hs))
  filter_upwards [ht, ae_all_iff.mpr hDual] with x hx hxd
  apply _root_.le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨y, hyd, hdist⟩ := Metric.mem_closure_iff.mp (hdDense hx) (ε / 2) (by positivity)
  let a : d := ⟨y, hyd⟩
  have hdist' : ‖f x - y‖ < ε / 2 := by simpa only [dist_eq_norm] using hdist
  have hdiff : L a (y - f x) ≤ ‖f x - y‖ := by
    rw [norm_sub_rev]
    have h := ContinuousLinearMap.le_of_opNorm_le (L a) (hL a) (y - f x)
    exact (le_abs_self _).trans (by simpa only [one_mul, Real.norm_eq_abs] using h)
  have hval : ‖y‖ = L a (f x) + L a (y - f x) := by
    rw [← map_add, add_sub_cancel]
    exact (hEq a).symm
  exact (norm_le_insert' (f x) y).trans (by linarith [hxd a])

namespace BasisKernel

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (b : UnconditionalSchauderBasis ℕ ℝ V)

def signedProj (A : Finset ℕ) (σ : ℕ → Bool) : V →L[ℝ] V := by
  classical
  exact b.proj (A.filter fun i => σ i = true) - b.proj (A.filter fun i => σ i = false)

theorem signedProj_eq_sum (A : Finset ℕ) (σ : ℕ → Bool) (x : V) :
    signedProj b A σ x = ∑ i ∈ A, (PopovCompletion.sign (σ i) * b.coord i x) • b.basis i := by
  classical
  simp only [signedProj, sub_apply, GeneralSchauderBasis.proj_apply,
    Finset.sum_filter, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases σ i <;> simp [PopovCompletion.sign]

theorem signedProj_bound {C : ℝ} (hC : ∀ A : Finset ℕ, ‖b.proj A‖ ≤ C)
    (A : Finset ℕ) (σ : ℕ → Bool) (x : V) :
    ‖signedProj b A σ x‖ ≤ (2 * C) * ‖x‖ := by
  classical
  unfold signedProj
  rw [sub_apply]
  refine (norm_sub_le _ _).trans ?_
  have h₁ := (b.proj (A.filter fun i => σ i = true)).le_of_opNorm_le
    (hC (A.filter fun i => σ i = true)) x
  have h₂ := (b.proj (A.filter fun i => σ i = false)).le_of_opNorm_le
    (hC (A.filter fun i => σ i = false)) x
  nlinarith

theorem signedProj_finiteExpansion (A : Finset ℕ) (σ : ℕ → Bool) (c : ℕ → ℝ) :
    signedProj b A σ (∑ i ∈ A, c i • b.basis i) =
      ∑ i ∈ A, (PopovCompletion.sign (σ i) * c i) • b.basis i := by
  classical
  rw [signedProj_eq_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have h : b.coord i (∑ j ∈ A, c j • b.basis j) = c i := by
    simp only [map_sum, map_smul, b.ortho, Pi.single_apply, smul_eq_mul]
    rw [Finset.sum_eq_single_of_mem i hi]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
  rw [h]

end BasisKernel

namespace BasisKernel

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

local instance : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩

def signedKernelVector (b : UnconditionalSchauderBasis ℕ ℝ (Lp ℝ 1 μ))
    (g : ℕ → X → ℝ) (A : Finset ℕ) (σ : ℕ → Bool) (x : X) : Lp ℝ 1 μ :=
  ∑ i ∈ A, (PopovCompletion.sign (σ i) * g i x) • b.basis i

theorem ae_signedKernelVector_bound
    (b : UnconditionalSchauderBasis ℕ ℝ (Lp ℝ 1 μ))
    (g : ℕ → X → ℝ) (hg : ∀ i, Integrable (g i) μ)
    (hRep : ∀ i s (hs : MeasurableSet s), b.coord i (indicatorL1 μ s hs) = ∫ x in s, g i x ∂μ)
    {C : ℝ} (hC : ∀ A : Finset ℕ, ‖b.proj A‖ ≤ C)
    (A : Finset ℕ) (σ : ℕ → Bool) :
    ∀ᵐ x ∂μ, ‖signedKernelVector b g A σ x‖ ≤ 2 * C := by
  have hInt (i : ℕ) : Integrable
      (fun x => (PopovCompletion.sign (σ i) * g i x) • b.basis i) μ :=
    ((hg i).const_mul _).smul_const _
  apply ae_norm_le_of_setIntegral_bound (f := signedKernelVector b g A σ)
    (integrable_finsetSum A (fun i _ => hInt i))
  intro s hs
  have hID : (∫ x in s, signedKernelVector b g A σ x ∂μ) =
      signedProj b A σ (indicatorL1 μ s hs) := by
    unfold signedKernelVector
    rw [integral_finsetSum A (fun i _ => (hInt i).integrableOn), signedProj_eq_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_smul_const, integral_const_mul, hRep i s hs]
  rw [hID, ← indicatorL1_norm μ s hs]
  exact signedProj_bound b hC A σ _

theorem finiteExpansion_norm_le_signed {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (b : UnconditionalSchauderBasis ℕ ℝ V)
    {C : ℝ} (hC : ∀ A : Finset ℕ, ‖b.proj A‖ ≤ C)
    (A : Finset ℕ) (σ : ℕ → Bool) (a : ℕ → ℝ) :
    ‖∑ i ∈ A, a i • b.basis i‖ ≤
      (2 * C) * ‖∑ i ∈ A, (PopovCompletion.sign (σ i) * a i) • b.basis i‖ := by
  have h := signedProj_bound b hC A σ (∑ i ∈ A, (PopovCompletion.sign (σ i) * a i) • b.basis i)
  rw [signedProj_finiteExpansion] at h
  have hE : (∑ i ∈ A, (PopovCompletion.sign (σ i) * (PopovCompletion.sign (σ i) * a i)) • b.basis i) =
      ∑ i ∈ A, a i • b.basis i := by
    apply Finset.sum_congr rfl
    intro i _
    cases σ i <;> simp [PopovCompletion.sign]
  rwa [hE] at h

end BasisKernel

#print axioms ae_norm_le_of_setIntegral_bound
#print axioms BasisKernel.ae_signedKernelVector_bound
#print axioms BasisKernel.finiteExpansion_norm_le_signed

end PopovEndpoint
end

end DyadicKernelBounds

section DyadicKernelSquares

open MeasureTheory Set Filter Finset
open scoped Topology ENNReal
noncomputable section
namespace PopovDyadic

theorem wordMean_integral {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {n : ℕ} (f : Word n → X → ℝ) (hf : ∀ w, Integrable (f w) μ) :
    Integrable (fun x => wordMean (fun w => f w x)) μ ∧
      (∫ x, wordMean (fun w => f w x) ∂μ) = wordMean (fun w => ∫ x, f w x ∂μ) := by
  induction n with
  | zero => exact ⟨hf (), rfl⟩
  | succ n ih =>
    obtain ⟨hL, hLI⟩ := ih (fun w => f (false, w)) (fun w => hf (false, w))
    obtain ⟨hR, hRI⟩ := ih (fun w => f (true, w)) (fun w => hf (true, w))
    refine ⟨(hL.add hR).div_const _, ?_⟩
    simp only [wordMean]
    rw [integral_div, integral_add hL hR, hLI, hRI]

end PopovDyadic

namespace PopovEndpoint
namespace BasisKernel

open PopovDyadic

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
local instance : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩

def signsOfWord {n : ℕ} (w : Word n) (i : ℕ) : Bool :=
  if h : i < n then decide (wordSign w ⟨i, h⟩ = 1) else true

private theorem signsOfWord_eq {n : ℕ} (w : Word n) (i : Fin n) :
    PopovCompletion.sign (signsOfWord w i) = wordSign w i := by
  rcases wordSign_cases w i with h | h <;> norm_num [signsOfWord, i.isLt, h, PopovCompletion.sign]

def sumVector (b : UnconditionalSchauderBasis ℕ ℝ (Lp ℝ 1 μ))
    (n : ℕ) (a : ℕ → ℝ) : Lp ℝ 1 μ :=
  ∑ i ∈ range n, a i • b.basis i

def sumFunction (b : UnconditionalSchauderBasis ℕ ℝ (Lp ℝ 1 μ))
    (n : ℕ) (a : ℕ → ℝ) (y : X) : ℝ :=
  ∑ i ∈ range n, a i * b.basis i y

def scalarCoefficients (b : UnconditionalSchauderBasis ℕ ℝ (Lp ℝ 1 μ))
    (n : ℕ) (a : ℕ → ℝ) (y : X) : Fin n → ℝ :=
  fun i => a i * b.basis i y

def squareFunction (b : UnconditionalSchauderBasis ℕ ℝ (Lp ℝ 1 μ))
    (n : ℕ) (a : ℕ → ℝ) (y : X) : ℝ :=
  Real.sqrt (energy (scalarCoefficients b n a y))

theorem sumVector_ae (b : UnconditionalSchauderBasis ℕ ℝ (Lp ℝ 1 μ)) (n : ℕ) (a : ℕ → ℝ) :
    ⇑(sumVector b n a) =ᵐ[μ] sumFunction b n a := by
  have hTerm (i : ℕ) : ⇑(a i • b.basis i) =ᵐ[μ] (fun y => a i * b.basis i y) :=
    Lp.coeFn_smul (a i) (b.basis i)
  filter_upwards [Lp.coeFn_fun_finsetSum (range n) (fun i => a i • b.basis i),
    ae_all_iff.mpr hTerm] with y hsum h
  change (∑ i ∈ range n, a i • b.basis i : Lp ℝ 1 μ) y = _
  rw [hsum]
  exact Finset.sum_congr rfl (fun i _ => h i)

theorem sumFunction_integrable (b : UnconditionalSchauderBasis ℕ ℝ (Lp ℝ 1 μ)) (n : ℕ) (a : ℕ → ℝ) :
    Integrable (sumFunction b n a) μ :=
  (L1.integrable_coeFn (sumVector b n a)).congr (sumVector_ae b n a)

theorem sumVector_norm (b : UnconditionalSchauderBasis ℕ ℝ (Lp ℝ 1 μ)) (n : ℕ) (a : ℕ → ℝ) :
    ‖sumVector b n a‖ = ∫ y, |sumFunction b n a y| ∂μ := by
  rw [L1.norm_eq_integral_norm]
  exact integral_congr_ae ((sumVector_ae b n a).mono fun y hy => by simp [hy, Real.norm_eq_abs])

theorem sumFunction_word_eq (b : UnconditionalSchauderBasis ℕ ℝ (Lp ℝ 1 μ)) {n : ℕ}
    (a : ℕ → ℝ) (w : Word n) (y : X) :
    sumFunction b n (fun i => PopovCompletion.sign (signsOfWord w i) * a i) y =
      rademacherSum (scalarCoefficients b n a y) w := by
  unfold sumFunction scalarCoefficients
  rw [rademacherSum_eq_sum, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  change (PopovCompletion.sign (signsOfWord w i) * a i) * b.basis i y =
    wordSign w i * (a i * b.basis i y)
  rw [signsOfWord_eq]
  ring

theorem squareFunction_le_average_abs (b : UnconditionalSchauderBasis ℕ ℝ (Lp ℝ 1 μ))
    (n : ℕ) (a : ℕ → ℝ) (y : X) :
    squareFunction b n a y ≤
      (2 * Real.sqrt (100 * Real.exp (1 / 2))) *
        wordMean (fun w : Word n => |sumFunction b n (fun i => PopovCompletion.sign (signsOfWord w i) * a i) y|) := by
  simp only [squareFunction, sumFunction_word_eq]
  exact rademacher_l1_lower _

theorem average_abs_le_squareFunction (b : UnconditionalSchauderBasis ℕ ℝ (Lp ℝ 1 μ))
    (n : ℕ) (a : ℕ → ℝ) (y : X) :
    wordMean (fun w : Word n => |sumFunction b n (fun i => PopovCompletion.sign (signsOfWord w i) * a i) y|) ≤
      squareFunction b n a y := by
  simp only [squareFunction, sumFunction_word_eq]
  exact rademacher_l1_upper _

theorem integral_squareFunction_le_average_norm
    (b : UnconditionalSchauderBasis ℕ ℝ (Lp ℝ 1 μ))
    (n : ℕ) (a : ℕ → ℝ) (hSq : Integrable (squareFunction b n a) μ) :
    (∫ y, squareFunction b n a y ∂μ) ≤ (2 * Real.sqrt (100 * Real.exp (1 / 2))) *
      wordMean (fun w : Word n => ‖sumVector b n (fun i => PopovCompletion.sign (signsOfWord w i) * a i)‖) := by
  let f (w : Word n) (y : X) := |sumFunction b n (fun i => PopovCompletion.sign (signsOfWord w i) * a i) y|
  obtain ⟨hInt, hEq⟩ := wordMean_integral μ f (fun w => (sumFunction_integrable b n _).abs)
  refine (integral_mono hSq (hInt.const_mul _) (squareFunction_le_average_abs b n a)).trans_eq ?_
  rw [integral_const_mul, hEq]
  congr 1
  apply congrArg wordMean
  funext w
  exact (sumVector_norm b n _).symm

theorem sumVector_norm_le_integral_squareFunction
    (b : UnconditionalSchauderBasis ℕ ℝ (Lp ℝ 1 μ))
    {C : ℝ} (hC₀ : 0 ≤ C) (hC : ∀ A : Finset ℕ, ‖b.proj A‖ ≤ C)
    (n : ℕ) (a : ℕ → ℝ) (hSq : Integrable (squareFunction b n a) μ) :
    ‖sumVector b n a‖ ≤ (2 * C) * ∫ y, squareFunction b n a y ∂μ := by
  let f (w : Word n) (y : X) := |sumFunction b n (fun i => PopovCompletion.sign (signsOfWord w i) * a i) y|
  obtain ⟨hInt, hEq⟩ := wordMean_integral μ f (fun w => (sumFunction_integrable b n _).abs)
  have hle : ‖sumVector b n a‖ ≤ wordMean (fun w : Word n =>
      (2 * C) * ‖sumVector b n (fun i => PopovCompletion.sign (signsOfWord w i) * a i)‖) := by
    nth_rw 1 [← wordMean_const (n := n) ‖sumVector b n a‖]
    exact wordMean_mono fun w => finiteExpansion_norm_le_signed b hC (range n) (signsOfWord w) a
  rw [wordMean_mul] at hle
  refine hle.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  simp_rw [sumVector_norm]
  rw [← hEq]
  exact integral_mono hInt hSq (average_abs_le_squareFunction b n a)

#print axioms integral_squareFunction_le_average_norm
#print axioms sumVector_norm_le_integral_squareFunction

end BasisKernel
end PopovEndpoint
end

end DyadicKernelSquares

section DyadicKernelConvergence

open MeasureTheory Set Filter Finset
open scoped Topology ENNReal
noncomputable section
namespace PopovEndpoint
namespace BasisKernel

open PopovDyadic

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
local instance : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩

variable (b : UnconditionalSchauderBasis ℕ ℝ (Lp ℝ 1 μ)) (g : ℕ → X → ℝ)

def kernelTerm (i : ℕ) (z : X × X) : ℝ := g i z.1 * b.basis i z.2

def kernel (n : ℕ) (z : X × X) : ℝ := ∑ i ∈ range n, kernelTerm b g i z

def kernelSquare (n : ℕ) (z : X × X) : ℝ :=
  Real.sqrt (∑ i ∈ range n, kernelTerm b g i z ^ 2)

def tailCoefficients (n : ℕ) (x : X) (i : ℕ) : ℝ :=
  if n ≤ i then g i x else 0

def kernelSquareTail (n m : ℕ) (z : X × X) : ℝ :=
  squareFunction b m (tailCoefficients g n z.1) z.2

omit [IsFiniteMeasure μ] in
theorem kernelSquare_eq_slice (n : ℕ) (x y : X) :
    kernelSquare b g n (x, y) = squareFunction b n (fun i => g i x) y := by
  simp only [kernelSquare, squareFunction, energy, scalarCoefficients, kernelTerm]
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => (g i x * b.basis i y) ^ 2)]

private theorem sqrt_sum_sq_le (A : Finset ℕ) (a : ℕ → ℝ) :
    Real.sqrt (∑ i ∈ A, a i ^ 2) ≤ ∑ i ∈ A, |a i| := by
  apply (Real.sqrt_le_left (Finset.sum_nonneg fun i _ => abs_nonneg (a i))).2
  simpa only [sq_abs] using Finset.sum_sq_le_sq_sum_of_nonneg (s := A)
    (f := fun i => |a i|) (fun i _ => abs_nonneg (a i))

omit [IsFiniteMeasure μ] in
private theorem kernelTerm_integrable (hg : ∀ i, Integrable (g i) μ) (i : ℕ) :
    Integrable (kernelTerm b g i) (μ.prod μ) :=
  (hg i).mul_prod (L1.integrable_coeFn (b.basis i))

omit [IsFiniteMeasure μ] in
theorem kernel_integrable (hg : ∀ i, Integrable (g i) μ) (n : ℕ) :
    Integrable (kernel b g n) (μ.prod μ) :=
  integrable_finsetSum _ (fun i _ => kernelTerm_integrable b g hg i)

omit [IsFiniteMeasure μ] in
private theorem kernelSquare_integrable (hgM : ∀ i, Measurable (g i)) (hg : ∀ i, Integrable (g i) μ) (n : ℕ) :
    Integrable (kernelSquare b g n) (μ.prod μ) := by
  have hM (i : ℕ) : Measurable (kernelTerm b g i) :=
    ((hgM i).comp measurable_fst).mul ((Lp.stronglyMeasurable (b.basis i)).measurable.comp measurable_snd)
  have hSqM : Measurable (kernelSquare b g n) :=
    (Finset.measurable_sum _ fun i _ => (hM i).pow_const _).sqrt
  apply (integrable_finsetSum (range n) (fun i _ => (kernelTerm_integrable b g hg i).abs)).mono'
    hSqM.aestronglyMeasurable
  exact Eventually.of_forall fun z => by
    unfold kernelSquare
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact sqrt_sum_sq_le _ _

omit [IsFiniteMeasure μ] in
theorem squareFunction_integrable (n : ℕ) (a : ℕ → ℝ) :
    Integrable (squareFunction b n a) μ := by
  have hM (i : ℕ) : Measurable (fun y => a i * b.basis i y) :=
    measurable_const.mul (Lp.stronglyMeasurable (b.basis i)).measurable
  have hSq : squareFunction b n a = fun y => Real.sqrt (∑ i ∈ range n, (a i * b.basis i y) ^ 2) := by
    funext y
    simp only [squareFunction, energy, scalarCoefficients]
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => (a i * b.basis i y) ^ 2)]
  rw [hSq]
  apply (integrable_finsetSum (range n) (fun i _ => ((L1.integrable_coeFn (b.basis i)).const_mul _).abs)).mono'
    ((Finset.measurable_sum _ fun i _ => (hM i).pow_const _).sqrt.aestronglyMeasurable)
  exact Eventually.of_forall fun y => by
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact sqrt_sum_sq_le _ _

theorem kernelSquare_mass_le (hgM : ∀ i, Measurable (g i)) (hg : ∀ i, Integrable (g i) μ)
    (hRep : ∀ i s (hs : MeasurableSet s), b.coord i (indicatorL1 μ s hs) = ∫ x in s, g i x ∂μ)
    {C : ℝ} (hC : ∀ A : Finset ℕ, ‖b.proj A‖ ≤ C) (n : ℕ) :
    (∫ z, kernelSquare b g n z ∂μ.prod μ) ≤
      (2 * Real.sqrt (100 * Real.exp (1 / 2))) * (2 * C) * μ.real univ := by
  let : Countable (Word n) := countable_word n
  have hC₀ : 0 ≤ C := (norm_nonneg (b.proj ∅)).trans (hC ∅)
  have hAll : ∀ᵐ x ∂μ, ∀ w : Word n,
      ‖sumVector b n (fun i => PopovCompletion.sign (signsOfWord w i) * g i x)‖ ≤ 2 * C :=
    ae_all_iff.mpr fun w => ae_signedKernelVector_bound b g hg hRep hC (range n) (signsOfWord w)
  have hInt := kernelSquare_integrable b g hgM hg n
  have hConst : (∫ _ : X, (2 * Real.sqrt (100 * Real.exp (1 / 2))) * (2 * C) ∂μ) =
      ((2 * Real.sqrt (100 * Real.exp (1 / 2))) * (2 * C)) * μ.real univ := by
    rw [integral_const, smul_eq_mul, mul_comm]
  rw [integral_prod _ hInt, ← hConst]
  apply integral_mono_ae hInt.integral_prod_left (integrable_const _)
  filter_upwards [hAll] with x hx
  simp_rw [kernelSquare_eq_slice]
  refine (integral_squareFunction_le_average_norm b n (fun i => g i x)
    (squareFunction_integrable b n _)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← wordMean_const (n := n) (2 * C)]
  exact wordMean_mono hx

private theorem sum_range_tail {A : Type*} [AddCommGroup A] (f : ℕ → A) {n m : ℕ} (hn : n ≤ m) :
    (∑ i ∈ range m, f i) - (∑ i ∈ range n, f i) =
      ∑ i ∈ range m, if n ≤ i then f i else 0 := by
  have hfilter : (range m).filter (fun i => i < n) = range n := by
    ext i
    simp only [mem_filter, Finset.mem_range]
    exact ⟨fun h => h.2, fun h => ⟨h.trans_le hn, h⟩⟩
  have hSm : (∑ i ∈ range m, if i < n then f i else 0) = ∑ i ∈ range n, f i := by
    rw [← sum_filter, hfilter]
  have hadd : (∑ i ∈ range m, f i) =
      (∑ i ∈ range m, if n ≤ i then f i else 0) + ∑ i ∈ range m, if i < n then f i else 0 := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    by_cases h : i < n
    · simp [h, not_le.mpr h]
    · simp [h, le_of_not_gt h]
  rw [hadd, hSm, add_sub_cancel_right]

omit [IsFiniteMeasure μ] in
theorem kernel_sub_eq_tail {n m : ℕ} (hn : n ≤ m) (x y : X) :
    kernel b g m (x, y) - kernel b g n (x, y) =
      sumFunction b m (tailCoefficients g n x) y := by
  unfold kernel sumFunction
  rw [sum_range_tail _ hn]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : n ≤ i <;> simp [tailCoefficients, kernelTerm, h]

omit [IsFiniteMeasure μ] in
theorem kernelSquareTail_eq_sub {n m : ℕ} (hn : n ≤ m) (z : X × X) :
    kernelSquareTail b g n m z =
      Real.sqrt (kernelSquare b g m z ^ 2 - kernelSquare b g n z ^ 2) := by
  have hEq (l : ℕ) : kernelSquare b g l z ^ 2 = ∑ i ∈ range l, kernelTerm b g i z ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  rw [hEq, hEq, sum_range_tail _ hn]
  unfold kernelSquareTail squareFunction energy scalarCoefficients
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => (tailCoefficients g n z.1 i * b.basis i z.2) ^ 2)]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : n ≤ i <;> simp [tailCoefficients, kernelTerm, h]

#print axioms kernelSquare_mass_le
#print axioms kernelSquareTail_eq_sub


omit [IsFiniteMeasure μ] in
theorem kernelSquare_mono (z : X × X) : Monotone (fun n => kernelSquare b g n z) := by
  intro n m h
  apply Real.sqrt_le_sqrt
  exact Finset.sum_le_sum_of_subset_of_nonneg (range_mono h) (fun i _ _ => sq_nonneg _)

private theorem tail_sqrt_bound {a d t : ℝ} (ha : 0 ≤ a) (h : a ≤ d) (ht : 0 < t) :
    Real.sqrt (d ^ 2 - a ^ 2) ≤ t * (d + a) + (d - a) / (4 * t) := by
  have hs : 0 ≤ t * (d + a) + (d - a) / (4 * t) :=
    add_nonneg (mul_nonneg ht.le (add_nonneg (ha.trans h) ha))
      (div_nonneg (sub_nonneg.mpr h) (by positivity))
  apply (Real.sqrt_le_left hs).2
  calc
    _ = (t * (d + a) + (d - a) / (4 * t)) ^ 2 -
      (t * (d + a) - (d - a) / (4 * t)) ^ 2 := by field_simp [ht.ne']; ring
    _ ≤ _ := sub_le_self _ (sq_nonneg _)

def kernelLp (hg : ∀ i, Integrable (g i) μ) (n : ℕ) : Lp ℝ 1 (μ.prod μ) :=
  ((memLp_one_iff_integrable).2 (kernel_integrable b g hg n)).toLp _

theorem kernelLp_ae (hg : ∀ i, Integrable (g i) μ) (n : ℕ) :
    ⇑(kernelLp b g hg n) =ᵐ[μ.prod μ] kernel b g n :=
  MemLp.coeFn_toLp _

theorem kernelLp_dist (hg : ∀ i, Integrable (g i) μ) (m n : ℕ) :
    dist (kernelLp b g hg m) (kernelLp b g hg n) = ∫ z, |kernel b g m z - kernel b g n z| ∂μ.prod μ := by
  rw [dist_eq_norm, L1.norm_eq_integral_norm]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (kernelLp b g hg m) (kernelLp b g hg n),
    kernelLp_ae b g hg m, kernelLp_ae b g hg n] with z hsub h₁ h₂
  rw [hsub]
  change ‖kernelLp b g hg m z - kernelLp b g hg n z‖ = _
  rw [h₁, h₂, Real.norm_eq_abs]

set_option maxHeartbeats 600000 in
theorem kernelLp_tail_bound
    (hgM : ∀ i, Measurable (g i)) (hg : ∀ i, Integrable (g i) μ)
    {C : ℝ} (hC : ∀ A : Finset ℕ, ‖b.proj A‖ ≤ C)
    {n m : ℕ} (hn : n ≤ m) {t : ℝ} (ht : 0 < t) :
    dist (kernelLp b g hg m) (kernelLp b g hg n) ≤
      (2 * C) * (t * ((∫ z, kernelSquare b g m z ∂μ.prod μ) + ∫ z, kernelSquare b g n z ∂μ.prod μ) +
        ((∫ z, kernelSquare b g m z ∂μ.prod μ) - ∫ z, kernelSquare b g n z ∂μ.prod μ) / (4 * t)) := by
  have hC₀ : 0 ≤ C := (norm_nonneg (b.proj ∅)).trans (hC ∅)
  let U (z : X × X) := t * (kernelSquare b g m z + kernelSquare b g n z) +
    (kernelSquare b g m z - kernelSquare b g n z) / (4 * t)
  let H (z : X × X) := |kernel b g m z - kernel b g n z|
  have hP := kernelSquare_integrable b g hgM hg m
  have hQ := kernelSquare_integrable b g hgM hg n
  have hU : Integrable U (μ.prod μ) :=
    ((hP.add hQ).const_mul t).add ((hP.sub hQ).div_const _)
  have hH : Integrable H (μ.prod μ) := ((kernel_integrable b g hg m).sub (kernel_integrable b g hg n)).abs
  have hw (x : X) : (∫ y, H (x, y) ∂μ) ≤ (2 * C) * ∫ y, U (x, y) ∂μ := by
    let a := tailCoefficients g n x
    have hEq (y : X) : H (x, y) = |sumFunction b m a y| := by
      change |kernel b g m (x, y) - kernel b g n (x, y)| = _
      rw [kernel_sub_eq_tail b g hn]
    simp_rw [hEq, ← sumVector_norm]
    refine (sumVector_norm_le_integral_squareFunction b hC₀ hC m a (squareFunction_integrable b m a)).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hp : Integrable (fun y => kernelSquare b g m (x, y)) μ := by
      simp_rw [kernelSquare_eq_slice]
      exact squareFunction_integrable b m _
    have hq : Integrable (fun y => kernelSquare b g n (x, y)) μ := by
      simp_rw [kernelSquare_eq_slice]
      exact squareFunction_integrable b n _
    have hxy : Integrable (fun y => U (x,y)) μ :=
      ((hp.add hq).const_mul t).add ((hp.sub hq).div_const _)
    apply integral_mono (squareFunction_integrable b m a) hxy
    intro y
    change kernelSquareTail b g n m (x, y) ≤ U (x, y)
    rw [kernelSquareTail_eq_sub b g hn]
    exact tail_sqrt_bound (Real.sqrt_nonneg _) (kernelSquare_mono b g (x,y) hn) ht
  rw [kernelLp_dist]
  change (∫ z, H z ∂μ.prod μ) ≤ _
  calc
    _ = ∫ x, ∫ y, H (x,y) ∂μ ∂μ := integral_prod _ hH
    _ ≤ ∫ x, (2 * C) * (∫ y, U (x,y) ∂μ) ∂μ :=
      integral_mono hH.integral_prod_left (hU.integral_prod_left.const_mul _) hw
    _ = (2 * C) * ∫ z, U z ∂μ.prod μ := by rw [integral_const_mul, integral_prod _ hU]
    _ = _ := by
      unfold U
      have hSplit := integral_add (μ := μ.prod μ) ((hP.add hQ).const_mul t) ((hP.sub hQ).div_const (4 * t))
      simp only [Pi.add_apply, Pi.sub_apply] at hSplit
      rw [hSplit, integral_const_mul, integral_add hP hQ, integral_div, integral_sub hP hQ]

theorem kernelLp_cauchy
    (hgM : ∀ i, Measurable (g i)) (hg : ∀ i, Integrable (g i) μ)
    (hRep : ∀ i s (hs : MeasurableSet s), b.coord i (indicatorL1 μ s hs) = ∫ x in s, g i x ∂μ)
    {C : ℝ} (hC : ∀ A : Finset ℕ, ‖b.proj A‖ ≤ C) :
    CauchySeq (kernelLp b g hg) := by
  let F (n : ℕ) := ∫ z, kernelSquare b g n z ∂μ.prod μ
  let B := (2 * Real.sqrt (100 * Real.exp (1 / 2))) * (2 * C) * μ.real univ
  let D := 2 * C
  have hC₀ : 0 ≤ C := (norm_nonneg (b.proj ∅)).trans (hC ∅)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hF (n : ℕ) : F n ≤ B := kernelSquare_mass_le b g hgM hg hRep hC n
  have hMono : Monotone F := fun n m hn => integral_mono
    (kernelSquare_integrable b g hgM hg n) (kernelSquare_integrable b g hgM hg m)
    (fun z => kernelSquare_mono b g z hn)
  have hCauchy : CauchySeq F := (tendsto_atTop_ciSup hMono ⟨B, by rintro _ ⟨n, rfl⟩; exact hF n⟩).cauchySeq
  rw [Metric.cauchySeq_iff] at hCauchy ⊢
  intro ε hε
  let t := (ε / 4) / (D * (2 * B) + 1)
  have ht : 0 < t := by dsimp [t]; positivity
  let η := ε * t / (D + 1)
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨N, hN⟩ := hCauchy η hη
  refine ⟨N, fun m hm n hn => ?_⟩
  have hordered (m n : ℕ) (hm : N ≤ m) (hn' : N ≤ n) (h : n ≤ m) :
      dist (kernelLp b g hg m) (kernelLp b g hg n) < ε := by
    have hdist : |F m - F n| < η := by simpa only [Real.dist_eq] using hN m hm n hn'
    have hs : F m - F n ≤ η := (le_abs_self _).trans hdist.le
    have hs' := kernelLp_tail_bound b g hgM hg hC h ht
    change dist (kernelLp b g hg m) (kernelLp b g hg n) ≤
      D * (t * (F m + F n) + (F m - F n) / (4 * t)) at hs'
    have hBnd :
        D * (t * (F m + F n) + (F m - F n) / (4 * t)) ≤
          D * (t * (2 * B) + η / (4 * t)) := by
      apply mul_le_mul_of_nonneg_left _ hD
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left (by linarith [hF m, hF n]) ht.le
      · exact div_le_div_of_nonneg_right hs (by positivity)
    have h₁ : D * t * (2 * B) ≤ ε / 4 := by
      have hb : 0 < D * (2 * B) + 1 := by positivity
      dsimp [t]
      have hh := (div_le_iff₀ hb).2 (by linarith : D * (2 * B) ≤ 1 * (D * (2 * B) + 1))
      calc
        _ = (ε / 4) * (D * (2 * B) / (D * (2 * B) + 1)) := by ring
        _ ≤ ε / 4 * 1 := mul_le_mul_of_nonneg_left hh (by positivity)
        _ = _ := mul_one _
    have h₂ : D * (η / (4 * t)) ≤ ε / 4 := by
      have hb : 0 < D + 1 := by positivity
      have hh := (div_le_iff₀ hb).2 (by linarith : D ≤ 1 * (D + 1))
      calc
        _ = (ε / 4) * (D / (D + 1)) := by dsimp [η]; field_simp [ht.ne', hb.ne']
        _ ≤ ε / 4 * 1 := mul_le_mul_of_nonneg_left hh (by positivity)
        _ = _ := mul_one _
    exact (hs'.trans hBnd).trans_lt (by nlinarith)
  rcases le_total n m with h | h
  · exact hordered m n hm hn h
  · rw [dist_comm]
    exact hordered n m hn hm h

#print axioms kernelLp_cauchy

end BasisKernel
end PopovEndpoint
end

end DyadicKernelConvergence

section DyadicKernelSections

open MeasureTheory Set Filter ENNReal
open scoped Topology
noncomputable section
namespace PopovEndpoint

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]

local instance : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩

private theorem restrict_prod_le (s : Set X) : (μ.restrict s).prod μ ≤ μ.prod μ :=
  Measure.prod_mono Measure.restrict_le_self le_rfl

private theorem restrict_integrable (s : Set X) (F : Lp ℝ 1 (μ.prod μ)) :
    Integrable (⇑F) ((μ.restrict s).prod μ) :=
  (L1.integrable_coeFn F).mono_measure (restrict_prod_le μ s)

theorem prod_ae_left_section {F G : X × X → ℝ} (h : F =ᵐ[μ.prod μ] G) (s : Set X) :
    ∀ᵐ y ∂μ, (fun x => F (x, y)) =ᵐ[μ.restrict s] fun x => G (x, y) := by
  have hR : F =ᵐ[(μ.restrict s).prod μ] G := ae_mono (restrict_prod_le μ s) h
  exact Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae_eq_comp hR)

def sectionIntegralLp (s : Set X) (F : Lp ℝ 1 (μ.prod μ)) : Lp ℝ 1 μ :=
  ((memLp_one_iff_integrable).2 (restrict_integrable μ s F).integral_prod_right).toLp
    (fun y => ∫ x in s, F (x, y) ∂μ)

theorem sectionIntegralLp_ae (s : Set X) (F : Lp ℝ 1 (μ.prod μ)) :
    ⇑(sectionIntegralLp μ s F) =ᵐ[μ] (fun y => ∫ x in s, F (x, y) ∂μ) :=
  MemLp.coeFn_toLp _

theorem sectionIntegralLp_sub (s : Set X) (F G : Lp ℝ 1 (μ.prod μ)) :
    sectionIntegralLp μ s (F - G) = sectionIntegralLp μ s F - sectionIntegralLp μ s G := by
  apply Lp.ext
  filter_upwards [sectionIntegralLp_ae μ s (F - G), sectionIntegralLp_ae μ s F, sectionIntegralLp_ae μ s G,
    Lp.coeFn_sub (sectionIntegralLp μ s F) (sectionIntegralLp μ s G),
    prod_ae_left_section μ (Lp.coeFn_sub F G) s,
    (restrict_integrable μ s F).prod_left_ae, (restrict_integrable μ s G).prod_left_ae]
    with y hleft hF hG hsub hAE hFint hGint
  rw [hleft, hsub]
  change (∫ x in s, (F - G) (x,y) ∂μ) =
    sectionIntegralLp μ s F y - sectionIntegralLp μ s G y
  rw [hF, hG, ← integral_sub hFint hGint]
  exact integral_congr_ae hAE

theorem sectionIntegralLp_norm_le (s : Set X) (F : Lp ℝ 1 (μ.prod μ)) :
    ‖sectionIntegralLp μ s F‖ ≤ ‖F‖ := by
  rw [L1.norm_eq_integral_norm, L1.norm_eq_integral_norm]
  have hF := restrict_integrable μ s F
  calc
    _ = ∫ y, ‖∫ x in s, F (x, y) ∂μ‖ ∂μ := by
      apply integral_congr_ae
      filter_upwards [sectionIntegralLp_ae μ s F] with y hy using congrArg Norm.norm hy
    _ ≤ ∫ y, ∫ x in s, ‖F (x,y)‖ ∂μ ∂μ :=
      integral_mono hF.integral_prod_right.norm hF.norm.integral_prod_right
        (fun y => norm_integral_le_integral_norm _)
    _ = ∫ z, ‖F z‖ ∂(μ.restrict s).prod μ := (integral_prod_symm _ hF.norm).symm
    _ ≤ _ := integral_mono_measure (restrict_prod_le μ s)
      (Eventually.of_forall fun _ => norm_nonneg _) (L1.integrable_coeFn F).norm

theorem sectionIntegralLp_continuous (s : Set X) : Continuous (sectionIntegralLp μ s) := by
  apply (LipschitzWith.of_dist_le_mul (K := 1) ?_).continuous
  intro F G
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul, ← sectionIntegralLp_sub]
  exact sectionIntegralLp_norm_le μ s (F - G)

#print axioms sectionIntegralLp_continuous

end PopovEndpoint
end

end DyadicKernelSections

section DyadicEndpointMain

open MeasureTheory Set Filter Finset
open scoped Topology ENNReal
noncomputable section
namespace PopovEndpoint

open PopovDyadic BasisKernel

local instance : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩

theorem kernel_section_eq_projection
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    (b : UnconditionalSchauderBasis ℕ ℝ (Lp ℝ 1 μ)) (g : ℕ → X → ℝ)
    (hg : ∀ i, Integrable (g i) μ)
    (hRep : ∀ i s (hs : MeasurableSet s), b.coord i (indicatorL1 μ s hs) = ∫ x in s, g i x ∂μ)
    (n : ℕ) (s : Set X) (hs : MeasurableSet s) :
    sectionIntegralLp μ s (kernelLp b g hg n) = b.proj (range n) (indicatorL1 μ s hs) := by
  let a (i : ℕ) := b.coord i (indicatorL1 μ s hs)
  have hQ : b.proj (range n) (indicatorL1 μ s hs) = sumVector b n a := by
    simp only [sumVector, a, GeneralSchauderBasis.proj_apply]
  rw [hQ]
  apply Lp.ext
  filter_upwards [sectionIntegralLp_ae μ s (kernelLp b g hg n), sumVector_ae b n a,
    prod_ae_left_section μ (kernelLp_ae b g hg n) s] with y hΘ ha hKernel
  rw [hΘ, ha, integral_congr_ae hKernel]
  unfold kernel sumFunction
  rw [integral_finsetSum (range n) (fun i _ => by
    exact ((hg i).integrableOn).mul_const (b.basis i y))]
  apply Finset.sum_congr rfl
  intro i _
  change (∫ x in s, g i x * b.basis i y ∂μ) =
    b.coord i (indicatorL1 μ s hs) * b.basis i y
  rw [integral_mul_const, hRep i s hs]

/-- The real Lebesgue square has no unconditional Schauder basis at exponent one. -/
theorem no_unconditional_basis_L1_square :
    ¬ Nonempty (UnconditionalSchauderBasis ℕ ℝ (SquareLp 1)) := by
  rintro ⟨b⟩
  obtain ⟨C, hC⟩ := b.exists_norm_proj_le
  choose g hgM hg hRep using fun i => l1_functional_on_indicators squareVolume (b.coord i)
  obtain ⟨K, hK⟩ := cauchySeq_tendsto_of_complete (kernelLp_cauchy b g hgM hg hRep hC)
  apply no_integrable_identity_kernel (⇑K) (L1.integrable_coeFn K)
  intro n w
  let s := verticalStrip w
  let χ := indicatorL1 squareVolume s (verticalStrip_measurable w)
  have hEnd : sectionIntegralLp squareVolume s K = χ := by
    have hL : Tendsto (fun N => sectionIntegralLp squareVolume s (kernelLp b g hg N)) atTop
        (𝓝 (sectionIntegralLp squareVolume s K)) :=
      (sectionIntegralLp_continuous squareVolume s).tendsto K |>.comp hK
    have hR : Tendsto (fun N => b.proj (range N) χ) atTop (𝓝 χ) :=
      (b.tendsto_proj χ).comp tendsto_finset_range
    simp_rw [kernel_section_eq_projection b g hg hRep _ s (verticalStrip_measurable w)] at hL
    exact tendsto_nhds_unique hL hR
  filter_upwards [sectionIntegralLp_ae squareVolume s K,
    indicatorL1_ae squareVolume s (verticalStrip_measurable w)] with y hy hχ
  rw [hEnd] at hy
  exact hy.symm.trans hχ

#print axioms no_unconditional_basis_L1_square

end PopovEndpoint
end

end DyadicEndpointMain

section DyadicReal

open MeasureTheory Set ENNReal
noncomputable section
namespace PopovDyadic

private theorem globalIndex_infinite : Infinite GlobalIndex := by
  let e : ℕ ≃ (firstIndices : Type) := popov_index_enumerations.1.some
  exact Infinite.of_injective (fun n => (e n).1) (Subtype.val_injective.comp e.injective)

private def reindexNat {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (b : UnconditionalSchauderBasis GlobalIndex ℝ X) :
    UnconditionalSchauderBasis ℕ ℝ X := by
  let : Infinite GlobalIndex := globalIndex_infinite
  let e : ℕ ≃ GlobalIndex := nonempty_equiv_of_countable.some
  exact {
    basis := b.basis ∘ e
    coord := b.coord ∘ e
    ortho := fun i j => by
      by_cases h : i = j
      · subst j
        simpa [Pi.single_apply] using b.ortho (e i) (e i)
      · have he : e i ≠ e j := fun hh => h (e.injective hh)
        simpa [Pi.single_apply, h, he, Ne.symm h, Ne.symm he] using b.ortho (e i) (e j)
    expansion := fun x => by
      exact e.hasSum_iff.2 (b.expansion x) }

theorem no_equal_sign_basis_at_one :
    ¬ RealSquareEqualSigns 1 := by
  rintro ⟨_, b, _, _⟩
  exact PopovEndpoint.no_unconditional_basis_L1_square ⟨reindexNat b⟩

/-- Popov's printed real-exponent range. The requested split unconditional basis
exists exactly when the exponent is strictly greater than one. -/
theorem popov_problem7_real_full {p : ℝ} (hp : 1 ≤ p) (hp₂ : p ≠ 2) :
    letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp⟩
    RealSquareEqualSigns (ENNReal.ofReal p) ↔ 1 < p := by
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp⟩
  constructor
  · intro h
    by_contra! h₁
    have he : p = 1 := le_antisymm h₁ hp
    subst p
    apply no_equal_sign_basis_at_one
    simpa only [ENNReal.ofReal_one] using h
  · exact fun hp₁ => popov_problem7_real_interior hp₁ hp₂

#print axioms no_equal_sign_basis_at_one
#print axioms popov_problem7_real_full

end PopovDyadic
end

end DyadicReal
