import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Mul
import Mathlib.Tactic

open Filter Real Set
open scoped Topology

namespace OscillatingHessian

noncomputable section

def g (x : ℝ) : ℝ := x^4 * sin x⁻¹
def g₁ (x : ℝ) : ℝ := 4*x^3*sin x⁻¹ - x^2*cos x⁻¹
def g₂ (x : ℝ) : ℝ := if x = 0 then 0 else (12*x^2-1)*sin x⁻¹ - 6*x*cos x⁻¹

theorem g_first (x : ℝ) : HasDerivAt g (g₁ x) x := by
  by_cases hx : x = 0
  · subst x
    have hlimit : Tendsto (fun y : ℝ => y^3 * sin y⁻¹) (𝓝 0) (𝓝 0) := by
      apply squeeze_zero_norm (a := fun y : ℝ => |y|^3)
      · intro y
        simp only [Real.norm_eq_abs, abs_mul, abs_pow]
        exact mul_le_of_le_one_right (by positivity) (abs_sin_le_one _)
      · simpa using (continuous_abs.continuousAt (x := (0 : ℝ))).tendsto.pow 3
    rw [hasDerivAt_iff_tendsto_slope, slope_fun_def_field]
    norm_num [g, g₁]
    refine (hlimit.mono_left nhdsWithin_le_nhds).congr' ?_
    exact eventually_mem_nhdsWithin.mono fun y hy => by
      have hyn : y ≠ 0 := by simpa using hy
      field_simp
  · have hs := (Real.hasDerivAt_sin x⁻¹).comp x (hasDerivAt_inv hx)
    have hp := ((hasDerivAt_id x).pow 4).mul hs
    unfold g g₁
    convert hp using 1
    · rfl
    · norm_num [Function.comp_def]
      field_simp
      ring

theorem g_second (x : ℝ) : HasDerivAt g₁ (g₂ x) x := by
  by_cases hx : x = 0
  · subst x
    have hlimit : Tendsto (fun y : ℝ => 4*y^2*sin y⁻¹ - y*cos y⁻¹) (𝓝 0) (𝓝 0) := by
      apply squeeze_zero_norm (a := fun y : ℝ => 4*|y|^2 + |y|)
      · intro y
        simp only [Real.norm_eq_abs]
        calc
          |4*y^2*sin y⁻¹ - y*cos y⁻¹|
              ≤ |4*y^2*sin y⁻¹| + |y*cos y⁻¹| := abs_sub _ _
          _ ≤ 4*|y|^2 + |y| := by
            simpa only [abs_mul, abs_pow, abs_of_nonneg (show (0 : ℝ) ≤ 4 by norm_num)] using
              (add_le_add (mul_le_of_le_one_right (by positivity : 0 ≤ 4*|y|^2)
                (abs_sin_le_one y⁻¹))
                (mul_le_of_le_one_right (abs_nonneg y) (abs_cos_le_one y⁻¹)))
      · have h : Tendsto (fun y : ℝ => 4*|y|^2 + |y|) (𝓝 0)
            (𝓝 (4*|(0 : ℝ)|^2 + |(0 : ℝ)|)) :=
          (show Continuous (fun y : ℝ => 4*|y|^2 + |y|) by fun_prop).continuousAt.tendsto
        simpa using h
    rw [hasDerivAt_iff_tendsto_slope, slope_fun_def_field]
    norm_num [g₁, g₂]
    refine (hlimit.mono_left nhdsWithin_le_nhds).congr' ?_
    exact eventually_mem_nhdsWithin.mono fun y hy => by
      have hyn : y ≠ 0 := by simpa using hy
      field_simp
  · have hs := (Real.hasDerivAt_sin x⁻¹).comp x (hasDerivAt_inv hx)
    have hc := (Real.hasDerivAt_cos x⁻¹).comp x (hasDerivAt_inv hx)
    have hd := ((((hasDerivAt_id x).pow 3).const_mul 4).mul hs).sub
      (((hasDerivAt_id x).pow 2).mul hc)
    unfold g₁ g₂
    rw [ite_eq_right hx]
    convert hd using 1
    · rfl
    · norm_num [Function.comp_def]
      field_simp
      ring

def h (x : ℝ) : ℝ := 3*x^2 + 2*x^4 + g x
def h₁ (x : ℝ) : ℝ := 6*x + 8*x^3 + g₁ x
def h₂ (x : ℝ) : ℝ := 6 + 24*x^2 + g₂ x

theorem h_first (x : ℝ) : HasDerivAt h (h₁ x) x := by
  have hd := ((((hasDerivAt_id x).pow 2).const_mul 3).add
    (((hasDerivAt_id x).pow 4).const_mul 2)).add (g_first x)
  unfold h h₁
  convert hd using 1
  · rfl
  · norm_num; ring

theorem h_second (x : ℝ) : HasDerivAt h₁ (h₂ x) x := by
  have hd := (((hasDerivAt_id x).const_mul 6).add
    (((hasDerivAt_id x).pow 3).const_mul 8)).add (g_second x)
  unfold h₁ h₂
  convert hd using 1
  · rfl
  · norm_num; ring

theorem h_second_lower (x : ℝ) : 2 ≤ h₂ x := by
  by_cases hx : x = 0
  · subst x
    norm_num [h₂, g₂]
  have hs := abs_sin_le_one x⁻¹
  have hc := abs_cos_le_one x⁻¹
  have hg :
      |(12*x^2-1)*sin x⁻¹ - 6*x*cos x⁻¹| ≤ 12*x^2 + 1 + 6*|x| := by
    calc
      _ ≤ |(12*x^2-1)*sin x⁻¹| + |6*x*cos x⁻¹| := abs_sub _ _
      _ ≤ |12*x^2-1| + 6*|x| := by
        simp only [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 6 by norm_num)]
        exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hs)
          (mul_le_of_le_one_right (by positivity) hc)
      _ ≤ _ := by
        apply add_le_add_left
        have hp : 0 ≤ 12*x^2 := by positivity
        calc
          |12*x^2-1| ≤ |12*x^2| + |(1 : ℝ)| := abs_sub _ _
          _ = 12*x^2 + 1 := by rw [abs_of_nonneg hp, abs_one]
  have habs : 6*|x| ≤ 3*x^2 + 3 := by
    nlinarith [sq_nonneg (|x|-1), sq_abs x]
  simp only [h₂, g₂, ite_eq_right hx]
  linarith [(abs_le.mp hg).1, sq_nonneg x]

theorem h_convex : ConvexOn ℝ univ h := by
  apply convexOn_univ_of_deriv2_nonneg
  · exact fun x => (h_first x).differentiableAt
  · have hh : deriv h = h₁ := funext fun x => (h_first x).deriv
    rw [hh]
    exact fun x => (h_second x).differentiableAt
  · intro x
    have hh : deriv h = h₁ := funext fun a => (h_first a).deriv
    change 0 ≤ deriv (deriv h) x
    rw [hh, (h_second x).deriv]
    linarith [h_second_lower x]


def phase (c : ℝ) (n : ℕ) : ℝ := c + ((n+1 : ℕ) : ℝ) * (2 * π)
def approach (c : ℝ) (n : ℕ) : ℝ := (phase c n)⁻¹

theorem phase_positive {c : ℝ} (hc : -(π/2) ≤ c) (n : ℕ) : 0 < phase c n := by
  have hp := Real.pi_pos
  have hn : (1 : ℝ) ≤ ((n+1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
  unfold phase
  nlinarith

theorem approach_zero (c : ℝ) : Tendsto (approach c) atTop (𝓝 0) := by
  have hn : Tendsto (fun n : ℕ => ((n+1 : ℕ) : ℝ)) atTop atTop := by
    simpa [Nat.cast_add] using
      tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop (R := ℝ))
  have hd : Tendsto (phase c) atTop atTop := by
    have hp : 0 < 2*π := by positivity
    exact tendsto_atTop_add_const_left _ c (hn.atTop_mul_const hp)
  exact tendsto_inv_atTop_zero.comp hd

theorem approach_right {c : ℝ} (hc : -(π/2) ≤ c) :
    Tendsto (approach c) atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨approach_zero c, Eventually.of_forall ?_⟩
  intro n
  exact inv_pos.mpr (phase_positive hc n)

theorem approach_sin (c : ℝ) (n : ℕ) : sin ((approach c n)⁻¹) = sin c := by
  rw [approach, inv_inv, phase, sin_add_nat_mul_two_pi]

theorem approach_cos (c : ℝ) (n : ℕ) : cos ((approach c n)⁻¹) = cos c := by
  rw [approach, inv_inv, phase, cos_add_nat_mul_two_pi]

theorem finite_phase_limit {c : ℝ} (hc : -(π/2) ≤ c) :
    Tendsto (fun n => h₂ (approach c n)) atTop (𝓝 (6 - sin c)) := by
  have hpoly : Continuous (fun x : ℝ => 6 + 24*x^2 + (12*x^2-1)*sin c - 6*x*cos c) := by
    fun_prop
  have he := (hpoly.continuousAt (x := 0)).tendsto.comp (approach_zero c)
  convert he using 1
  · ext n
    have hn : approach c n ≠ 0 := (inv_pos.mpr (phase_positive hc n)).ne'
    simp [h₂, g₂, hn, approach_sin, approach_cos]
    ring
  · simp [sub_eq_add_neg]

theorem no_scalar_right_limit : ¬ ∃ L : ℝ, Tendsto h₂ (𝓝[>] 0) (𝓝 L) := by
  rintro ⟨L,hL⟩
  have hcpos : -(π/2) ≤ π/2 := by linarith [Real.pi_pos]
  have hp := tendsto_nhds_unique
    (hL.comp (approach_right hcpos)) (finite_phase_limit hcpos)
  have hm := tendsto_nhds_unique
    (hL.comp (approach_right (c := -(π/2)) le_rfl)) (finite_phase_limit (c := -(π/2)) le_rfl)
  rw [sin_pi_div_two] at hp
  rw [sin_neg, sin_pi_div_two] at hm
  linarith

abbrev Plane := ℝ × ℝ

def F (z : Plane) : ℝ := h z.1 + z.2^2

theorem F_convex : ConvexOn ℝ univ F := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  have hp : ConvexOn ℝ univ (fun x : ℝ => x^2) := Even.convexOn_pow (by decide : Even 2)
  have hx := h_convex.2 (mem_univ x.1) (mem_univ y.1) ha hb hab
  have hy := hp.2 (mem_univ x.2) (mem_univ y.2) ha hb hab
  change h (a*x.1 + b*y.1) + (a*x.2 + b*y.2)^2 ≤
    a * (h x.1 + x.2^2) + b * (h y.1 + y.2^2)
  simp only [smul_eq_mul] at hx hy
  linarith

theorem F_first (z : Plane) : HasFDerivAt F
    (h₁ z.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + (2*z.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
  have hf := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := z)
  have hs := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := z)
  have hfirst := (h_first z.1).hasFDerivAt.comp z hf
  have hsecond := ((hasDerivAt_id z.2).pow 2).hasFDerivAt.comp z hs
  convert hfirst.add hsecond using 1
  · rfl
  · apply ContinuousLinearMap.ext
    intro w
    norm_num [smul_eq_mul]; ring

theorem F_derivative_differentiable : Differentiable ℝ (fderiv ℝ F) := by
  have he : fderiv ℝ F =
      fun z => h₁ z.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + (2*z.2) • ContinuousLinearMap.snd ℝ ℝ ℝ :=
    funext fun z => (F_first z).fderiv
  have hc : Differentiable ℝ h₁ := fun x => (h_second x).differentiableAt
  rw [he]
  fun_prop

theorem hessian_axis (z : Plane) :
    ((fderiv ℝ (fderiv ℝ F) z) (1,0)) (1,0) = h₂ z.1 := by
  let L := ContinuousLinearMap.apply ℝ ℝ ((1,0) : Plane)
  have hc : (fun w : Plane => L (fderiv ℝ F w)) = fun w => h₁ w.1 := by
    funext w
    simp [L, (F_first w).fderiv, smul_eq_mul]
  have hf := (h_second z.1).hasFDerivAt.comp z (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  have hs := L.hasFDerivAt.comp z (F_derivative_differentiable z).hasFDerivAt
  change HasFDerivAt (fun w : Plane => L (fderiv ℝ F w))
    (L.comp (fderiv ℝ (fderiv ℝ F) z)) z at hs
  rw [hc] at hs
  have he := congrArg (fun D : Plane →L[ℝ] ℝ => D (1,0)) (hs.fderiv.symm.trans hf.fderiv)
  simpa [L] using he

/-- Zagrodny's proposed two-dimensional example exists, even with Hessian
oscillation along the positive horizontal ray. -/
theorem counterexample : ConvexOn ℝ univ F ∧ Differentiable ℝ F ∧
    Differentiable ℝ (fderiv ℝ F) ∧
    ¬ ∃ L : ℝ, Tendsto (fun x => ((fderiv ℝ (fderiv ℝ F) (x,0)) (1,0)) (1,0))
      (𝓝[>] 0) (𝓝 L) := by
  refine ⟨F_convex, fun x => (F_first x).differentiableAt, F_derivative_differentiable, ?_⟩
  simpa only [hessian_axis, Prod.fst] using no_scalar_right_limit

theorem no_hessian_limit : ¬ ∃ L : Plane →L[ℝ] (Plane →L[ℝ] ℝ),
    Tendsto (fderiv ℝ (fderiv ℝ F)) (𝓝[≠] ((0,0) : Plane)) (𝓝 L) := by
  rintro ⟨L,hL⟩
  let axis (x : ℝ) : Plane := (x,0)
  have ha : Tendsto axis (𝓝[>] 0) (𝓝[≠] ((0,0) : Plane)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Continuous axis := by unfold axis; fun_prop
      exact (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with x hx
      have hne : x ≠ 0 := (show 0 < x from hx).ne'
      simpa [axis] using hne
  let evaluateFirst : (Plane →L[ℝ] (Plane →L[ℝ] ℝ)) →L[ℝ] (Plane →L[ℝ] ℝ) :=
    ContinuousLinearMap.apply ℝ (Plane →L[ℝ] ℝ) ((1,0) : Plane)
  let evaluateSecond : (Plane →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ ((1,0) : Plane)
  have hb : Continuous (evaluateSecond ∘ evaluateFirst) :=
    evaluateSecond.continuous.comp evaluateFirst.continuous
  have he := (hb.continuousAt (x := L)).tendsto.comp (hL.comp ha)
  apply counterexample.2.2.2
  exact ⟨_, by simpa [Function.comp_def, axis, evaluateSecond, evaluateFirst] using he⟩

end

end OscillatingHessian
