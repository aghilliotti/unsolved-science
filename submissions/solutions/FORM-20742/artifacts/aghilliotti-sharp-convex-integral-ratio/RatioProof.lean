import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

open Set Real MeasureTheory

namespace QiRatio

private theorem convex_ratio_mono {φ : ℝ → ℝ} (hc : ConvexOn ℝ (Ici 0) φ)
    (hzero : φ 0 = 0) : MonotoneOn (fun x => φ x / x) (Ioi 0) := by
  intro x hx y hy hxy
  have hx0 : 0 < x := hx
  have hy0 : 0 < y := hy
  have h₁ : 0 ≤ x / y := (div_pos hx0 hy0).le
  have h₂ : 0 ≤ 1 - x/y := sub_nonneg.mpr ((div_le_one hy0).mpr hxy)
  have hsum : x/y + (1-x/y) = 1 := by ring
  have h := hc.2 (show y ∈ Ici 0 from hy0.le) (show (0 : ℝ) ∈ Ici 0 by simp)
    h₁ h₂ hsum
  simp only [smul_eq_mul, mul_zero, add_zero, div_mul_cancel₀ _ hy0.ne', hzero] at h
  apply (div_le_iff₀ hx0).mpr
  convert h using 1
  ring

private theorem positive_threshold_cut {lo hi m : ℝ} {k : ℝ → ℝ}
    (hI : lo ≤ hi) (hm : 0 < m)
    (hk : ∀ x ∈ Icc lo hi, ∀ y ∈ Icc lo hi, x ≤ y → 0 < k x → k x ≤ k y) :
    ∃ c ∈ Icc lo hi, ∀ x ∈ Icc lo hi,
      (k x < m → x ≤ c) ∧ (m < k x → c ≤ x) := by
  let A : Set ℝ := insert lo {x | x ∈ Icc lo hi ∧ k x < m}
  have hAne : A.Nonempty := ⟨lo, mem_insert _ _⟩
  have hAhi (x : ℝ) (hx : x ∈ A) : x ≤ hi := by
    rcases mem_insert_iff.mp hx with rfl | hx
    · exact hI
    · exact hx.1.2
  have hAbdd : BddAbove A := ⟨hi, hAhi⟩
  let c := sSup A
  refine ⟨c, ⟨le_csSup hAbdd (mem_insert _ _), csSup_le hAne hAhi⟩, ?_⟩
  intro x hx
  constructor
  · intro hneg
    exact le_csSup hAbdd (mem_insert_of_mem _ ⟨hx, hneg⟩)
  · intro hpos
    apply csSup_le hAne
    intro y hy
    rcases mem_insert_iff.mp hy with rfl | hy
    · exact hx.1
    · by_contra! hyx
      exact (not_lt_of_ge (hpos.le.trans (hk x hx y hy.1 hyx.le (hm.trans hpos)))) hy.2

private theorem continuous_integral_pos {lo hi : ℝ} {f : ℝ → ℝ} (hI : lo < hi)
    (hf : ContinuousOn f (Icc lo hi)) (hp : ∀ x ∈ Icc lo hi, 0 < f x) :
    0 < ∫ x in lo..hi, f x := by
  exact intervalIntegral.integral_pos hI hf
    (fun x hx => (hp x (Ioc_subset_Icc_self hx)).le)
    ⟨lo, left_mem_Icc.mpr hI.le, hp lo (left_mem_Icc.mpr hI.le)⟩

/-- The comparison in Problem 2. Positive numerator moment alone
forces positive denominator moment, even with a sign-changing convex function. -/
theorem convex_ratio_positive_moment {lo hi : ℝ} {f g h φ : ℝ → ℝ}
    (hI : lo < hi) (hfc : ContinuousOn f (Icc lo hi)) (hgc : ContinuousOn g (Icc lo hi))
    (hhc : ContinuousOn h (Icc lo hi))
    (hf : ∀ x ∈ Icc lo hi, 0 < f x) (hg : ∀ x ∈ Icc lo hi, 0 < g x)
    (hh : ∀ x ∈ Icc lo hi, 0 < h x) (hfh : ∀ x ∈ Icc lo hi, f x ≤ h x)
    (hfm : MonotoneOn f (Icc lo hi)) (hgm : MonotoneOn g (Icc lo hi))
    (hfr : AntitoneOn (fun x => f x / h x) (Icc lo hi))
    (hφ : ConvexOn ℝ (Ici 0) φ) (hφ0 : φ 0 = 0)
    (hU : 0 < ∫ x in lo..hi, φ (f x) * g x) :
    0 < (∫ x in lo..hi, φ (h x) * g x) ∧
      (∫ x in lo..hi, φ (f x) * g x) / (∫ x in lo..hi, φ (h x) * g x) ≤
        (∫ x in lo..hi, f x) / (∫ x in lo..hi, h x) ∧
      (∫ x in lo..hi, f x) / (∫ x in lo..hi, h x) ≤ 1 := by
  let U := ∫ x in lo..hi, φ (f x) * g x
  let V := ∫ x in lo..hi, φ (h x) * g x
  let F := ∫ x in lo..hi, f x
  let H := ∫ x in lo..hi, h x
  have hF : 0 < F := continuous_integral_pos hI hfc hf
  have hH : 0 < H := continuous_integral_pos hI hhc hh
  let m := U/F
  have hm : 0 < m := div_pos hU hF
  let k (x : ℝ) := (φ (f x) / f x) * g x
  let w (x : ℝ) := h x / f x
  have hφc : ContinuousOn φ (Ioi (0 : ℝ)) := by
    simpa only [interior_Ici] using hφ.continuousOn_interior
  have hφf : ContinuousOn (fun x => φ (f x)) (Icc lo hi) := hφc.comp hfc hf
  have hφh : ContinuousOn (fun x => φ (h x)) (Icc lo hi) := hφc.comp hhc hh
  have hkc : ContinuousOn k (Icc lo hi) :=
    (hφf.div hfc (fun x hx => (hf x hx).ne')).mul hgc
  have hp := convex_ratio_mono hφ hφ0
  have hk : ∀ x ∈ Icc lo hi, ∀ y ∈ Icc lo hi, x ≤ y → 0 < k x → k x ≤ k y := by
    intro x hx y hy hxy hkx
    have hr := hp (hf x hx) (hf y hy) (hfm hx hy hxy)
    have h0 : 0 ≤ φ (f x) / f x := by
      exact (pos_of_mul_pos_left hkx (hg x hx).le).le
    exact mul_le_mul hr (hgm hx hy hxy) (hg x hx).le (h0.trans hr)
  obtain ⟨c, hc, hcut⟩ := positive_threshold_cut hI.le hm hk
  have hw : MonotoneOn w (Icc lo hi) := by
    intro x hx y hy hxy
    have hr := hfr hx hy hxy
    have hx0 : 0 < f x / h x := div_pos (hf x hx) (hh x hx)
    have hy0 : 0 < f y / h y := div_pos (hf y hy) (hh y hy)
    have hv := inv_anti₀ hy0 hr
    simp only [inv_div] at hv
    exact hv
  have hsgn (x : ℝ) (hx : x ∈ Icc lo hi) :
      0 ≤ (k x - m) * (w x - w c) := by
    rcases lt_trichotomy (k x) m with hneg | heq | hpos
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hneg.le)
        (sub_nonpos.mpr (hw hx hc ((hcut x hx).1 hneg)))
    · simp [heq]
    · exact mul_nonneg (sub_nonneg.mpr hpos.le)
        (sub_nonneg.mpr (hw hc hx ((hcut x hx).2 hpos)))
  have hkfc : ContinuousOn (fun x => k x * f x) (Icc lo hi) := hkc.mul hfc
  have hkhc : ContinuousOn (fun x => k x * h x) (Icc lo hi) := hkc.mul hhc
  have hUeq : (∫ x in lo..hi, k x * f x) = U := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hI.le] at hx
    dsimp [k]
    field_simp [(hf x hx).ne']
  have hmF : m * F = U := div_mul_cancel₀ _ hF.ne'
  have hcF : ContinuousOn (fun x => (k x - m) * f x) (Icc lo hi) :=
    (hkc.sub continuousOn_const).mul hfc
  have hcH : ContinuousOn (fun x => (k x - m) * h x) (Icc lo hi) :=
    (hkc.sub continuousOn_const).mul hhc
  have hmf : ContinuousOn (fun x => m * f x) (Icc lo hi) := continuousOn_const.mul hfc
  have hmh : ContinuousOn (fun x => m * h x) (Icc lo hi) := continuousOn_const.mul hhc
  have hFB : (∫ x in lo..hi, (k x - m) * f x) = 0 := by
    simp_rw [sub_mul]
    rw [intervalIntegral.integral_sub (hkfc.intervalIntegrable_of_Icc hI.le)
      (hmf.intervalIntegrable_of_Icc hI.le),
      intervalIntegral.integral_const_mul, hUeq]
    exact sub_eq_zero.mpr hmF.symm
  have hHC : 0 ≤ ∫ x in lo..hi, (k x - m) * (h x - w c * f x) := by
    apply intervalIntegral.integral_nonneg hI.le
    intro x hx
    calc
      0 ≤ ((k x - m) * (w x - w c)) * f x := mul_nonneg (hsgn x hx) (hf x hx).le
      _ = (k x - m) * (h x - w c * f x) := by
        have hwm : w x * f x = h x := div_mul_cancel₀ _ (hf x hx).ne'
        rw [mul_assoc, show (w x - w c) * f x = h x - w c * f x by rw [sub_mul, hwm]]
  have hcWF : ContinuousOn (fun x => w c * ((k x - m) * f x)) (Icc lo hi) :=
    continuousOn_const.mul hcF
  simp_rw [mul_sub, show ∀ x, (k x - m) * (w c * f x) = w c * ((k x - m) * f x)
    from fun x => by ring] at hHC
  rw [intervalIntegral.integral_sub (hcH.intervalIntegrable_of_Icc hI.le)
    (hcWF.intervalIntegrable_of_Icc hI.le), intervalIntegral.integral_const_mul, hFB, mul_zero,
    sub_zero] at hHC
  simp_rw [sub_mul] at hHC
  rw [intervalIntegral.integral_sub (hkhc.intervalIntegrable_of_Icc hI.le)
    (hmh.intervalIntegrable_of_Icc hI.le),
    intervalIntegral.integral_const_mul, sub_nonneg] at hHC
  have hVbound : (∫ x in lo..hi, k x * h x) ≤ V := by
    apply intervalIntegral.integral_mono_on hI.le (hkhc.intervalIntegrable_of_Icc hI.le)
      ((hφh.mul hgc).intervalIntegrable_of_Icc hI.le)
    intro x hx
    have hr := hp (hf x hx) (hh x hx) (hfh x hx)
    have hh' := (le_div_iff₀ (hh x hx)).mp hr
    change ((φ (f x) / f x) * g x) * h x ≤ φ (h x) * g x
    calc
      _ = ((φ (f x) / f x) * h x) * g x := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hh' (hg x hx).le
  have hmv : m * H ≤ V := hHC.trans hVbound
  have hV : 0 < V := (mul_pos hm hH).trans_le hmv
  have hFH : F ≤ H := intervalIntegral.integral_mono_on hI.le
    (hfc.intervalIntegrable_of_Icc hI.le) (hhc.intervalIntegrable_of_Icc hI.le) hfh
  change 0 < V ∧ U / V ≤ F / H ∧ F / H ≤ 1
  refine ⟨hV, ?_, (div_le_one hH).mpr hFH⟩
  apply (div_le_div_iff₀ hV hH).mpr
  have h := mul_le_mul_of_nonneg_right hmv hF.le
  calc
    U * H = (m * H) * F := by rw [← hmF]; ring
    _ ≤ V * F := h
    _ = F * V := mul_comm _ _

structure SourceData (lo hi : ℝ) (f g h φ : ℝ → ℝ) : Prop where
  f_cont : ContinuousOn f (Icc lo hi)
  g_cont : ContinuousOn g (Icc lo hi)
  h_cont : ContinuousOn h (Icc lo hi)
  f_pos : ∀ x ∈ Icc lo hi, 0 < f x
  g_pos : ∀ x ∈ Icc lo hi, 0 < g x
  h_pos : ∀ x ∈ Icc lo hi, 0 < h x
  f_le_h : ∀ x ∈ Icc lo hi, f x ≤ h x
  f_monotone : MonotoneOn f (Icc lo hi)
  g_monotone : MonotoneOn g (Icc lo hi)
  ratio_antitone : AntitoneOn (fun x => f x / h x) (Icc lo hi)
  convex : ConvexOn ℝ (Ici 0) φ
  at_zero : φ 0 = 0

structure RatioData (lo hi : ℝ) (f g h φ : ℝ → ℝ) : Prop extends SourceData lo hi f g h φ where
  numerator_pos : 0 < ∫ x in lo..hi, φ (f x) * g x

private theorem constants_profile {lo hi r c : ℝ} (hI : lo < hi) (hr : 0 < r) (hr₁ : r ≤ 1)
    (hc : 0 < c) : RatioData lo hi (fun _ => r) (fun _ => c / (hi-lo)) (fun _ => 1) id := by
  refine ⟨⟨continuousOn_const, continuousOn_const, continuousOn_const, fun _ _ => hr,
    fun _ _ => div_pos hc (sub_pos.mpr hI), fun _ _ => zero_lt_one, fun _ _ => hr₁,
    fun _ _ _ _ _ => le_rfl, fun _ _ _ _ _ => le_rfl, fun _ _ _ _ _ => le_rfl,
    convexOn_id (convex_Ici _), rfl⟩, ?_⟩
  exact continuous_integral_pos hI continuousOn_const
    (fun _ _ => mul_pos hr (div_pos hc (sub_pos.mpr hI)))

private theorem integral_constant_value (lo hi val : ℝ) :
    (∫ _ in lo..hi, val) = (hi-lo) * val := by simp [intervalIntegral.integral_const]

/-- Exact exponent range of the ratio inequality for every source profile with positive moments. -/
theorem problem_two_positive_moments {lo hi δ ell : ℝ} (hI : lo < hi) :
    (∀ f g h φ : ℝ → ℝ, RatioData lo hi f g h φ →
      (∫ x in lo..hi, φ (f x) * g x) ^ δ / (∫ x in lo..hi, φ (h x) * g x) ^ ell ≤
        (∫ x in lo..hi, f x) / (∫ x in lo..hi, h x)) ↔
        δ = ell ∧ 1 ≤ δ := by
  constructor
  · intro hh
    have htest {r c : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) (hc : 0 < c) :
        (r*c)^δ / c^ell ≤ r := by
      have he := hh (fun _ => r) (fun _ => c/(hi-lo)) (fun _ => 1) id
        (constants_profile hI hr hr₁ hc)
      have hL : 0 < hi-lo := sub_pos.mpr hI
      simp only [id_eq, integral_constant_value, one_mul, mul_one] at he
      have hconv₁ : (hi-lo) * (r * (c / (hi-lo))) = r*c := by field_simp
      have hconv₂ : (hi-lo) * (c / (hi-lo)) = c := by field_simp
      have hconv₃ : (hi-lo) * r / (hi-lo) = r := by field_simp
      rwa [hconv₁, hconv₂, hconv₃] at he
    have hα := htest (r := 1) (c := 2) zero_lt_one le_rfl (by norm_num)
    rw [one_mul, div_le_one (rpow_pos_of_pos (by norm_num) _)] at hα
    have hβ := htest (r := 1) (c := 1/2) zero_lt_one le_rfl (by norm_num)
    rw [one_mul, div_le_one (rpow_pos_of_pos (by norm_num) _)] at hβ
    have hde : δ = ell := le_antisymm
      ((rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp hα)
      ((rpow_le_rpow_left_iff_of_base_lt_one (by norm_num : (0 : ℝ) < 1/2)
        (by norm_num : (1/2 : ℝ) < 1)).mp hβ)
    refine ⟨hde, ?_⟩
    have hγ := htest (r := 1/2) (c := 1) (by norm_num) (by norm_num) zero_lt_one
    rw [mul_one, one_rpow, div_one] at hγ
    nth_rw 2 [← rpow_one (1/2 : ℝ)] at hγ
    exact (rpow_le_rpow_left_iff_of_base_lt_one (by norm_num : (0 : ℝ) < 1/2)
      (by norm_num : (1/2 : ℝ) < 1)).mp hγ
  · rintro ⟨rfl, hδ⟩ f g h φ ht
    have hv := convex_ratio_positive_moment hI ht.f_cont ht.g_cont ht.h_cont ht.f_pos ht.g_pos
      ht.h_pos ht.f_le_h ht.f_monotone ht.g_monotone ht.ratio_antitone ht.convex ht.at_zero
      ht.numerator_pos
    let U := ∫ x in lo..hi, φ (f x) * g x
    let V := ∫ x in lo..hi, φ (h x) * g x
    let R := (∫ x in lo..hi, f x) / (∫ x in lo..hi, h x)
    change 0 < V ∧ U/V ≤ R ∧ R ≤ 1 at hv
    have hU : 0 < U := ht.numerator_pos
    have hR : 0 < U/V := div_pos hU hv.1
    change U^δ / V^δ ≤ R
    rw [← div_rpow hU.le hv.1.le]
    calc
      _ ≤ (U/V) ^ (1 : ℝ) := rpow_le_rpow_of_exponent_ge hR (hv.2.1.trans hv.2.2) hδ
      _ ≤ R := by simpa only [rpow_one] using hv.2.1

/-- The same sharp range when a zero numerator and positive denominator are allowed. -/
theorem problem_two_nonnegative_numerator {lo hi δ ell : ℝ} (hI : lo < hi) :
    (∀ f g h φ : ℝ → ℝ, SourceData lo hi f g h φ →
      0 ≤ (∫ x in lo..hi, φ (f x) * g x) → 0 < (∫ x in lo..hi, φ (h x) * g x) →
      (∫ x in lo..hi, φ (f x) * g x) ^ δ / (∫ x in lo..hi, φ (h x) * g x) ^ ell ≤
        (∫ x in lo..hi, f x) / (∫ x in lo..hi, h x)) ↔
        δ = ell ∧ 1 ≤ δ := by
  constructor
  · intro hAll
    apply (problem_two_positive_moments hI).mp
    intro f g h φ ht
    have hv := convex_ratio_positive_moment hI ht.f_cont ht.g_cont ht.h_cont ht.f_pos ht.g_pos
      ht.h_pos ht.f_le_h ht.f_monotone ht.g_monotone ht.ratio_antitone ht.convex ht.at_zero
      ht.numerator_pos
    exact hAll f g h φ ht.toSourceData ht.numerator_pos.le hv.1
  · intro he f g h φ ht hu hv
    rcases eq_or_lt_of_le hu with hu₀ | hu_pos
    · rw [← hu₀, zero_rpow (ne_of_gt (zero_lt_one.trans_le he.2)), zero_div]
      exact div_nonneg (continuous_integral_pos hI ht.f_cont ht.f_pos).le
        (continuous_integral_pos hI ht.h_cont ht.h_pos).le
    · exact (problem_two_positive_moments hI).mpr he f g h φ ⟨ht, hu_pos⟩

/-- The printed comparison class includes the zero convex function. No pair makes
the quotient defined and valid throughout that class. -/
theorem problem_two_no_literal_exponents {lo hi : ℝ} (hI : lo < hi) :
    ¬ ∃ δ ell : ℝ, ∀ f g h φ : ℝ → ℝ, SourceData lo hi f g h φ →
      (∫ x in lo..hi, φ (h x) * g x) ^ ell ≠ 0 ∧
      (∫ x in lo..hi, φ (f x) * g x) ^ δ / (∫ x in lo..hi, φ (h x) * g x) ^ ell ≤
        (∫ x in lo..hi, f x) / (∫ x in lo..hi, h x) := by
  rintro ⟨δ, ell, hall⟩
  have he : δ = ell ∧ 1 ≤ δ := (problem_two_positive_moments hI).mp
    (fun f g h φ ht => (hall f g h φ ht.toSourceData).2)
  let u : ℝ → ℝ := fun _ => 1
  have hz : SourceData lo hi u u u (fun _ => 0) :=
    { (constants_profile hI zero_lt_one le_rfl zero_lt_one).toSourceData with
      g_cont := continuousOn_const
      g_pos := fun _ _ => zero_lt_one
      g_monotone := fun _ _ _ _ _ => le_rfl
      convex := convexOn_const 0 (convex_Ici 0)
      at_zero := rfl }
  have hd := (hall u u u (fun _ => 0) hz).1
  have hell : 0 < ell := he.1 ▸ zero_lt_one.trans_le he.2
  simp [zero_rpow hell.ne'] at hd

/-- Equal negative moments strictly violate the comparison whenever their common
power is nonzero. In particular this applies to every common positive integer exponent. -/
theorem problem_two_negative_moments {e : ℝ} (he : (-2 : ℝ) ^ e ≠ 0) :
    ∃ f g h φ : ℝ → ℝ, SourceData 0 1 f g h φ ∧
      (∫ x in (0 : ℝ)..1, φ (f x) * g x) = -2 ∧
      (∫ x in (0 : ℝ)..1, φ (h x) * g x) = -2 ∧
      (∫ x in (0 : ℝ)..1, f x) / (∫ x in (0 : ℝ)..1, h x) <
        (∫ x in (0 : ℝ)..1, φ (f x) * g x) ^ e /
          (∫ x in (0 : ℝ)..1, φ (h x) * g x) ^ e := by
  have hlinear : ConcaveOn ℝ (Ici 0) (fun x : ℝ => 3 * x) :=
    (concaveOn_id (convex_Ici 0)).smul (by norm_num : (0 : ℝ) ≤ 3)
  refine ⟨fun _ => 1, fun _ => 1, fun _ => 2, fun x => x ^ (2 : ℕ) - 3 * x, ?_, ?_⟩
  · exact ⟨continuousOn_const, continuousOn_const, continuousOn_const,
      fun _ _ => zero_lt_one, fun _ _ => zero_lt_one, fun _ _ => by norm_num,
      fun _ _ => by norm_num, fun _ _ _ _ _ => le_rfl, fun _ _ _ _ _ => le_rfl,
      fun _ _ _ _ _ => le_rfl, (convexOn_pow 2).sub hlinear, by norm_num⟩
  · have hU : (∫ _ in (0 : ℝ)..1, ((1 : ℝ) ^ (2 : ℕ) - 3 * 1) * 1) = -2 := by
      norm_num [integral_constant_value]
    have hV : (∫ _ in (0 : ℝ)..1, ((2 : ℝ) ^ (2 : ℕ) - 3 * 2) * 1) = -2 := by
      norm_num [integral_constant_value]
    refine ⟨hU, hV, ?_⟩
    rw [hU, hV, div_self he]
    norm_num [integral_constant_value]

end QiRatio
