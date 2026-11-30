import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic

namespace Amemiya

/-- If a convex objective has a positive minimizer and approaches its minimum
at the left endpoint, every smaller positive point is also a minimizer. -/
theorem no_gap_to_left {f : ℝ → ℝ} {m a C : ℝ} (hC : 0 ≤ C)
    (hmin : ∀ x ∈ Set.Ioo 0 a, m ≤ f x)
    (hconv : ∀ s t : ℝ, 0 < s → s < t → t < a →
      (a - s) * f t ≤ (a - t) * f s + (t - s) * m)
    (hleft : ∀ s ∈ Set.Ioo 0 a, f s ≤ m + C * s) :
    ∀ t ∈ Set.Ioo 0 a, f t = m := by
  intro t ht
  apply le_antisymm _ (hmin t ht)
  by_contra! h
  let s := min (t / 2) ((f t - m) / (2 * (C + 1)))
  have hs₀ : 0 < s := lt_min (by linarith [ht.1]) (div_pos (sub_pos.mpr h) (by linarith))
  have hst : s < t := (min_le_left ..).trans_lt (by linarith [ht.1])
  have hs : s ∈ Set.Ioo 0 a := ⟨hs₀, hst.trans ht.2⟩
  have hd : 0 < 2 * (C + 1) := by linarith
  have hsmall : s * (2 * (C + 1)) ≤ f t - m :=
    (le_div_iff₀ hd).mp (min_le_right ..)
  have hstrict : m + C * s < f t := by nlinarith
  have hbound := (hconv s t hs₀ hst ht.2).trans
    (add_le_add_left (mul_le_mul_of_nonneg_left (hleft s hs) (sub_nonneg.mpr ht.2.le)) _)
  have hbig := mul_pos (sub_pos.mpr hs.2) (sub_pos.mpr hstrict)
  have hsmall' := mul_nonneg (sub_nonneg.mpr hst.le) (mul_nonneg hC hs₀.le)
  nlinarith

/-- Strict convexity of the outer function creates a strictly smaller value
at the midpoint in perspective coordinates whenever two candidates tie. -/
theorem perspective_unique {s : ℝ → ℝ} (hs : StrictConvexOn ℝ (Set.Ici 0) s)
    (hmono : Monotone s) {a b A B W m : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hm : 0 < m)
    (hFa : a * s A = m) (hFb : b * s B = m)
    (hW : W ≤ (a / (a + b)) * A + (b / (a + b)) * B) :
    ((a + b) / 2) * s W < m := by
  have hsum : 0 < a + b := add_pos ha hb
  have hAB : A ≠ B := by
    intro h
    have hsA : 0 < s A := pos_of_mul_pos_right (by rwa [hFa]) ha.le
    rw [← h] at hFb
    apply mul_ne_zero (sub_ne_zero.mpr hab) hsA.ne'
    rw [sub_mul, hFa, hFb, sub_self]
  have hsumweights : a / (a + b) + b / (a + b) = 1 := by
    rw [← add_div, div_self hsum.ne']
  have hstrict := hs.2 hA hB hAB (div_pos ha hsum) (div_pos hb hsum) hsumweights
  simp only [smul_eq_mul] at hstrict
  have hlim : (a / (a + b)) * s A + (b / (a + b)) * s B = 2 * m / (a + b) := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, hFa, hFb, ← add_div]
    ring
  have hh := (hmono hW).trans_lt (hstrict.trans_le hlim.le)
  have hn := mul_lt_mul_of_pos_left hh hsum
  rw [mul_div_cancel₀ _ hsum.ne'] at hn
  nlinarith

/-- The first Luxemburg threshold is a minimizer of the max outer objective,
including when the modular jumps above one immediately after the threshold. -/
theorem luxemburg_threshold {q : ℝ → ℝ} {u : ℝ} (hq : Antitone q)
    (hbelow : ∀ t, 0 < t → t < u → t ≤ q t)
    (hat : q u ≤ u) :
    max u (q u) = u ∧ ∀ t > 0, u ≤ max t (q t) := by
  refine ⟨max_eq_left hat, ?_⟩
  intro t ht
  by_cases h : u ≤ t
  · exact h.trans (le_max_left ..)
  · have htu : t < u := lt_of_not_ge h
    suffices u ≤ q t by exact this.trans (le_max_right ..)
    by_contra! hqu
    obtain ⟨v, hv, hvu⟩ := exists_between (max_lt htu hqu)
    have htv := (le_max_left t (q t)).trans hv.le
    have hqv := hq htv
    have hvpos := ht.trans_le htv
    linarith [hbelow v hvpos hvu, (le_max_right t (q t)).trans_lt hv]

theorem luxemburg_threshold_unique {q : ℝ → ℝ} {u : ℝ} (hq : Antitone q)
    (hbelow : ∀ t, 0 < t → t < u → t ≤ q t) (hat : q u ≤ u)
    (hstrict : ∀ s t, 0 < s → s < t → 0 < q t → q t < q s) :
    ∀ t > 0, max t (q t) = u ↔ t = u := by
  obtain ⟨hu, hmin⟩ := luxemburg_threshold hq hbelow hat
  intro t ht
  refine ⟨fun heq => ?_, fun heq => heq ▸ hu⟩
  have htu : t ≤ u := (le_max_left ..).trans heq.le
  by_contra! hne
  obtain ⟨v, htv, hvu⟩ := exists_between (lt_of_le_of_ne htu hne)
  have hvpos := ht.trans htv
  have hqv : u ≤ q v := by have := hmin v hvpos; grind
  have hstrict' := hstrict t v ht htv (ht.trans (htv.trans (hvu.trans_le hqv)))
  linarith [(le_max_right t (q t)).trans heq.le]

/-- A bounded affine intercept on the scalar generating function prevents
attainment at the indicator of a sufficiently small positive-measure set. -/
theorem small_indicator_escape {g : ℝ → ℝ} {A B μ : ℝ} (hμ : 0 < μ)
    (hg : ∀ k > 0, g k ≤ B) (hsmall : μ * B < 1) :
    ∀ k > 0, A * μ < A * μ + (1 - μ * g k) / k := by
  intro k hk
  have h := (mul_le_mul_of_nonneg_left (hg k hk) hμ.le).trans_lt hsmall
  exact lt_add_of_pos_right _ (div_pos (sub_pos.mpr h) hk)

/-- The exact finite superlinear counterexample to singleton attainment in
Corollary 3.4. This scalar outline is applied to the constant one function. -/
noncomputable def plateau (x : ℝ) : ℝ :=
  if x ≤ 1 then x ^ 2 else if x ≤ 2 then 2*x-1 else (x-2)^2+2*x-1

theorem plateau_min {x : ℝ} (hx : 0 < x) :
    2 ≤ (1 + plateau x) / x ∧ ((1 + plateau x) / x = 2 ↔ 1 ≤ x ∧ x ≤ 2) := by
  by_cases h₁ : x ≤ 1
  · rw [plateau, ite_eq_left h₁]
    constructor
    · apply (le_div_iff₀ hx).mpr
      nlinarith [sq_nonneg (x - 1)]
    · rw [div_eq_iff hx.ne']
      constructor
      · intro h
        have : (x - 1) ^ 2 = 0 := by nlinarith
        exact ⟨by linarith [sq_eq_zero_iff.mp this], by linarith⟩
      · intro h
        have : x = 1 := le_antisymm h₁ h.1
        norm_num [this]
  · by_cases h₂ : x ≤ 2
    · rw [plateau, ite_eq_right h₁, ite_eq_left h₂, div_eq_iff hx.ne']
      constructor
      · apply (le_div_iff₀ hx).mpr
        ring_nf
        exact le_rfl
      · simp [show 1 ≤ x by linarith, h₂]
    · rw [plateau, ite_eq_right h₁, ite_eq_right h₂]
      have hh : 2 < (1 + ((x-2)^2+2*x-1)) / x := by
        apply (lt_div_iff₀ hx).mpr
        nlinarith [sq_pos_of_pos (show 0 < x - 2 by linarith)]
      exact ⟨hh.le, ⟨fun h => (hh.ne' h).elim, fun h => (h₂ h.2).elim⟩⟩

end Amemiya
