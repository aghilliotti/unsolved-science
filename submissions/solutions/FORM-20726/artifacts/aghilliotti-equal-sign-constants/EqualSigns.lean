import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic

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

#print axioms two_means_involution
#print axioms normalized_mean_power
#print axioms normalized_mean_power_attains
#print axioms rank_one_strict_unbalanced
#print axioms uniform_limiting_gap
#print axioms popov_two_cell_norm_comparison

end EqualSigns
