import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.PSeries
import Mathlib.Tactic

open MeasureTheory Set Filter Topology

namespace ExceptionalSlabs

noncomputable def exponent (n : ℕ) : ℝ := (n : ℝ)^3

theorem cubic_gap_condition :
    StrictMono exponent ∧ Summable (fun n : ℕ => (exponent (n+1) - exponent n)⁻¹) := by
  constructor
  · intro m n hmn
    exact pow_lt_pow_left₀ (by exact_mod_cast hmn) (by positivity) (by decide)
  · have hs : Summable (fun n : ℕ => (1/(n:ℝ)^2 : ℝ)) :=
      Real.summable_one_div_nat_pow.mpr (by decide)
    have hs' : Summable (fun n : ℕ => (1/((n+1 : ℕ):ℝ)^2 : ℝ)) :=
      (summable_nat_add_iff 1).mpr hs
    apply Summable.of_nonneg_of_le _ _ hs'
    · intro n
      apply inv_nonneg.mpr
      simp only [exponent, Nat.cast_add, Nat.cast_one]
      nlinarith [Nat.cast_nonneg (α := ℝ) n, sq_nonneg (n : ℝ)]
    · intro n
      rw [← one_div]
      apply one_div_le_one_div_of_le (by positivity)
      simp only [exponent, Nat.cast_add, Nat.cast_one]
      nlinarith [Nat.cast_nonneg (α := ℝ) n]

noncomputable def F (z : ℂ × ℂ) : ℂ := 1 + Complex.exp z.1

theorem entire : Differentiable ℂ F := by
  unfold F
  fun_prop

noncomputable def surface (x y : ℝ × ℝ) : ℂ × ℂ :=
  ((x.1 : ℂ) + (y.1 : ℂ)*Complex.I, (x.2 : ℂ) + (y.2 : ℂ)*Complex.I)

noncomputable def maxMod (x : ℝ × ℝ) : ℝ :=
  sSup (range (fun y : ℝ × ℝ => ‖F (surface x y)‖))

noncomputable def maxTerm (x : ℝ × ℝ) : ℝ := max 1 (Real.exp x.1)

theorem maxMod_formula (x : ℝ × ℝ) : maxMod x = 1 + Real.exp x.1 := by
  have pointwise (y : ℝ × ℝ) : ‖F (surface x y)‖ ≤ 1 + Real.exp x.1 := by
    dsimp [F, surface]
    calc
      _ ≤ ‖(1:ℂ)‖ + ‖Complex.exp ((x.1:ℂ) + (y.1:ℂ)*Complex.I)‖ := norm_add_le _ _
      _ = _ := by simp [Complex.norm_exp]
  have attained : ‖F (surface x 0)‖ = 1 + Real.exp x.1 := by
    dsimp [F, surface]
    simp only [zero_mul, add_zero, ← Complex.ofReal_exp,
      ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs]
    exact abs_of_pos (by positivity)
  apply le_antisymm
  · exact csSup_le ⟨_,⟨0,rfl⟩⟩ (by rintro _ ⟨y,rfl⟩; exact pointwise y)
  · rw [← attained]
    exact le_csSup ⟨_,by rintro _ ⟨y,rfl⟩; exact pointwise y⟩ ⟨0,rfl⟩

theorem slab_excess (x : ℝ × ℝ) (W : ℝ) (hx : 0 ≤ x.1) (hW : x.1 ≤ W) :
    1 + Real.exp (-W) ≤ maxMod x / maxTerm x := by
  have h1 := Real.one_le_exp hx
  rw [maxMod_formula, maxTerm, max_eq_right h1]
  have he := Real.exp_pos x.1
  have hl := Real.exp_le_exp.mpr (show -W ≤ -x.1 by linarith)
  calc
    1+Real.exp (-W) ≤ 1 + Real.exp (-x.1) := by linarith
    _ = (1 + Real.exp x.1)/Real.exp x.1 := by
      rw [Real.exp_neg]
      field_simp
      ring

def rad (x : ℝ × ℝ) : ℝ := |x.1| + |x.2|

def ball (r : ℝ) : Set (ℝ × ℝ) := {x | rad x ≤ r}

/-- The upper half of the source's uniform max-modulus limit outside E. -/
def outsideLimit (E : Set (ℝ × ℝ)) : Prop :=
  ∀ ε > 0, ∃ T, ∀ x : ℝ × ℝ, T ≤ rad x → x ∉ E → maxMod x / maxTerm x < 1 + ε

theorem forced_strip
    (E : Set (ℝ × ℝ)) (h : outsideLimit E) (W : ℝ) :
    ∃ T : ℝ, ∀ x : ℝ × ℝ, 0 ≤ x.1 → x.1 ≤ W → T ≤ rad x → x ∈ E := by
  obtain ⟨T,hT⟩ := h (Real.exp (-W)) (Real.exp_pos _)
  refine ⟨T,fun x hx hW hR => ?_⟩
  by_contra hnot
  exact (not_lt_of_ge (slab_excess x W hx hW)) (hT x hR hnot)

theorem exceptional_growth
    (E : Set (ℝ × ℝ)) (h : outsideLimit E) (K : ℝ) (hK : 0 < K) :
    ∀ᶠ r in atTop, ENNReal.ofReal (K*r) ≤ volume (E ∩ ball r) := by
  let W := 4*K
  have hW : 0 < W := by dsimp [W]; positivity
  obtain ⟨T,hT⟩ := forced_strip E h W
  apply eventually_atTop.mpr
  refine ⟨max (2*W) (4*T), fun r hr => ?_⟩
  have hWr := (le_max_left (2*W) (4*T)).trans hr
  have hTr := (le_max_right (2*W) (4*T)).trans hr
  have hr₀ : 0 ≤ r := by linarith
  have incl : Icc 0 W ×ˢ Icc (r/4) (r/2) ⊆ E ∩ ball r := by
    intro x hx
    have ha := hx.1.1
    have hb := hx.1.2
    have hc := hx.2.1
    have hd := hx.2.2
    have him : 0 ≤ x.2 := by linarith
    have hrad : rad x = x.1 + x.2 := by rw [rad, abs_of_nonneg ha, abs_of_nonneg him]
    exact ⟨hT x ha hb (by rw [hrad]; linarith), by show rad x ≤ r; rw [hrad]; linarith⟩
  calc
    ENNReal.ofReal (K*r) = volume (Icc 0 W ×ˢ Icc (r/4) (r/2)) := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc, sub_zero,
        ← ENNReal.ofReal_mul hW.le]
      congr 1
      dsimp [W]
      ring
    _ ≤ volume (E ∩ ball r) := measure_mono incl

theorem conjecture_two_false :
    ¬ ∃ E : Set (ℝ × ℝ), outsideLimit E ∧
      ∃ C > 0, ∀ᶠ r in atTop, volume (E ∩ ball r) ≤ ENNReal.ofReal (C*r) := by
  rintro ⟨E,hE,C,hC,hbound⟩
  have hg := exceptional_growth E hE (C+1) (by linarith)
  obtain ⟨r, hp, hl, hu⟩ := ((eventually_ge_atTop (1:ℝ)).and (hg.and hbound)).exists
  have hr0 : 0 ≤ C*r := by positivity
  have hle := (ENNReal.ofReal_le_ofReal_iff hr0).mp (hl.trans hu)
  nlinarith

open Finset in
noncomputable def dirichletTerm (n : ℕ × ℕ) (z : ℂ × ℂ) : ℂ :=
  if n = (0,0) ∨ n = (1,0) then
    Complex.exp ((exponent n.1 : ℂ)*z.1 + (exponent n.2 : ℂ)*z.2)
  else 0

theorem exponent_diverges : Tendsto exponent atTop atTop := by
  apply tendsto_atTop.mpr
  intro a
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h1 := (tendsto_atTop.mp ht) (max 1 a)
  filter_upwards [h1] with n hn
  have hn1 : (1:ℝ) ≤ n := (le_max_left _ _).trans hn
  have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hn1 2
  have hh' : (1:ℝ) ≤ (n:ℝ)^2 := by simpa using hh
  exact ((le_max_right _ _).trans hn).trans
    (by simpa only [exponent, pow_succ, one_mul] using
      mul_le_mul_of_nonneg_right hh' (Nat.cast_nonneg n))

open Finset in
theorem dirichlet_expansion (z : ℂ × ℂ) :
    Summable (fun n => ‖dirichletTerm n z‖) ∧
      F z = ∑' n : ℕ × ℕ, dirichletTerm n z := by
  let support : Finset (ℕ × ℕ) := {(0,0),(1,0)}
  have h0 (n : ℕ × ℕ) (hn : n ∉ support) : dirichletTerm n z = 0 := by
    have hne : ¬ (n = (0,0) ∨ n = (1,0)) := by simpa [support] using hn
    simp [dirichletTerm, hne]
  refine ⟨summable_of_ne_finset_zero (s := support) fun n hn => by rw [h0 n hn, norm_zero], ?_⟩
  rw [tsum_eq_sum (s := support) h0]
  have hneq : ((0,0) : ℕ × ℕ) ≠ (1,0) := by decide
  simp [support, hneq, F, dirichletTerm, exponent]

theorem maximal_term_expansion (x : ℝ × ℝ) :
    maxTerm x = sSup (range (fun n : ℕ × ℕ => ‖dirichletTerm n (surface x 0)‖)) := by
  have h0 : ‖dirichletTerm (0,0) (surface x 0)‖ = 1 := by
    simp [dirichletTerm, exponent]
  have h1 : ‖dirichletTerm (1,0) (surface x 0)‖ = Real.exp x.1 := by
    simp [dirichletTerm, exponent, surface, Complex.norm_exp]
  have hle (n : ℕ × ℕ) : ‖dirichletTerm n (surface x 0)‖ ≤ maxTerm x := by
    by_cases hn : n = (0,0) ∨ n = (1,0)
    · obtain rfl | rfl := hn
      · rw [h0]
        exact le_max_left _ _
      · rw [h1]
        exact le_max_right _ _
    · simp [dirichletTerm, hn]
      exact (zero_le_one).trans (le_max_left _ _)
  have hb : BddAbove (range (fun n : ℕ × ℕ => ‖dirichletTerm n (surface x 0)‖)) :=
    ⟨maxTerm x, by rintro _ ⟨n,rfl⟩; exact hle n⟩
  apply le_antisymm
  · apply max_le
    · rw [← h0]
      exact le_csSup hb ⟨(0,0),rfl⟩
    · rw [← h1]
      exact le_csSup hb ⟨(1,0),rfl⟩
  · exact csSup_le ⟨_,⟨(0,0),rfl⟩⟩ (by rintro _ ⟨n,rfl⟩; exact hle n)

theorem source_conjecture_2_counterexample :
    StrictMono exponent ∧ Tendsto exponent atTop atTop ∧
    Summable (fun n : ℕ => (exponent (n+1) - exponent n)⁻¹) ∧
    Differentiable ℂ F ∧
    (∀ z : ℂ × ℂ, Summable (fun n => ‖dirichletTerm n z‖) ∧
      F z = ∑' n : ℕ × ℕ, dirichletTerm n z) ∧
    (∀ x : ℝ × ℝ, maxTerm x = sSup (range (fun n : ℕ × ℕ =>
      ‖dirichletTerm n (surface x 0)‖))) ∧
    (¬ ∃ E : Set (ℝ × ℝ), outsideLimit E ∧
      ∃ C > 0, ∀ᶠ r in atTop, volume (E ∩ ball r) ≤ ENNReal.ofReal (C*r)) :=
  ⟨cubic_gap_condition.1,exponent_diverges,cubic_gap_condition.2,entire,
    dirichlet_expansion,maximal_term_expansion,conjecture_two_false⟩

#print axioms source_conjecture_2_counterexample

end ExceptionalSlabs
