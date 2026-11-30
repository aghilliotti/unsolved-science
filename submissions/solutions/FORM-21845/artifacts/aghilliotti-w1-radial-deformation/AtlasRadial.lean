import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

namespace AtlasRadial

abbrev Cell := ℂ × ℂ × ℂ

def squareRadius (x : Cell) : ℝ :=
  (1 + Complex.normSq x.1) * (Complex.normSq x.2.1 + Complex.normSq x.2.2)

def cost (t : ℂ) (x : Cell) : ℝ := Complex.normSq t * squareRadius x

def domain (t : ℂ) : Set Cell := {x | cost t x < 1}

noncomputable def cross (x : Cell) : Cell :=
  (x.1⁻¹, x.1 * x.2.1, x.1 * x.2.2)

def scale (r : ℝ) (x : Cell) : Cell :=
  (x.1, (r : ℂ) * x.2.1, (r : ℂ) * x.2.2)

theorem normSq_front_le (x : Cell) : Complex.normSq x.2.1 ≤ squareRadius x := by
  unfold squareRadius
  have hz := Complex.normSq_nonneg x.1
  have ha := Complex.normSq_nonneg x.2.1
  have hb := Complex.normSq_nonneg x.2.2
  nlinarith [mul_nonneg hz (add_nonneg ha hb)]

theorem cost_nonneg (t : ℂ) (x : Cell) : 0 ≤ cost t x := by
  unfold cost squareRadius
  exact mul_nonneg (Complex.normSq_nonneg _) (mul_nonneg
    (add_nonneg zero_le_one (Complex.normSq_nonneg _))
    (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)))

theorem domain_zero : domain 0 = Set.univ := by
  ext x
  simp [domain, cost]

theorem cross_involution (x : Cell) (hx : x.1 ≠ 0) : cross (cross x) = x := by
  rcases x with ⟨z,a,b⟩
  simp only [cross, inv_inv, Prod.mk.injEq, true_and] at *
  constructor <;> rw [← mul_assoc, inv_mul_cancel₀ hx, one_mul]

theorem radius_cross (x : Cell) (hx : x.1 ≠ 0) : squareRadius (cross x) = squareRadius x := by
  let u := Complex.normSq x.1
  have hu : u ≠ 0 := by simpa [u] using hx
  simp only [cross, squareRadius, Complex.normSq_inv, Complex.normSq_mul]
  change (1 + u⁻¹) * (u * Complex.normSq x.2.1 + u * Complex.normSq x.2.2) =
     (1 + u) * (Complex.normSq x.2.1 + Complex.normSq x.2.2)
  field_simp [hu]
  ring

theorem cost_cross (t : ℂ) (x : Cell) (hx : x.1 ≠ 0) :
    cost t (cross x) = cost t x := by
  simp [cost, radius_cross x hx]

theorem cost_scale (t : ℂ) (r : ℝ) (x : Cell) :
    cost t (scale r x) = r^2 * cost t x := by
  simp [cost, squareRadius, scale, Complex.normSq_mul, Complex.normSq_ofReal]
  ring

theorem scale_cross (r : ℝ) (x : Cell) :
    cross (scale r x) = scale r (cross x) := by
  simp [scale, cross, mul_left_comm]

theorem scale_mul (r s : ℝ) (x : Cell) : scale r (scale s x) = scale (r*s) x := by
  simp [scale, mul_assoc]

theorem scale_one (x : Cell) : scale 1 x = x := by
  rcases x with ⟨z,a,b⟩
  simp [scale]

noncomputable def shrink (t : ℂ) (x : Cell) : Cell :=
  scale (Real.sqrt (1 + cost t x))⁻¹ x

noncomputable def expandRadius (t : ℂ) (x : Cell) : Cell :=
  scale (Real.sqrt (1 - cost t x))⁻¹ x

theorem cost_shrink (t : ℂ) (x : Cell) :
    cost t (shrink t x) = cost t x / (1 + cost t x) := by
  have h := cost_nonneg t x
  rw [shrink, cost_scale, inv_pow, Real.sq_sqrt (by linarith)]
  ring

theorem cost_expand (t : ℂ) (x : Cell) (hx : x ∈ domain t) :
    cost t (expandRadius t x) = cost t x / (1 - cost t x) := by
  have h : cost t x < 1 := hx
  rw [expandRadius, cost_scale, inv_pow, Real.sq_sqrt (by linarith)]
  ring

theorem shrink_mem (t : ℂ) (x : Cell) : shrink t x ∈ domain t := by
  have h := cost_nonneg t x
  change cost t (shrink t x) < 1
  rw [cost_shrink, div_lt_iff₀ (by linarith)]
  linarith

theorem sqrt_factors (a b : ℝ) (ha : 0 < a) (_hb : 0 < b) (hab : a*b = 1) :
    (Real.sqrt a)⁻¹ * (Real.sqrt b)⁻¹ = 1 := by
  rw [← mul_inv, ← Real.sqrt_mul ha.le, hab, Real.sqrt_one, inv_one]

theorem expand_shrink (t : ℂ) (x : Cell) : expandRadius t (shrink t x) = x := by
  have h := cost_nonneg t x
  have hp : 0 < 1 + cost t x := by linarith
  have hq : 0 < 1 - cost t (shrink t x) := by
    have hh : cost t (shrink t x) < 1 := shrink_mem t x
    linarith
  have hab : (1 - cost t (shrink t x)) * (1 + cost t x) = 1 := by
    rw [cost_shrink]
    field_simp [ne_of_gt hp]
    ring
  unfold expandRadius
  generalize hs : cost t (shrink t x) = y at *
  rw [shrink, scale_mul, sqrt_factors _ _ hq hp hab, scale_one]

theorem shrink_expand (t : ℂ) (x : Cell) (hx : x ∈ domain t) :
    shrink t (expandRadius t x) = x := by
  have hx' : cost t x < 1 := hx
  have hp : 0 < 1 - cost t x := by linarith
  have hq : 0 < 1 + cost t (expandRadius t x) := by
    have hh := cost_nonneg t (expandRadius t x)
    linarith
  have hab : (1 + cost t (expandRadius t x)) * (1 - cost t x) = 1 := by
    rw [cost_expand _ _ hx]
    field_simp [ne_of_gt hp]
    ring
  unfold shrink
  generalize hs : cost t (expandRadius t x) = y at *
  rw [expandRadius, scale_mul, sqrt_factors _ _ hq hp hab, scale_one]

theorem shrink_cross (t : ℂ) (x : Cell) (hx : x.1 ≠ 0) :
    shrink t (cross x) = cross (shrink t x) := by
  rw [shrink, cost_cross _ _ hx, ← scale_cross, shrink]

theorem expand_cross (t : ℂ) (x : Cell) (hx : x.1 ≠ 0) :
    expandRadius t (cross x) = cross (expandRadius t x) := by
  rw [expandRadius, cost_cross _ _ hx, ← scale_cross, expandRadius]

abbrev ParamCell := ℂ × Cell

def familyDomain : Set ParamCell := {y | cost y.1 y.2 < 1}

@[fun_prop]
theorem normSq_smooth : ContDiff ℝ ⊤ Complex.normSq := by
  have hre : ContDiff ℝ ⊤ Complex.re := Complex.reCLM.contDiff
  have him : ContDiff ℝ ⊤ Complex.im := Complex.imCLM.contDiff
  change ContDiff ℝ ⊤ (fun z : ℂ => z.re * z.re + z.im * z.im)
  fun_prop

theorem cost_smooth : ContDiff ℝ ⊤ (fun y : ParamCell => cost y.1 y.2) := by
  unfold cost squareRadius
  fun_prop

theorem family_open : IsOpen familyDomain :=
  isOpen_lt cost_smooth.continuous continuous_const

theorem shrink_smooth :
    ContDiff ℝ ⊤ (fun y : ParamCell => (y.1, shrink y.1 y.2)) := by
  have h₀ : ContDiff ℝ ⊤ (fun y : ParamCell => 1 + cost y.1 y.2) :=
    contDiff_const.add cost_smooth
  have hp (y : ParamCell) : 0 < 1 + cost y.1 y.2 := by
    have hy := cost_nonneg y.1 y.2
    linarith
  have h₁ := h₀.sqrt (fun y => (hp y).ne')
  have h₂ := h₁.inv (fun y => (Real.sqrt_pos.2 (hp y)).ne')
  have hc : ContDiff ℝ ⊤ (fun y : ParamCell => ((Real.sqrt (1 + cost y.1 y.2))⁻¹ : ℝ)) := h₂
  have hs : ContDiff ℝ ⊤ (fun y : ParamCell => (((Real.sqrt (1 + cost y.1 y.2))⁻¹ : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hc
  unfold shrink scale
  fun_prop

theorem expand_smooth :
    ContDiffOn ℝ ⊤ (fun y : ParamCell => (y.1, expandRadius y.1 y.2)) familyDomain := by
  have h₀ : ContDiff ℝ ⊤ (fun y : ParamCell => 1 - cost y.1 y.2) :=
    contDiff_const.sub cost_smooth
  have hp (y : ParamCell) (hy : y ∈ familyDomain) : 0 < 1 - cost y.1 y.2 := by
    exact sub_pos.mpr hy
  have h₁ := h₀.contDiffOn.sqrt (fun y hy => (hp y hy).ne')
  have h₂ := h₁.inv (fun y hy => (Real.sqrt_pos.2 (hp y hy)).ne')
  have hs : ContDiffOn ℝ ⊤
      (fun y : ParamCell => (((Real.sqrt (1 - cost y.1 y.2))⁻¹ : ℝ) : ℂ)) familyDomain :=
    Complex.ofRealCLM.contDiff.contDiffOn.comp h₂ (Set.mapsTo_univ _ _)
  unfold expandRadius scale
  fun_prop

/-- Holomorphicity of the actual tautological chart transition. -/
theorem cross_holomorphic : DifferentiableOn ℂ cross {x : Cell | x.1 ≠ 0} := by
  intro x hx
  have hz : x.1 ≠ 0 := hx
  unfold cross
  fun_prop

/-- Projection is a holomorphic submersion at each point of each chart. -/
theorem projection_submersion (y : ParamCell) :
    ∃ P : ParamCell →L[ℂ] ℂ, HasFDerivAt (fun z : ParamCell => z.1) P y ∧
      Function.Surjective P := by
  refine ⟨ContinuousLinearMap.fst ℂ ℂ Cell, ?_, ?_⟩
  · exact (ContinuousLinearMap.fst ℂ ℂ Cell).hasFDerivAt
  · intro t
    exact ⟨(t,0), rfl⟩

theorem family_fibers_nonempty (t : ℂ) : ∃ x : Cell, (t,x) ∈ familyDomain := by
  refine ⟨(0,0,0), ?_⟩
  simp [familyDomain, cost, squareRadius]

/-- The complete local data for a holomorphic function in the two standard charts. -/
structure HolomorphicPair (t : ℂ) where
  left : Cell → ℂ
  right : Cell → ℂ
  left_hol : DifferentiableOn ℂ left (domain t)
  right_hol : DifferentiableOn ℂ right (domain t)
  overlap : ∀ x ∈ domain t, x.1 ≠ 0 → left x = right (cross x)

def BoundedPair {t : ℂ} (f : HolomorphicPair t) : Prop :=
  ∃ M : ℝ, (∀ x ∈ domain t, ‖f.left x‖ ≤ M) ∧
           (∀ x ∈ domain t, ‖f.right x‖ ≤ M)

def ConstantPair {t : ℂ} (f : HolomorphicPair t) : Prop :=
  ∃ a : ℂ, (∀ x ∈ domain t, f.left x = a) ∧
           (∀ x ∈ domain t, f.right x = a)

/-- The central fiber has no bounded nonconstant holomorphic function. -/
theorem all_bounded_constant (f : HolomorphicPair 0) (h : BoundedPair f) :
    ConstantPair f := by
  obtain ⟨M,h₁,h₂⟩ := h
  rw [domain_zero] at h₁ h₂
  have hd₁ : Differentiable ℂ f.left := by
    simpa [domain_zero, differentiableOn_univ] using f.left_hol
  have hd₂ : Differentiable ℂ f.right := by
    simpa [domain_zero, differentiableOn_univ] using f.right_hol
  have hb₁ : Bornology.IsBounded (Set.range f.left) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨M, ?_⟩
    rintro _ ⟨x,rfl⟩
    exact h₁ x (Set.mem_univ _)
  have hb₂ : Bornology.IsBounded (Set.range f.right) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨M, ?_⟩
    rintro _ ⟨x,rfl⟩
    exact h₂ x (Set.mem_univ _)
  obtain ⟨a,ha⟩ := hd₁.exists_eq_const_of_bounded hb₁
  obtain ⟨b,hb⟩ := hd₂.exists_eq_const_of_bounded hb₂
  have hoe : (1, 0, 0) ∈ domain (0 : ℂ) := by simp [domain_zero]
  have hab := f.overlap (1, 0, 0) hoe (by simp)
  rw [ha, hb] at hab
  exact ⟨a, fun x _ => congrFun ha x, fun x _ => (congrFun hb x).trans hab.symm⟩

/-- The first ambient coordinate of the first bundle vector, multiplied by t. -/
def coordinate (t : ℂ) : HolomorphicPair t where
  left x := t * x.2.1
  right x := t * (x.1 * x.2.1)
  left_hol := by
    apply Differentiable.differentiableOn
    fun_prop
  right_hol := by
    apply Differentiable.differentiableOn
    fun_prop
  overlap := by
    intro x _ hx
    simp [cross, ← mul_assoc, inv_mul_cancel₀ hx]

theorem coordinate_sq_lt (t : ℂ) (x : Cell) (hx : x ∈ domain t) :
    Complex.normSq (t * x.2.1) < 1 := by
  rw [Complex.normSq_mul]
  have hh : cost t x < 1 := hx
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (normSq_front_le x)
    (Complex.normSq_nonneg _)) hh

theorem coordinate_bounded (t : ℂ) : BoundedPair (coordinate t) := by
  use 1
  constructor
  · intro x hx
    have h := coordinate_sq_lt t x hx
    rw [← Complex.sq_norm] at h
    change ‖t * x.2.1‖ ≤ 1
    nlinarith [norm_nonneg (t * x.2.1)]
  · intro x hx
    change ‖t * (x.1 * x.2.1)‖ ≤ 1
    by_cases hz : x.1 = 0
    · simp [hz]
    · have hc : cross x ∈ domain t := by
        show cost t (cross x) < 1
        rwa [cost_cross _ _ hz]
      have h := coordinate_sq_lt t (cross x) hc
      rw [← Complex.sq_norm] at h
      change ‖t * (x.1 * x.2.1)‖^2 < 1 at h
      nlinarith [norm_nonneg (t * (x.1 * x.2.1))]

theorem coordinate_nonconstant {t : ℂ} (ht : t ≠ 0) :
    ¬ ConstantPair (coordinate t) := by
  intro h
  obtain ⟨a,h₁,_⟩ := h
  have hzero : (0, 0, 0) ∈ domain t := by simp [domain, cost, squareRadius]
  have ha := h₁ (0, 0, 0) hzero
  simp [coordinate] at ha
  let x : Cell := (0, (2 * t)⁻¹, 0)
  have hmul : t * x.2.1 = (2 : ℂ)⁻¹ := by
    simp [x, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ ht]
  have hx : x ∈ domain t := by
    change cost t x < 1
    simp only [cost, squareRadius, x, Complex.normSq_zero, add_zero, one_mul]
    rw [← Complex.normSq_mul]
    change Complex.normSq (t * x.2.1) < 1
    rw [hmul, Complex.normSq_inv]
    norm_num [Complex.normSq_apply]
  have hh := h₁ x hx
  change t * x.2.1 = a at hh
  rw [hmul, ← ha] at hh
  norm_num at hh

/-- The exact two-chart analytic invariant separating every noncentral fiber. -/
theorem noncentral_distinction {t : ℂ} (ht : t ≠ 0) :
    (∀ f : HolomorphicPair 0, BoundedPair f → ConstantPair f) ∧
    ∃ f : HolomorphicPair t, BoundedPair f ∧ ¬ ConstantPair f :=
  ⟨all_bounded_constant, coordinate t, coordinate_bounded t, coordinate_nonconstant ht⟩

end AtlasRadial
