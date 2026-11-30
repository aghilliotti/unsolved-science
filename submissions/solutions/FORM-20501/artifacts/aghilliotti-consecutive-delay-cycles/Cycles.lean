import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.GroupWithZero

open scoped BigOperators

namespace SymmetricDelay

/-- The delay obtained by reading the original recurrence at output time n+1. -/
theorem delay_shift (k i : ℕ) (hi : 1 ≤ i ∧ i ≤ k) :
    2 ≤ i + 1 ∧ i + 1 ≤ k + 1 := by omega

/-- Reflection in period k+3 preserves the delay set of Conjecture 2. -/
theorem delay_reflect (k d : ℕ) (hd : d ≤ k + 3) :
    (2 ≤ d ∧ d ≤ k + 1) ↔ (2 ≤ k + 3 - d ∧ k + 3 - d ≤ k + 1) := by
  omega

theorem delay_reflect_twice (k d : ℕ) (hd : d ≤ k + 3) :
    k + 3 - (k + 3 - d) = d := by omega

section Energy

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def quadratic (w : ι → ι → ℝ) (v : ι → ℝ) : ℝ :=
  (∑ i, ∑ j, w i j * v i * v j) / 2

noncomputable def energy (G : ℝ → ℝ) (w : ι → ι → ℝ) (v : ι → ℝ) : ℝ :=
  (∑ i, G (v i)) + quadratic w v

private theorem quadratic_increment (w : ι → ι → ℝ) (hsym : ∀ i j, w i j = w j i)
    (hdiag : ∀ i, w i i = 0) (v : ι → ℝ) (i : ι) (δ : ℝ) :
    quadratic w (fun j => v j + if j = i then δ else 0) - quadratic w v =
      δ * ∑ j, w i j * v j := by
  let f : ι → ℝ := fun j => if j = i then δ else 0
  change (∑ a, ∑ b, w a b * (v a + f a) * (v b + f b)) / 2 -
    (∑ a, ∑ b, w a b * v a * v b) / 2 = _
  have hexpand : (∑ a, ∑ b, w a b * (v a + f a) * (v b + f b)) =
      (∑ a, ∑ b, w a b * v a * v b) +
      (∑ a, ∑ b, w a b * f a * v b) +
      (∑ a, ∑ b, w a b * v a * f b) +
      (∑ a, ∑ b, w a b * f a * f b) := by
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring
  have hrow : (∑ a, ∑ b, w a b * f a * v b) = δ * ∑ j, w i j * v j := by
    simp [f, apply_ite, Finset.sum_ite_irrel, Finset.mul_sum, mul_left_comm, mul_comm]
  have hcol : (∑ a, ∑ b, w a b * v a * f b) = (∑ a, ∑ b, w a b * f a * v b) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    rw [hsym b a]
    ring
  have hself : (∑ a, ∑ b, w a b * f a * f b) = 0 := by
    simp [f, apply_ite, hdiag]
  rw [hexpand, hself, hcol, hrow]
  ring

/-- Exact restriction of the energy to one coordinate. The coupled part is affine
in that coordinate, with slope given by the weighted neighbor sum. -/
theorem energy_increment (G : ℝ → ℝ) (w : ι → ι → ℝ)
    (hsym : ∀ i j, w i j = w j i) (hdiag : ∀ i, w i i = 0)
    (v : ι → ℝ) (i : ι) (δ : ℝ) :
    energy G w (fun j => v j + if j = i then δ else 0) - energy G w v =
      G (v i + δ) - G (v i) + δ * ∑ j, w i j * v j := by
  have hsep : (∑ j, G (v j + if j = i then δ else 0)) - ∑ j, G (v j) =
      G (v i + δ) - G (v i) := by
    rw [← Finset.sum_sub_distrib]
    have hpoint (j : ι) : G (v j + if j = i then δ else 0) - G (v j) =
        (if j = i then G (v j + δ) - G (v j) else 0) := by
      split <;> simp_all
    simp [hpoint]
  have hquad := quadratic_increment w hsym hdiag v i δ
  unfold energy
  rw [← hsep, ← hquad]
  ring

end Energy
end SymmetricDelay

namespace SixCycle

/-- Opposite pairs satisfy the six periodic recurrence equations after clearing
the positive denominators. The even entries are a,b,c and the opposite entries x,y,z. -/
def Equations (α a b c x y z : ℝ) : Prop :=
  a+(a*b*c)*x = α ∧ b+(a*b*c)*y = α ∧ c+(a*b*c)*z = α ∧
  x+(x*y*z)*a = α ∧ y+(x*y*z)*b = α ∧ z+(x*y*z)*c = α

/-- If a positive solution of the paired system is not constant, both products
are exactly one and each opposite pair sums to the parameter. -/
theorem paired_classification {α a b c x y z : ℝ}
    (hα : 0 < α) (ha0 : 0 < a) (hx0 : 0 < x)
    (h : Equations α a b c x y z) :
    (a = b ∧ a = c ∧ a = x ∧ x = y ∧ x = z) ∨
    (a*b*c = 1 ∧ x*y*z = 1 ∧ a+x = α ∧ b+y = α ∧ c+z = α) := by
  obtain ⟨ha,hb,hc,hx,hy,hz⟩ := h
  let U := a*b*c
  let V := x*y*z
  change a+U*x = α at ha
  change b+U*y = α at hb
  change c+U*z = α at hc
  change x+V*a = α at hx
  change y+V*b = α at hy
  change z+V*c = α at hz
  by_cases hs : U*V = 1
  · right
    have hUα : U*α = α := by linear_combination ha - U*hx + a*hs
    have hU : U = 1 := by
      apply mul_right_cancel₀ hα.ne'
      simpa using hUα
    have hV : V = 1 := by simpa [hU] using hs
    exact ⟨hU,hV,by simpa [hU] using ha,by simpa [hU] using hb,by simpa [hU] using hc⟩
  · left
    have hD : 1-U*V ≠ 0 := sub_ne_zero.mpr (Ne.symm hs)
    have hab' : (1-U*V)*(a-b) = 0 := by linear_combination ha - hb - U*(hx-hy)
    have hac' : (1-U*V)*(a-c) = 0 := by linear_combination ha - hc - U*(hx-hz)
    have hab : a = b := sub_eq_zero.mp ((mul_eq_zero.mp hab').resolve_left hD)
    have hac : a = c := sub_eq_zero.mp ((mul_eq_zero.mp hac').resolve_left hD)
    have hxy : x = y := by rw [← hab] at hy; linarith
    have hxz : x = z := by rw [← hac] at hz; linarith
    have ha' : a+(a*a*a)*x = α := by simpa [U, ← hab, ← hac] using ha
    have hx' : x+(x*x*x)*a = α := by simpa [V, ← hxy, ← hxz] using hx
    have hfactor : (a-x)*(1+a*x*(a+x)) = 0 := by linear_combination ha' - hx'
    have hax : a = x := sub_eq_zero.mp ((mul_eq_zero.mp hfactor).resolve_right
      (by positivity : 1+a*x*(a+x) ≠ 0))
    exact ⟨hab,hac,hax,hxy,hxz⟩

private theorem paired_product_le {α a x : ℝ} (hα : 0 < α) (ha : a+x = α)
    (ht : α ≤ 2) : a*x ≤ 1 := by
  have hsq : α^2 ≤ 2^2 := (sq_le_sq₀ hα.le (by norm_num)).2 ht
  nlinarith [sq_nonneg (a-x), congrArg (fun t : ℝ => t^2) ha]

private theorem each_product_eq_one {u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hu' : u ≤ 1) (hv' : v ≤ 1) (hw' : w ≤ 1) (h : u*v*w = 1) :
    u = 1 := by
  refine le_antisymm hu' ?_
  have h1 : u*v*w ≤ u*v*1 := mul_le_mul_of_nonneg_left hw' (mul_nonneg hu hv)
  have h2 := mul_le_mul_of_nonneg_left hv' hu
  linarith

/-- At α ≤ 2 the singular branch contains only the equal six entries,
and in that branch necessarily α = 2. -/
theorem sharp_exclusion {α a b c x y z : ℝ}
    (hα : 0 < α) (ht : α ≤ 2) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hU : a*b*c = 1) (hV : x*y*z = 1)
    (hax : a+x = α) (hby : b+y = α) (hcz : c+z = α) :
    α = 2 ∧ a = 1 ∧ b = 1 ∧ c = 1 ∧ x = 1 ∧ y = 1 ∧ z = 1 := by
  have hP : (a*x)*(b*y)*(c*z) = 1 := calc
    _ = (a*b*c)*(x*y*z) := by ring
    _ = 1 := by rw [hU,hV,one_mul]
  have hax' := paired_product_le hα hax ht
  have hby' := paired_product_le hα hby ht
  have hcz' := paired_product_le hα hcz ht
  have eu := each_product_eq_one (mul_nonneg ha.le hx.le) (mul_nonneg hb.le hy.le)
    hax' hby' hcz' hP
  have ev := each_product_eq_one (mul_nonneg hb.le hy.le) (mul_nonneg hc.le hz.le)
    hby' hcz' hax' (by linear_combination hP)
  have ew := each_product_eq_one (mul_nonneg hc.le hz.le) (mul_nonneg ha.le hx.le)
    hcz' hax' hby' (by linear_combination hP)
  have hsq : α^2 ≤ 2^2 := (sq_le_sq₀ hα.le (by norm_num)).2 ht
  have gleich (u v : ℝ) (hprod : u*v = 1) (hsum : u+v = α) (hu : 0 < u) :
      u = 1 ∧ v = 1 := by
    have hv0 : (u-v)^2 ≤ 0 := by
      nlinarith [congrArg (fun t : ℝ => t^2) hsum]
    have hdiff : u-v = 0 := sq_eq_zero_iff.mp (le_antisymm hv0 (sq_nonneg _))
    have huv : u = v := sub_eq_zero.mp hdiff
    have hp : u^2 = 1 := by rw [← huv] at hprod; nlinarith
    have hu1 : u = 1 := (sq_eq_sq₀ hu.le (by norm_num)).mp (by simpa using hp)
    exact ⟨hu1,huv.symm.trans hu1⟩
  obtain ⟨ha1,hx1⟩ := gleich a x eu hax ha
  obtain ⟨hb1,hy1⟩ := gleich b y ev hby hb
  obtain ⟨hc1,hz1⟩ := gleich c z ew hcz hc
  exact ⟨by linarith,ha1,hb1,hc1,hx1,hy1,hz1⟩

/-- The complementary-product condition is sufficient for the periodic system. -/
theorem paired_construction {α a b c : ℝ} (hU : a*b*c = 1)
    (hV : (α-a)*(α-b)*(α-c) = 1) :
    Equations α a b c (α-a) (α-b) (α-c) := by
  simp [Equations, hU, hV]

/-- Every α>2 has a positive nonconstant six-cycle, expressed using one
real root t of the complementary product equation on (1,α). -/
theorem cycle_exists {α : ℝ} (hα : 2 < α) :
    ∃ t : ℝ, 1 < t ∧ t < α ∧ 0 < t⁻¹ ∧ 0 < α-t ∧ 0 < α-t⁻¹ ∧ 0 < α-1 ∧
      Equations α t t⁻¹ 1 (α-t) (α-t⁻¹) (α-1) := by
  let f : ℝ → ℝ := fun t => (α-t)*(α-t⁻¹)*(α-1)
  have hf : ContinuousOn f (Set.Icc 1 α) := by
    have hInv : ContinuousOn (fun t : ℝ => t⁻¹) (Set.Icc 1 α) :=
      continuousOn_id.inv₀ (by intro t ht; change t ≠ 0; linarith [ht.1])
    exact ((continuousOn_const.sub continuousOn_id).mul
      (continuousOn_const.sub hInv)).mul continuousOn_const
  have ha : 1 ≤ α := by linarith
  have h1 : 1 < f 1 := by
    have hpos : 1 < α-1 := by linarith
    change 1 < (α-1)*(α-(1:ℝ)⁻¹)*(α-1)
    rw [inv_one]
    nlinarith [mul_pos (sub_pos.mpr hpos) (sq_pos_of_pos (by linarith : 0 < α-1))]
  have h0 : f α = 0 := by simp [f]
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc' ha hf
    (show (1 : ℝ) ∈ Set.Icc (f α) (f 1) by rw [h0]; exact ⟨by norm_num,h1.le⟩)
  have ht1 : 1 < t := by
    rcases eq_or_lt_of_le ht.1 with e | h
    · rw [← e] at he
      linarith
    · exact h
  have htα : t < α := by
    rcases eq_or_lt_of_le ht.2 with e | h
    · rw [e, h0] at he
      norm_num at he
    · exact h
  have hi : 0 < t⁻¹ := inv_pos.mpr (by linarith)
  have hi' : t⁻¹ ≤ 1 := by
    simpa using (inv_le_inv₀ (by linarith : 0 < t) (by norm_num : 0 < (1 : ℝ))).2 ht1.le
  refine ⟨t,ht1,htα,hi,by linarith,by linarith,by linarith,?_⟩
  apply paired_construction
  · rw [mul_one, mul_inv_cancel₀ (show t ≠ 0 by linarith)]
  · exact he

end SixCycle

namespace SymmetricDelay
open Set Filter Topology
open scoped Interval

noncomputable def logarithmicSlope (α cap x : ℝ) : ℝ :=
  x - Real.log (α - Real.exp (min x cap))

noncomputable def primitive (α cap x : ℝ) : ℝ :=
  ∫ t in 0..x, logarithmicSlope α cap t

lemma slope_continuous {α cap : ℝ} (hcap : Real.exp cap < α) :
    Continuous (logarithmicSlope α cap) := by
  unfold logarithmicSlope
  apply continuous_id.sub
  apply Continuous.log (continuous_const.sub (Real.continuous_exp.comp (continuous_id.min continuous_const)))
  intro t
  exact ne_of_gt (sub_pos.mpr ((Real.exp_le_exp.mpr (min_le_right t cap)).trans_lt hcap))

lemma primitive_deriv {α cap : ℝ} (hcap : Real.exp cap < α) (t : ℝ) :
    HasDerivAt (primitive α cap) (logarithmicSlope α cap t) t :=
  ((slope_continuous hcap).integral_hasStrictDerivAt 0 t).hasDerivAt

lemma slope_minus_id_monotone {α cap : ℝ} (hcap : Real.exp cap < α) :
    Monotone (fun x => logarithmicSlope α cap x - x) := by
  intro x y hxy
  have hpos : 0 < α - Real.exp (min y cap) :=
    sub_pos.mpr ((Real.exp_le_exp.mpr (min_le_right y cap)).trans_lt hcap)
  have hle : α - Real.exp (min y cap) ≤ α - Real.exp (min x cap) :=
    sub_le_sub_left (Real.exp_le_exp.mpr (min_le_min_right cap hxy)) _
  have hlog := Real.log_le_log hpos hle
  unfold logarithmicSlope
  linarith

theorem primitive_strong {α cap : ℝ} (hcap : Real.exp cap < α) (x y : ℝ) :
    (y-x)^2/2 ≤ primitive α cap y - primitive α cap x -
      logarithmicSlope α cap x * (y-x) := by
  let f : ℝ → ℝ := fun t => primitive α cap t - logarithmicSlope α cap x * (t-x) - (t-x)^2/2
  have hf (t : ℝ) : HasDerivAt f
      ((logarithmicSlope α cap t - t) - (logarithmicSlope α cap x - x)) t := by
    have ht := (hasDerivAt_id t).sub_const x
    have hd := ((primitive_deriv hcap t).sub (ht.const_mul (logarithmicSlope α cap x))).sub
      ((ht.pow 2).div_const 2)
    convert hd using 1
    · rfl
    · dsimp
      ring
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun t => (hf t).continuousAt
  rcases le_total x y with hxy | hyx
  · have hm : MonotoneOn f (Ici x) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici x) hc.continuousOn
        (fun t _ => (hf t).differentiableAt.differentiableWithinAt)
      intro t ht
      rw [(hf t).deriv]
      have hxt : x ≤ t := interior_subset ht
      exact sub_nonneg.mpr (slope_minus_id_monotone hcap hxt)
    have hcomp := hm (show x ∈ Ici x from mem_Ici.mpr le_rfl) (show y ∈ Ici x from hxy) hxy
    dsimp [f] at hcomp
    linarith
  · have hm : AntitoneOn f (Iic x) := by
      apply antitoneOn_of_deriv_nonpos (convex_Iic x) hc.continuousOn
        (fun t _ => (hf t).differentiableAt.differentiableWithinAt)
      intro t ht
      rw [(hf t).deriv]
      have htx : t ≤ x := interior_subset ht
      exact sub_nonpos.mpr (slope_minus_id_monotone hcap htx)
    have hcomp := hm (show y ∈ Iic x from hyx) (show x ∈ Iic x from mem_Iic.mpr le_rfl) hyx
    dsimp [f] at hcomp
    linarith

end SymmetricDelay

namespace SymmetricDelay
open Set Filter Topology
open scoped BigOperators
section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def gradientEntry (α cap : ℝ) (w : ι → ι → ℝ)
    (v : ι → ℝ) (i : ι) : ℝ :=
  logarithmicSlope α cap (v i) + ∑ j, w i j * v j

theorem coordinate_decrease {α cap : ℝ} (hcap : Real.exp cap < α)
    {w : ι → ι → ℝ} (hsym : ∀ i j, w i j = w j i) (hdiag : ∀ i, w i i = 0)
    (v : ι → ℝ) (i : ι) (a : ℝ)
    (hcrit : logarithmicSlope α cap a + ∑ j, w i j * v j = 0) :
    (a-v i)^2/2 ≤ energy (primitive α cap) w v -
      energy (primitive α cap) w (Function.update v i a) := by
  have hform : Function.update v i a = fun j => v j + if j=i then a-v i else 0 := by
    funext j
    by_cases hij : j=i
    · subst j
      simp
    · simp [hij]
  have hchange := energy_increment (primitive α cap) w hsym hdiag v i (a-v i)
  rw [← hform, show v i + (a-v i) = a by ring] at hchange
  have hstrong := primitive_strong hcap a (v i)
  have hlin := congrArg (fun z : ℝ => (a-v i)*z) hcrit
  nlinarith [hchange]

theorem coordinate_gradient {α cap : ℝ} (hcap : Real.exp cap < α)
    {w : ι → ι → ℝ} (hsym : ∀ i j, w i j = w j i) (hdiag : ∀ i, w i i = 0)
    (v : ι → ℝ) (i : ι) :
    HasDerivAt (fun a => energy (primitive α cap) w (Function.update v i a))
      (gradientEntry α cap w v i) (v i) := by
  have hform (a : ℝ) : Function.update v i a = fun j => v j + if j=i then a-v i else 0 := by
    funext j
    by_cases hij : j=i
    · subst j
      simp
    · simp [hij]
  have eq : (fun a => energy (primitive α cap) w (Function.update v i a)) =
      fun a => primitive α cap a + (a-v i) * (∑ j, w i j * v j) +
        (energy (primitive α cap) w v - primitive α cap (v i)) := by
    funext a
    rw [hform]
    have inc := energy_increment (primitive α cap) w hsym hdiag v i (a-v i)
    rw [show v i + (a-v i) = a by ring] at inc
    linarith
  rw [eq]
  unfold gradientEntry
  simpa using (((primitive_deriv hcap (v i)).add
    (((hasDerivAt_id (v i)).sub_const (v i)).mul_const (∑ j, w i j * v j))).add_const
      (energy (primitive α cap) w v - primitive α cap (v i)))

end
end SymmetricDelay

namespace SymmetricDelay
open Set Filter Topology
open scoped BigOperators

def mix {n : ℕ} (old new : Fin n → ℝ) (j : ℕ) (i : Fin n) : ℝ :=
  if i.val < j then new i else old i

lemma mix_zero {n : ℕ} (old new : Fin n → ℝ) : mix old new 0 = old := by
  funext i
  simp [mix]

lemma mix_full {n : ℕ} (old new : Fin n → ℝ) : mix old new n = new := by
  funext i
  simp [mix,i.isLt]

lemma mix_succ {n : ℕ} (old new : Fin n → ℝ) (i : Fin n) :
    mix old new (i.val+1) = Function.update (mix old new i.val) i (new i) := by
  funext j
  by_cases hji : j=i
  · subst j
    simp [mix]
  · have hne : j.val ≠ i.val := fun e => hji (Fin.ext e)
    have hlt : j.val < i.val + 1 ↔ j.val < i.val := by omega
    simp [mix,hji,hlt]

theorem sweep_decrease {n : ℕ} {α cap : ℝ} (hcap : Real.exp cap < α)
    {w : Fin n → Fin n → ℝ} (hsym : ∀ i j, w i j = w j i) (hdiag : ∀ i, w i i = 0)
    (old new : Fin n → ℝ)
    (hcrit : ∀ i : Fin n, gradientEntry α cap w (mix old new (i.val+1)) i = 0) :
    (∑ i : Fin n, (new i-old i)^2)/2 ≤ energy (primitive α cap) w old -
      energy (primitive α cap) w new := by
  let E := energy (primitive α cap) w
  have hstep (i : Fin n) : (new i-old i)^2/2 ≤
      E (mix old new i.val) - E (mix old new (i.val+1)) := by
    have hg := hcrit i
    unfold gradientEntry at hg
    rw [mix_succ] at hg
    have hup : (∑ j : Fin n, w i j * Function.update (mix old new i.val) i (new i) j) =
        ∑ j : Fin n, w i j * mix old new i.val j := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : j=i
      · subst j
        simp [hdiag]
      · simp [h]
    rw [Function.update_self, hup] at hg
    rw [mix_succ]
    simpa [E,mix] using coordinate_decrease hcap hsym hdiag (mix old new i.val) i (new i) hg
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ => hstep i
  rw [← Finset.sum_div] at hs
  have ht (m : ℕ) :
      (∑ k ∈ Finset.range m, (E (mix old new k) - E (mix old new (k+1)))) =
        E old - E (mix old new m) := by
    induction m with
    | zero => simp [mix_zero]
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  have hj := Fin.sum_univ_eq_sum_range (fun k : ℕ => E (mix old new k) - E (mix old new (k+1))) n
  rw [hj, ht, mix_full] at hs
  exact hs

theorem sweep_relative_component {n : ℕ} {α cap bound : ℝ}
    {w : Fin n → Fin n → ℝ} {old new : Fin n → ℝ}
    (hw : ∀ i j, 0 ≤ w i j) (hold : ∀ i : Fin n, |new i-old i| ≤ bound)
    (hbound : 0 ≤ bound)
    (hcrit : ∀ i : Fin n, gradientEntry α cap w (mix old new (i.val+1)) i = 0)
    (i : Fin n) :
    |gradientEntry α cap w new i| ≤ (∑ j, w i j) * bound := by
  let v := mix old new (i.val+1)
  have hvi : v i = new i := by simp [v,mix]
  have he : gradientEntry α cap w new i = ∑ j, w i j * (new j-v j) := by
    have hi := hcrit i
    change gradientEntry α cap w v i = 0 at hi
    unfold gradientEntry at *
    simp_rw [mul_sub]
    rw [hvi] at hi
    rw [Finset.sum_sub_distrib]
    linarith
  rw [he]
  calc
    |∑ j, w i j * (new j-v j)| ≤ ∑ j, |w i j * (new j-v j)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, w i j * bound := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul, abs_of_nonneg (hw i j)]
      apply mul_le_mul_of_nonneg_left _ (hw i j)
      by_cases hj : j.val < i.val+1
      · simpa [v,mix,hj] using hbound
      · simpa [v,mix,hj] using hold j
    _ = (∑ j, w i j) * bound := (Finset.sum_mul _ _ _).symm

end SymmetricDelay

namespace SymmetricDelay

/-- Chronological distance from phase j to the next occurrence of phase i.
    The diagonal is assigned a full sweep, which the recurrence excludes. -/
def lag {n : ℕ} (i j : Fin n) : ℕ :=
  if j.val < i.val then i.val-j.val else n+i.val-j.val

lemma lag_range {n : ℕ} (i j : Fin n) : 1 ≤ lag i j ∧ lag i j ≤ n := by
  unfold lag
  split <;> omega

lemma lag_diag {n : ℕ} (i : Fin n) : lag i i = n := by simp [lag]

lemma lag_reverse {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    lag i j + lag j i = n := by
  have hv : i.val ≠ j.val := fun e => hij (Fin.ext e)
  unfold lag
  split <;> split <;> omega

lemma lag_inj {n : ℕ} (i : Fin n) : Function.Injective (lag i) := by
  intro j z hz
  apply Fin.ext
  unfold lag at hz
  split at hz <;> split at hz <;> omega

lemma lag_surj {n : ℕ} (i : Fin n) {d : ℕ} (hd : 1 ≤ d ∧ d ≤ n) :
    ∃ j : Fin n, lag i j = d := by
  by_cases hh : d ≤ i.val
  · refine ⟨⟨i.val-d, by omega⟩, ?_⟩
    have hlt : i.val-d < i.val := by omega
    simp only [lag, hlt, ite_eq_left]
    omega
  · refine ⟨⟨n+i.val-d, by omega⟩, ?_⟩
    have hnot : ¬ n+i.val-d < i.val := by omega
    simp only [lag,hnot,ite_false]
    omega

noncomputable def consecutiveWeights {n : ℕ} (i j : Fin n) : ℝ :=
  if 2 ≤ lag i j ∧ lag i j ≤ n-2 then 1 else 0

lemma consecutiveWeights_symmetric {n : ℕ} (i j : Fin n) :
    consecutiveWeights i j = consecutiveWeights j i := by
  by_cases hij : i=j
  · subst j
    rfl
  have hrev := lag_reverse hij
  unfold consecutiveWeights
  split <;> split <;> first | rfl | omega

lemma consecutiveWeights_diag {n : ℕ} (i : Fin n) : consecutiveWeights i i = 0 := by
  have hn := i.isLt
  have hh : ¬ (2 ≤ n ∧ n ≤ n-2) := by omega
  simp [consecutiveWeights,lag_diag,hh]

lemma consecutiveWeights_nonneg {n : ℕ} (i j : Fin n) : 0 ≤ consecutiveWeights i j := by
  unfold consecutiveWeights
  split <;> norm_num

def block {n : ℕ} (u : ℕ → ℝ) (j : ℕ) (i : Fin n) : ℝ := u (j*n+i.val)

lemma read_lag {n : ℕ} (u : ℕ → ℝ) (k : ℕ) (i j : Fin n) :
    mix (block u k) (block u (k+1)) i.val j =
      u ((k+1)*n+i.val-lag i j) := by
  unfold mix block lag
  rw [Nat.add_mul,one_mul]
  split <;> simp_all <;> congr 1 <;> omega

end SymmetricDelay

namespace SymmetricDelay
open scoped BigOperators

lemma lag_window_sum {n : ℕ} (i : Fin n) (f : ℕ → ℝ) :
    (∑ j : Fin n, consecutiveWeights i j * f (lag i j)) = ∑ d ∈ Finset.Icc 2 (n-2), f d := by
  let s := (Finset.univ : Finset (Fin n)).filter (fun j => 2 ≤ lag i j ∧ lag i j ≤ n-2)
  calc
    _ = ∑ j ∈ s, f (lag i j) := by
      simp only [s, Finset.sum_filter, consecutiveWeights]
      apply Finset.sum_congr rfl
      intro j _
      split <;> simp
    _ = _ := by
      apply Finset.sum_bij (fun j _ => lag i j)
      · intro j hj
        exact Finset.mem_Icc.mpr (Finset.mem_filter.mp hj).2
      · intro j _ z _ h
        exact lag_inj i h
      · intro d hd
        have hb := Finset.mem_Icc.mp hd
        obtain ⟨j,hj⟩ := lag_surj i (show 1 ≤ d ∧ d ≤ n by omega)
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [hj] using hb⟩, hj⟩
      · intros
        rfl

def ConsecutiveTrajectory (n : ℕ) (α : ℝ) (x : ℕ → ℝ) : Prop :=
  (∀ t, 0 < x t) ∧ ∀ t ≥ n, x t = α /
     (1 + ∏ d ∈ Finset.Icc 2 (n-2), x (t-d))

theorem trajectory_update {n : ℕ} {α cap : ℝ} {x : ℕ → ℝ}
    (hx : ConsecutiveTrajectory n α x) (k : ℕ) (i : Fin n)
    (hcap : Real.log (x ((k+1)*n+i.val)) ≤ cap) :
    gradientEntry α cap consecutiveWeights
      (mix (block (Real.log ∘ x) k) (block (Real.log ∘ x) (k+1)) (i.val+1)) i = 0 := by
  let t := (k+1)*n+i.val
  let u := Real.log ∘ x
  let old : Fin n → ℝ := block u k
  let new : Fin n → ℝ := block u (k+1)
  have ht : n ≤ t := by
    dsimp [t]
    rw [Nat.add_mul, one_mul]
    omega
  have hprod : 0 < ∏ d ∈ Finset.Icc 2 (n-2), x (t-d) :=
    Finset.prod_pos fun d _ => hx.1 _
  have hlog := hx.2 t ht
  have halg : α-x t = x t * ∏ d ∈ Finset.Icc 2 (n-2), x (t-d) := by
    have hmul := (eq_div_iff (by positivity : 1 + (∏ d ∈ Finset.Icc 2 (n-2), x (t-d)) ≠ 0)).mp hlog
    linarith [hmul]
  have hs : logarithmicSlope α cap (u t) = -(∑ d ∈ Finset.Icc 2 (n-2), u (t-d)) := by
    unfold logarithmicSlope
    dsimp [u]
    rw [min_eq_left hcap, Real.exp_log (hx.1 t), halg, Real.log_mul (hx.1 t).ne' hprod.ne',
      Real.log_prod (fun d _ => (hx.1 (t-d)).ne')]
    ring
  change gradientEntry α cap consecutiveWeights (mix old new (i.val+1)) i = 0
  rw [mix_succ, gradientEntry, Function.update_self]
  have hp (j : Fin n) :
      consecutiveWeights i j * Function.update (mix old new i.val) i (new i) j =
      consecutiveWeights i j * u (t-lag i j) := by
    by_cases h : j=i
    · subst j
      simp [consecutiveWeights_diag]
    · rw [Function.update_of_ne h]
      exact congrArg (fun z => consecutiveWeights i j * z) (read_lag u k i j)
  simp_rw [hp]
  rw [lag_window_sum i (fun d => u (t-d))]
  change logarithmicSlope α cap (u t) + _ = 0
  linarith [hs]

end SymmetricDelay

namespace SymmetricDelay
open scoped BigOperators

theorem trajectory_box {n : ℕ} {α : ℝ} (ha : 0 < α) {x : ℕ → ℝ}
    (hx : ConsecutiveTrajectory n α x) :
    ∃ lo hi : ℝ, 0 < lo ∧ hi < α ∧ ∀ t ≥ 3*n, lo ≤ x t ∧ x t ≤ hi := by
  let s := Finset.Icc 2 (n-2)
  let m := α / (1 + α ^ s.card)
  let M := α / (1 + m ^ s.card)
  have hm : 0 < m := by dsimp [m]; positivity
  have hM : M < α := by
    dsimp [M]
    apply (div_lt_iff₀ (by positivity)).mpr
    have hz : 0 < α * (m ^ s.card) := by positivity
    nlinarith only [hz]
  have hrec (t : ℕ) (ht : n ≤ t) : x t = α / (1 + ∏ d ∈ s, x (t-d)) := hx.2 t ht
  have hpos (t : ℕ) : 0 < ∏ d ∈ s, x (t-d) := Finset.prod_pos fun d _ => hx.1 (t-d)
  have htop (t : ℕ) (ht : n ≤ t) : x t ≤ α := by
    rw [hrec t ht]
    apply (div_le_iff₀ (add_pos_of_pos_of_nonneg zero_lt_one (hpos t).le)).mpr
    have hz : 0 < α * (∏ d ∈ s, x (t-d)) := mul_pos ha (hpos t)
    nlinarith only [hz]
  have hlower (t : ℕ) (ht : 2*n ≤ t) : m ≤ x t := by
    have hp : (∏ d ∈ s, x (t-d)) ≤ ∏ _ ∈ s, α := by
      apply Finset.prod_le_prod₀ (fun d _ => (hx.1 (t-d)).le)
      intro d hd
      have hdu := (Finset.mem_Icc.mp hd).2
      exact htop (t-d) (by omega)
    rw [Finset.prod_const] at hp
    rw [hrec t (by omega)]
    apply div_le_div_of_nonneg_left ha.le (add_pos_of_pos_of_nonneg zero_lt_one (hpos t).le)
    exact add_le_add_right hp 1
  refine ⟨m,M,hm,hM,?_⟩
  intro t ht
  refine ⟨hlower t (by omega),?_⟩
  have hp : (∏ _ ∈ s, m) ≤ ∏ d ∈ s, x (t-d) := by
    apply Finset.prod_le_prod₀ (fun _ _ => hm.le)
    intro d hd
    have hdu := (Finset.mem_Icc.mp hd).2
    exact hlower (t-d) (by omega)
  rw [Finset.prod_const] at hp
  rw [hrec t (by omega)]
  apply div_le_div_of_nonneg_left ha.le (by positivity)
  exact add_le_add_right hp 1

end SymmetricDelay

namespace SymmetricDelay
open Set Filter Topology
open scoped BigOperators

noncomputable def stepSq {n : ℕ} (v w : Fin n → ℝ) : ℝ :=
  ∑ i, (w i-v i)^2

theorem abs_coordinate_le_step {n : ℕ} (v w : Fin n → ℝ) (i : Fin n) :
    |w i-v i| ≤ Real.sqrt (stepSq v w) := by
  have hh : (w i-v i)^2 ≤ stepSq v w := by
    exact Finset.single_le_sum (f := fun j : Fin n => (w j-v j)^2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  have hm : 0 ≤ stepSq v w := (sq_nonneg _).trans hh
  have hs := Real.sq_sqrt hm
  have ht : |w i-v i|^2 = (w i-v i)^2 := sq_abs _
  have hn := abs_nonneg (w i-v i)
  have hsq := Real.sqrt_nonneg (stepSq v w)
  nlinarith only [hh, hs, ht, hn, hsq]

/-- The precise consequence of Attouch–Bolte–Svaiter used here, stated for the
    chosen energy on a compact box inside the open analytic region. The last
    inequality is the componentwise form of relative error. -/
def DescentInput (n : ℕ) (α cap : ℝ) : Prop :=
  ∀ (v : ℕ → Fin n → ℝ) (lo hi B : ℝ), hi < cap →
    (∀ k i, v k i ∈ Icc lo hi) →
    (∀ k, stepSq (v k) (v (k+1)) / 2 ≤
      energy (primitive α cap) consecutiveWeights (v k) -
      energy (primitive α cap) consecutiveWeights (v (k+1))) →
    (∀ k i, |gradientEntry α cap consecutiveWeights (v (k+1)) i| ≤
      B * Real.sqrt (stepSq (v k) (v (k+1)))) →
    ∃ l : Fin n → ℝ, Tendsto v atTop (𝓝 l)

theorem trajectory_sweeps_converge {n : ℕ} {α : ℝ} (ha : 0 < α)
    {x : ℕ → ℝ} (hx : ConsecutiveTrajectory n α x)
    (hABS : ∀ cap, Real.exp cap < α → DescentInput n α cap) :
    ∃ cap lo hi : ℝ, Real.exp cap < α ∧ hi < cap ∧
      ∃ l : Fin n → ℝ,
        (∀ i, lo ≤ l i ∧ l i ≤ hi) ∧
        (∀ i, gradientEntry α cap consecutiveWeights l i = 0) ∧
        Tendsto (fun k => block (Real.log ∘ x) k) atTop (𝓝 l) := by
  obtain ⟨m, M, hm, hM, hbox⟩ := trajectory_box ha hx
  have hMp : 0 < M := (hx.1 (3*n)).trans_le (hbox (3*n) le_rfl).2
  let cap := Real.log ((M+α)/2)
  have hcap : Real.exp cap < α := by
    dsimp [cap]
    rw [Real.exp_log (by positivity)]
    linarith
  have hinside : Real.log M < cap :=
    Real.log_lt_log hMp (by linarith)
  let v : ℕ → Fin n → ℝ := fun k => block (Real.log ∘ x) (k+3)
  have hv (k : ℕ) (i : Fin n) : v k i ∈ Icc (Real.log m) (Real.log M) := by
    have ht : 3*n ≤ (k+3)*n+i.val := by
      rw [Nat.add_mul]
      omega
    have hb := hbox _ ht
    exact ⟨Real.log_le_log hm hb.1, Real.log_le_log (hx.1 _) hb.2⟩
  have hcrit (k : ℕ) (i : Fin n) :
      gradientEntry α cap consecutiveWeights (mix (v k) (v (k+1)) (i.val+1)) i = 0 := by
    have ht : (k+1+3)*n+i.val = (k+3+1)*n+i.val := by rw [show k+1+3=k+3+1 by omega]
    have hnew : Real.log (x ((k+3+1)*n+i.val)) ≤ cap := by
      rw [← ht]
      exact ((hv (k+1) i).2).trans hinside.le
    have h := trajectory_update hx (k+3) i hnew
    simpa only [v,show k+1+3=k+3+1 by omega] using h
  let B : ℝ := ∑ i : Fin n, ∑ j : Fin n, consecutiveWeights i j
  have hB (i : Fin n) : (∑ j : Fin n, consecutiveWeights i j) ≤ B := by
    exact Finset.single_le_sum (f := fun i : Fin n => ∑ j : Fin n, consecutiveWeights i j)
      (fun a _ => Finset.sum_nonneg fun b _ => consecutiveWeights_nonneg a b) (Finset.mem_univ i)
  obtain ⟨l, hl⟩ := hABS cap hcap v (Real.log m) (Real.log M) B hinside hv
    (fun k => sweep_decrease hcap consecutiveWeights_symmetric consecutiveWeights_diag
      (v k) (v (k+1)) (hcrit k))
    (fun k i =>
      (sweep_relative_component consecutiveWeights_nonneg
        (abs_coordinate_le_step (v k) (v (k+1))) (Real.sqrt_nonneg _) (hcrit k) i).trans
          (mul_le_mul_of_nonneg_right (hB i) (Real.sqrt_nonneg _)))
  have hlim (i : Fin n) : Tendsto (fun k => v k i) atTop (𝓝 (l i)) := tendsto_pi_nhds.mp hl i
  have htail (i : Fin n) : Tendsto (fun k => v (k+1) i) atTop (𝓝 (l i)) :=
    (hlim i).comp (tendsto_add_atTop_nat 1)
  refine ⟨cap,Real.log m,Real.log M,hcap,hinside,l,?_,?_,?_⟩
  · intro i
    exact isClosed_Icc.mem_of_tendsto (hlim i) (Eventually.of_forall (fun k => hv k i))
  · intro i
    let sequence := fun k : ℕ => mix (v k) (v (k+1)) (i.val+1)
    have hmixed (j : Fin n) : Tendsto (fun k => sequence k j) atTop (𝓝 (l j)) := by
      by_cases hj : j.val < i.val+1
      · simpa [sequence,mix,hj] using htail j
      · simpa [sequence,mix,hj] using hlim j
    have hg : Continuous (fun p : Fin n → ℝ => gradientEntry α cap consecutiveWeights p i) := by
      unfold gradientEntry
      apply ((slope_continuous hcap).comp (continuous_apply i)).add
      exact continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)
    have htg := hg.continuousAt.tendsto.comp (tendsto_pi_nhds.mpr hmixed)
    have heq : (fun k => gradientEntry α cap consecutiveWeights (sequence k) i) = fun _ => (0:ℝ) := by
      funext k
      exact hcrit k i
    have hz : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 (gradientEntry α cap consecutiveWeights l i)) := by
      simpa only [Function.comp_def,heq] using htg
    exact tendsto_nhds_unique hz tendsto_const_nhds
  · exact (tendsto_add_atTop_iff_nat 3).mp hl

end SymmetricDelay

namespace SymmetricDelay
open Set Filter Topology
open scoped BigOperators

def PhaseCycle (n : ℕ) (α : ℝ) (p : Fin n → ℝ) : Prop :=
  (∀ i, 0 < p i) ∧ ∀ i, p i = α /
    (1 + ∏ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j => 2 ≤ lag i j ∧ lag i j ≤ n-2), p j)

theorem positive_periodic_phase_limit {n : ℕ} {α : ℝ} (ha : 0 < α)
    {x : ℕ → ℝ} (hx : ConsecutiveTrajectory n α x)
    (hABS : ∀ cap, Real.exp cap < α → DescentInput n α cap) :
    ∃ p : Fin n → ℝ, PhaseCycle n α p ∧
      ∀ i, Tendsto (fun k => x (k*n+i.val)) atTop (𝓝 (p i)) := by
  obtain ⟨cap, lo, hi, hcap, hhi, l, hlbox, hgrad, hlim⟩ :=
    trajectory_sweeps_converge ha hx hABS
  let p : Fin n → ℝ := fun j => Real.exp (l j)
  refine ⟨p,⟨fun i => Real.exp_pos _,?_⟩,?_⟩
  · intro i
    let s := (Finset.univ : Finset (Fin n)).filter (fun j => 2 ≤ lag i j ∧ lag i j ≤ n-2)
    have hsum : (∑ j : Fin n, consecutiveWeights i j * l j) = ∑ j ∈ s, l j := by
      simp only [s, Finset.sum_filter,consecutiveWeights]
      apply Finset.sum_congr rfl
      intro j _
      split <;> simp
    have hli : l i ≤ cap := (hlbox i).2.trans hhi.le
    have hspace : 0 < α - p i := sub_pos.mpr ((Real.exp_le_exp.mpr hli).trans_lt hcap)
    have hg := hgrad i
    rw [gradientEntry, logarithmicSlope, min_eq_left hli, hsum] at hg
    change l i - Real.log (α - p i) + (∑ j ∈ s, l j) = 0 at hg
    have hlog : Real.log (α - p i) = l i + (∑ j ∈ s, l j) := by linarith
    have hh := congrArg Real.exp hlog
    rw [Real.exp_log hspace, Real.exp_add, Real.exp_sum] at hh
    change α - p i = p i * ∏ j ∈ s, p j at hh
    have hden : 0 < 1 + (∏ j ∈ s, p j) :=
      add_pos_of_pos_of_nonneg zero_lt_one (Finset.prod_pos fun j _ => Real.exp_pos (l j)).le
    change p i = α / (1 + ∏ j ∈ s, p j)
    apply (eq_div_iff hden.ne').mpr
    linarith [hh]
  · intro i
    have h := Real.continuous_exp.continuousAt.tendsto.comp (tendsto_pi_nhds.mp hlim i)
    simpa [Function.comp_def,block,p,Real.exp_log (hx.1 _)] using h

/-- A version of the published recurrence on natural indices: x 0
    denotes the earliest initial datum, called z_{-k} in the source. -/
def PublishedTrajectory (k : ℕ) (α : ℝ) (x : ℕ → ℝ) : Prop :=
  (∀ t, 0 < x t) ∧ ∀ j,
    x (j+k+1) = α / (1 + ∏ i ∈ Finset.Icc 1 k, x (j+k-i))

theorem published_is_consecutive {k : ℕ} {α : ℝ} {x : ℕ → ℝ}
    (hx : PublishedTrajectory k α x) :
    ConsecutiveTrajectory (k+3) α x := by
  refine ⟨hx.1,?_⟩
  intro t ht
  let j := t-(k+1)
  have he : j+k+1=t := by dsimp [j]; omega
  have hf : (∏ i ∈ Finset.Icc 1 k, x (j+k-i)) =
      ∏ d ∈ Finset.Icc 2 (k+3-2), x (t-d) := by
    apply Finset.prod_bij (fun i _ => i+1)
    · intro i hi
      have h := Finset.mem_Icc.mp hi
      exact Finset.mem_Icc.mpr (by omega)
    · intro i _ z _ h
      omega
    · intro d hd
      have h := Finset.mem_Icc.mp hd
      refine ⟨d-1,Finset.mem_Icc.mpr ?_,?_⟩ <;> omega
    · intro i _
      congr 1
      omega
  rw [← hf, ← he]
  exact hx.2 j

theorem published_conjecture_two {k : ℕ} {α : ℝ} (ha : 0 < α)
    {x : ℕ → ℝ} (hx : PublishedTrajectory k α x)
    (ABS : ∀ cap, Real.exp cap < α → DescentInput (k+3) α cap) :
    ∃ p : Fin (k+3) → ℝ, PhaseCycle (k+3) α p ∧
      ∀ i, Tendsto (fun j => x (j*(k+3)+i.val)) atTop (𝓝 (p i)) :=
  positive_periodic_phase_limit ha (published_is_consecutive hx) ABS

#print axioms published_conjecture_two

end SymmetricDelay

namespace SymmetricDelay
open Set Filter Topology
open scoped BigOperators

def phase {n : ℕ} (hn : 0 < n) (t : ℕ) : Fin n :=
  ⟨t%n, Nat.mod_lt t hn⟩

lemma phase_lag {n : ℕ} (hn : 0 < n) (t : ℕ) (j : Fin n)
    (h : lag (phase hn t) j ≤ t) : phase hn (t-lag (phase hn t) j) = j := by
  let i := phase hn t
  let d := lag i j
  have hd : d ≤ n+i.val := (lag_range i j).2.trans (Nat.le_add_right n _)
  have hmod : Nat.ModEq n t (n+i.val) := by
    unfold Nat.ModEq
    simp [i,phase]
  have hsub := Nat.ModEq.sub (show d ≤ t from h) hd hmod (Nat.ModEq.refl d)
  have hnext : Nat.ModEq n (n+i.val-d) j.val := by
    unfold d lag
    split
    · have hz : n+i.val-(i.val-j.val) = n+j.val := by omega
      rw [hz]
      unfold Nat.ModEq
      simp
    · have hz : n+i.val-(n+i.val-j.val) = j.val := by omega
      rw [hz]
  have htarget := hsub.trans hnext
  apply Fin.ext
  simpa [phase,Nat.ModEq,Nat.mod_eq_of_lt j.isLt,i,d] using htarget

theorem phaseCycle_periodic {n : ℕ} (hn : 0 < n) {α : ℝ} {p : Fin n → ℝ}
    (hp : PhaseCycle n α p) :
    (∀ t, 0 < p (phase hn t)) ∧
    (∀ t, p (phase hn (t+n)) = p (phase hn t)) ∧
    ∀ t ≥ n-2, p (phase hn t) = α /
      (1 + ∏ d ∈ Finset.Icc 2 (n-2), p (phase hn (t-d))) := by
  refine ⟨fun t => hp.1 _,?_,?_⟩
  · intro t
    congr 1
    apply Fin.ext
    simp [phase]
  · intro t ht
    let i := phase hn t
    let S := (Finset.univ : Finset (Fin n)).filter (fun j => 2 ≤ lag i j ∧ lag i j ≤ n-2)
    have he : (∏ j ∈ S, p j) = ∏ d ∈ Finset.Icc 2 (n-2), p (phase hn (t-d)) := by
      apply Finset.prod_bij (fun j _ => lag i j)
      · intro j hj
        exact Finset.mem_Icc.mpr (Finset.mem_filter.mp hj).2
      · intro j _ z _ hh
        exact lag_inj i hh
      · intro d hd
        have hb := Finset.mem_Icc.mp hd
        obtain ⟨j,hj⟩ := lag_surj i (show 1 ≤ d ∧ d ≤ n by omega)
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [hj] using hb⟩, hj⟩
      · intro j hj
        have hb := (Finset.mem_filter.mp hj).2.2
        rw [phase_lag hn t j (hb.trans ht)]
    have h := hp.2 i
    change p i = α / (1 + ∏ j ∈ S, p j) at h
    rwa [he] at h

theorem phase_convergence_all_times {n : ℕ} (hn : 0 < n) {x : ℕ → ℝ} {p : Fin n → ℝ}
    (h : ∀ i, Tendsto (fun j => x (j*n+i.val)) atTop (𝓝 (p i))) :
    Tendsto (fun t => x t - p (phase hn t)) atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  have H (i : Fin n) : ∀ᶠ j in atTop, dist (x (j*n+i.val)) (p i) < ε := by
    obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp (h i) ε hε
    exact (eventually_ge_atTop N).mono hN
  have H' := eventually_all.mpr H
  obtain ⟨N,hN⟩ := eventually_atTop.mp H'
  refine ⟨N*n,?_⟩
  intro t ht
  have hdiv : N ≤ t/n := (Nat.le_div_iff_mul_le hn).mpr ht
  have hdist := hN (t/n) hdiv (phase hn t)
  have he : t/n*n+(phase hn t).val = t := by
    simp [phase,Nat.mul_comm, Nat.div_add_mod]
  rw [he] at hdist
  simpa [Real.dist_eq] using hdist

/-- Conjecture 2 with its original equations and time indexing. ABS is
    the published convergence step isolated as the sole external input. -/
theorem published_conjecture_two_full {k : ℕ} {α : ℝ} (ha : 0 < α)
    {x : ℕ → ℝ} (hx : PublishedTrajectory k α x)
    (ABS : ∀ cap, Real.exp cap < α → DescentInput (k+3) α cap) :
    ∃ y : ℕ → ℝ, PublishedTrajectory k α y ∧ (∀ t, y (t+(k+3)) = y t) ∧
      Tendsto (fun t => x t-y t) atTop (𝓝 0) := by
  obtain ⟨p, hp, hlim⟩ := published_conjecture_two ha hx ABS
  have hn : 0 < k+3 := by omega
  let y := fun t : ℕ => p (phase hn t)
  obtain ⟨hpos,hper,hrec⟩ := phaseCycle_periodic hn hp
  refine ⟨y, ⟨hpos,?_⟩,hper,phase_convergence_all_times hn hlim⟩
  intro j
  have he : (∏ i ∈ Finset.Icc 1 k, y (j+k-i)) =
      ∏ d ∈ Finset.Icc 2 (k+3-2), y (j+k+1-d) := by
    apply Finset.prod_bij (fun i _ => i+1)
    · intro i hi
      have h := Finset.mem_Icc.mp hi
      exact Finset.mem_Icc.mpr (by omega)
    · intro i _ z _ h
      omega
    · intro d hd
      have h := Finset.mem_Icc.mp hd
      refine ⟨d-1,Finset.mem_Icc.mpr ?_,?_⟩ <;> omega
    · intro i _
      congr 1
      omega
  rw [he]
  exact hrec (j+k+1) (by omega)

#print axioms published_conjecture_two_full

end SymmetricDelay
