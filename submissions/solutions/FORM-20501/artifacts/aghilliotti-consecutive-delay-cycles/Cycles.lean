import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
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


/-- The original recurrence on the six residues. The phases 0,2,4 are a,b,c
and their opposite phases are x,y,z respectively. -/
def Phase (a b c x y z : ℝ) : Fin 6 → ℝ := ![a, z, b, x, c, y]

theorem paired_iff_positive_phase {α a b c x y z : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    Equations α a b c x y z ↔
      ∀ i : Fin 6, Phase a b c x y z i =
        α / (1 + Phase a b c x y z (i + 4) * Phase a b c x y z (i + 3) *
          Phase a b c x y z (i + 2)) := by
  have hd (i : Fin 6) :
      1 + Phase a b c x y z (i + 4) * Phase a b c x y z (i + 3) *
        Phase a b c x y z (i + 2) ≠ 0 := by
    fin_cases i <;> norm_num [Phase, Fin.add_def] <;> positivity
  constructor
  · rintro ⟨h0,h2,h4,h3,h5,h1⟩ i
    apply (eq_div_iff (hd i)).2
    fin_cases i <;> norm_num [Phase, Fin.add_def] <;>
      first | linear_combination h0 | linear_combination h1 | linear_combination h2 |
              linear_combination h3 | linear_combination h4 | linear_combination h5
  · intro h
    have h' (i : Fin 6) := (eq_div_iff (hd i)).1 (h i)
    have h0 := h' 0
    have h1 := h' 1
    have h2 := h' 2
    have h3 := h' 3
    have h4 := h' 4
    have h5 := h' 5
    norm_num [Phase, Fin.add_def] at h0 h1 h2 h3 h4 h5
    exact ⟨by linear_combination h0, by linear_combination h2, by linear_combination h4,
      by linear_combination h3, by linear_combination h5, by linear_combination h1⟩


/-- Exact threshold for a nonconstant positive solution of the six-residue recurrence. -/
theorem positive_six_phase_threshold {α : ℝ} (hα : 0 < α) :
    2 < α ↔
      ∃ a b c x y z : ℝ,
        0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧
        (¬ ∀ i : Fin 6, Phase a b c x y z i = a) ∧
        (∀ i : Fin 6, Phase a b c x y z i =
          α / (1 + Phase a b c x y z (i + 4) * Phase a b c x y z (i + 3) *
            Phase a b c x y z (i + 2))) := by
  constructor
  · intro h
    obtain ⟨t, ht, _, hi, hx, hy, hz, he⟩ := cycle_exists h
    refine ⟨t, t⁻¹, 1, α - t, α - t⁻¹, α - 1, by linarith, hi, one_pos, hx, hy, hz, ?_,
      (paired_iff_positive_phase (by linarith) hi one_pos hx hy hz).1 he⟩
    intro hall
    have h2 := hall 4
    norm_num [Phase] at h2
    linarith
  · rintro ⟨a,b,c,x,y,z,ha,hb,hc,hx,hy,hz,hn,hr⟩
    by_contra! h
    have he := (paired_iff_positive_phase ha hb hc hx hy hz).2 hr
    apply hn
    rcases paired_classification hα ha hx he with ⟨hab,hac,hax,hxy,hxz⟩ | ⟨hU,hV,hax,hby,hcz⟩
    · intro i
      fin_cases i <;> simp [Phase, ← hab, ← hac, ← hxy, ← hxz, ← hax]
    · obtain ⟨_, ha1, hb1, hc1, hx1, hy1, hz1⟩ :=
        sharp_exclusion hα h ha hb hc hx hy hz hU hV hax hby hcz
      intro i
      fin_cases i <;> simp [Phase, ha1, hb1, hc1, hx1, hy1, hz1]

end SixCycle
