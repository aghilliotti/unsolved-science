import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FunProp
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Connected.Clopen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Filter Set Topology
namespace ThickBasin
noncomputable section

abbrev Plane := ℂ × ℂ
abbrev Ambient := ℂ × ℂ × ℂ

def H (u : Plane) : Plane := (u.1^2 + u.2/8, u.1)

def F (z : Ambient) : Ambient := (z.1^2 + z.2.1/8, z.1, z.2.2/2)

def inverseF (z : Ambient) : Ambient := (z.2.1, 8*(z.1-z.2.1^2), 2*z.2.2)

theorem left_inverse : Function.LeftInverse inverseF F := by
  intro z
  apply Prod.ext
  · rfl
  · apply Prod.ext <;> simp [F, inverseF] <;> ring

theorem right_inverse : Function.RightInverse inverseF F := by
  intro z
  apply Prod.ext
  · simp [F, inverseF]
  · apply Prod.ext <;> simp [F, inverseF]

theorem holomorphic_F : Differentiable ℂ F := by
  unfold F
  fun_prop

theorem holomorphic_inverse : Differentiable ℂ inverseF := by
  unfold inverseF
  fun_prop

def radius (u : Plane) : ℝ := max ‖u.1‖ (‖u.2‖/2)

theorem radius_nonnegative (u : Plane) : 0 ≤ radius u :=
  le_trans (norm_nonneg _) (le_max_left _ _)

theorem radius_continuous : Continuous radius :=
  continuous_fst.norm.max (continuous_snd.norm.div_const _)

theorem contraction (u : Plane) (h : radius u ≤ 1/4) :
    radius (H u) ≤ radius u / 2 := by
  have hx : ‖u.1‖ ≤ radius u := le_max_left _ _
  have hy : ‖u.2‖ / 2 ≤ radius u := le_max_right _ _
  have hsq := mul_le_mul hx hx (norm_nonneg u.1) (radius_nonnegative u)
  have hrad := mul_le_mul_of_nonneg_right h (radius_nonnegative u)
  apply max_le
  · change ‖u.1^2+u.2/8‖ ≤ _
    calc
      ‖u.1^2+u.2/8‖ ≤ ‖u.1^2‖+‖u.2/8‖ := norm_add_le _ _
      _ = ‖u.1‖*‖u.1‖ + ‖u.2‖/8 := by
        simp [pow_two]
      _ ≤ radius u / 2 := by linarith
  · exact div_le_div_of_nonneg_right hx (by norm_num)

theorem iterate_radius (u : Plane) (h : radius u ≤ 1/4) :
    ∀ n, radius ((H^[n]) u) ≤ (1/2:ℝ)^n * radius u ∧ radius ((H^[n]) u) ≤ 1/4 := by
  intro n
  induction n with
  | zero => simpa using h
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      have hstep := contraction _ ih.2
      constructor
      · rw [pow_succ]
        linarith [ih.1]
      · linarith [ih.2]

def plane (z : Ambient) : Plane := (z.1, z.2.1)

theorem plane_iterate (z : Ambient) (n : ℕ) : plane ((F^[n]) z) = (H^[n]) (plane z) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    rfl

theorem third_iterate (z : Ambient) (n : ℕ) :
    ((F^[n]) z).2.2 = (1/2:ℂ)^n * z.2.2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    change ((F^[n]) z).2.2 / 2 = _
    rw [ih, pow_succ]
    ring

def basin : Set Ambient := { z | Tendsto (fun n : ℕ => (F^[n]) z) atTop (𝓝 (0:Ambient)) }

def cylinder : Set Ambient := { z | radius (plane z) < 1/4 }

theorem cylinder_open : IsOpen cylinder :=
  isOpen_lt (radius_continuous.comp (continuous_fst.prodMk continuous_snd.fst)) continuous_const

theorem cylinder_subset : cylinder ⊆ basin := by
  intro z hz
  have hz' : radius (plane z) ≤ 1/4 := le_of_lt hz
  change Tendsto (fun n : ℕ => (F^[n]) z) atTop (𝓝 (0:Ambient))
  refine Metric.tendsto_atTop.2 (fun ε hε => ?_)
  have hh : Tendsto (fun n : ℕ => (1/2:ℝ)^n * (2*radius (plane z) + ‖z.2.2‖)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ (1/2:ℝ) by norm_num)
      (show (1/2:ℝ) < 1 by norm_num)).mul_const (2*radius (plane z) + ‖z.2.2‖)
  rcases Metric.tendsto_atTop.1 hh ε hε with ⟨n, hn⟩
  refine ⟨n, fun k hk => ?_⟩
  have hs := (iterate_radius (plane z) hz' k).1
  rw [← plane_iterate] at hs
  have hp : 0 ≤ (1/2:ℝ)^k := by positivity
  have hA : ‖((F^[k]) z).1‖ ≤ radius (plane ((F^[k]) z)) := le_max_left _ _
  have hB : ‖((F^[k]) z).2.1‖/2 ≤ radius (plane ((F^[k]) z)) := le_max_right _ _
  have ht : ‖((F^[k]) z).2.2‖ = (1/2:ℝ)^k * ‖z.2.2‖ := by
    rw [third_iterate, norm_mul, norm_pow]
    norm_num [norm_div]
  have hd := hn k hk
  have hcoef : 0 ≤ 2*radius (plane z) + ‖z.2.2‖ :=
    add_nonneg (mul_nonneg (by norm_num) (radius_nonnegative _)) (norm_nonneg _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hp hcoef)] at hd
  simp only [dist_zero_right, Prod.norm_def, max_lt_iff]
  rw [mul_add] at hd
  constructor
  · nlinarith [mul_nonneg hp (radius_nonnegative (plane z)), mul_nonneg hp (norm_nonneg z.2.2)]
  · constructor
    · nlinarith [mul_nonneg hp (norm_nonneg z.2.2)]
    · linarith [mul_nonneg hp (radius_nonnegative (plane z))]


theorem basin_isOpen : IsOpen basin := by
  have hzero : (0:Ambient) ∈ cylinder := by norm_num [cylinder, radius, plane]
  have heq : basin = ⋃ n : ℕ, (F^[n]) ⁻¹' cylinder := by
    ext z
    constructor
    · intro hz
      obtain ⟨n, hn⟩ := Filter.eventually_atTop.1 (hz.eventually (cylinder_open.mem_nhds hzero))
      exact mem_iUnion.mpr ⟨n, hn n le_rfl⟩
    · intro hz
      obtain ⟨n, hn⟩ := mem_iUnion.mp hz
      have h := cylinder_subset hn
      change Tendsto (fun m : ℕ => (F^[m]) ((F^[n]) z)) atTop (𝓝 (0:Ambient)) at h
      change Tendsto (fun m : ℕ => (F^[m]) z) atTop (𝓝 (0:Ambient))
      apply (tendsto_add_atTop_iff_nat n).mp
      simpa only [Function.iterate_add_apply] using h
  rw [heq]
  exact isOpen_iUnion fun n => cylinder_open.preimage (holomorphic_F.continuous.iterate n)

theorem fixed_zero : F 0 = 0 := by norm_num [F]

def other : Ambient := (7/8, 7/8, 0)

theorem fixed_other : F other = other := by
  apply Prod.ext
  · norm_num [F, other]
  · simp [F, other]

theorem zero_mem_basin : (0:Ambient) ∈ basin :=
  cylinder_subset (by norm_num [cylinder, radius, plane])

theorem other_not_mem_basin : other ∉ basin := by
  intro h
  have hfix : ∀ n : ℕ, (F^[n]) other = other := Function.iterate_fixed fixed_other
  have hl : Tendsto (fun _ : ℕ => other) atTop (𝓝 (0:Ambient)) := by
    change Tendsto (fun n : ℕ => (F^[n]) other) atTop (𝓝 (0:Ambient)) at h
    simpa only [hfix] using h
  have he := tendsto_nhds_unique hl tendsto_const_nhds
  have hq := congrArg Prod.fst he
  norm_num [other] at hq

theorem basin_boundary_nonempty : (frontier basin).Nonempty := by
  let : PathConnectedSpace Ambient := IsTopologicalAddGroup.pathConnectedSpace
  apply nonempty_frontier_iff.mpr
  exact ⟨⟨0, zero_mem_basin⟩, fun h => other_not_mem_basin (by rw [h]; exact mem_univ _)⟩

theorem no_frontier_in_core {z : Ambient} (h : z ∈ frontier basin) : 1/4 ≤ radius (plane z) := by
  by_contra! hr
  have hin := mem_interior_iff_mem_nhds.mpr (mem_of_superset (cylinder_open.mem_nhds hr)
    cylinder_subset)
  exact (mem_frontier_iff_notMem_interior (interior_subset hin)).mp h hin

/-- The square of the ordinary Euclidean distance in the three complex coordinates. -/
def euclideanDistSq (z w : Ambient) : ℝ :=
  ‖z.1-w.1‖^2 + ‖z.2.1-w.2.1‖^2 + ‖z.2.2-w.2.2‖^2

def axis (a : ℂ) : Ambient := (0, 0, a)

theorem axis_basin (a : ℂ) : axis a ∈ basin :=
  cylinder_subset (by norm_num [cylinder, radius, plane, axis])

theorem axis_iterate (a : ℂ) (k : ℕ) : (F^[k]) (axis a) = axis ((1/2:ℂ)^k*a) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      apply Prod.ext
      · norm_num [F, axis]
      · apply Prod.ext
        · simp [F, axis]
        · simp [F, axis, pow_succ]
          ring

theorem axis_clear_of_frontier (a : ℂ) {z : Ambient} (hz : z ∈ frontier basin) :
    (1/4:ℝ)^2 ≤ euclideanDistSq (axis a) z := by
  have hr := no_frontier_in_core hz
  change 1/4 ≤ max ‖z.1‖ (‖z.2.1‖/2) at hr
  simp only [euclideanDistSq, axis, zero_sub, norm_neg]
  rcases le_max_iff.mp hr with h1 | h2
  · nlinarith [sq_nonneg ‖z.2.1‖, sq_nonneg ‖a-z.2.2‖,
      mul_nonneg (sub_nonneg.mpr h1) (by positivity : 0 ≤ ‖z.1‖+1/4)]
  · have h2' : (1/4:ℝ) ≤ ‖z.2.1‖ := by linarith
    nlinarith [sq_nonneg ‖z.1‖, sq_nonneg ‖a-z.2.2‖,
      mul_nonneg (sub_nonneg.mpr h2') (by positivity : 0 ≤ ‖z.2.1‖+1/4)]

theorem axis_far_origin (N k : ℕ) (hk : k ≤ N) :
    (1:ℝ) ≤ euclideanDistSq (axis ((1/2:ℂ)^k * (2:ℂ)^N)) 0 := by
  have hnorm : ‖(1/2:ℂ)^k * (2:ℂ)^N‖ = (1/2:ℝ)^k*(2:ℝ)^N := by
    rw [norm_mul, norm_pow, norm_pow]
    norm_num [norm_div]
  have hpow : (1:ℝ) ≤ (1/2:ℝ)^k*(2:ℝ)^N := by
    rw [← Nat.add_sub_of_le hk, pow_add, ← mul_assoc, ← mul_pow]
    norm_num
    exact one_le_pow₀ (by norm_num)
  simp only [euclideanDistSq, axis, Prod.fst_zero, Prod.snd_zero, sub_zero, norm_zero,
    zero_pow (by decide : 2 ≠ 0), zero_add, hnorm]
  nlinarith [mul_nonneg (sub_nonneg.mpr hpow) (by positivity :
    0 ≤ (1/2:ℝ)^k*(2:ℝ)^N+1)]

/-- The fixed Euclidean clearance is at least 1/4 from the true basin
boundary and at least 1 from the attracting point for all N+1 iterates. -/
theorem no_uniform_exit :
    (frontier basin).Nonempty ∧
    ∀ N : ℕ, ∃ q ∈ basin, ∀ k ≤ N,
      (F^[k]) q ∈ basin ∧
      ((1:ℝ) ≤ euclideanDistSq ((F^[k]) q) 0) ∧
      ∀ z ∈ frontier basin, (1/4:ℝ)^2 ≤ euclideanDistSq ((F^[k]) q) z := by
  refine ⟨basin_boundary_nonempty, fun N => ⟨axis ((2:ℂ)^N), axis_basin _, ?_⟩⟩
  intro k hk
  rw [axis_iterate]
  exact ⟨axis_basin _, axis_far_origin N k hk, fun z hz => axis_clear_of_frontier _ hz⟩


/-- Ordinary Euclidean distance and point-to-basin-boundary distance. -/
def euclideanDist (z w : Ambient) : ℝ := Real.sqrt (euclideanDistSq z w)
def boundaryDist (z : Ambient) : ℝ := sInf (euclideanDist z '' frontier basin)

theorem question_2_14 :
    Differentiable ℂ F ∧ Differentiable ℂ inverseF ∧
    Function.LeftInverse inverseF F ∧ Function.RightInverse inverseF F ∧
    F 0 = 0 ∧ IsOpen basin ∧ (frontier basin).Nonempty ∧
    (∃ U : Set Ambient, IsOpen U ∧ 0 ∈ U ∧ U ⊆ basin) ∧
    ∀ N : ℕ, ∃ q ∈ basin, ∀ k ≤ N,
      let z := (F^[k]) q
      z ∈ basin ∧ (1/8:ℝ) < euclideanDist z 0 ∧ (1/8:ℝ) < boundaryDist z := by
  refine ⟨holomorphic_F, holomorphic_inverse, left_inverse, right_inverse,
    fixed_zero, basin_isOpen, basin_boundary_nonempty,
    ⟨cylinder, cylinder_open, by norm_num [cylinder, radius, plane], cylinder_subset⟩, ?_⟩
  intro N
  obtain ⟨q, hq, h⟩ := no_uniform_exit.2 N
  refine ⟨q, hq, fun k hk => ?_⟩
  obtain ⟨hz, hope, hmargin⟩ := h k hk
  refine ⟨hz, ?_, ?_⟩
  · apply lt_of_lt_of_le (show (1/8:ℝ) < 1 by norm_num)
    apply Real.le_sqrt_of_sq_le
    simpa using hope
  · apply lt_of_lt_of_le (show (1/8:ℝ) < 1/4 by norm_num)
    apply le_csInf (basin_boundary_nonempty.image _)
    rintro d ⟨w, hw, rfl⟩
    exact Real.le_sqrt_of_sq_le (hmargin w hw)

end
end ThickBasin
