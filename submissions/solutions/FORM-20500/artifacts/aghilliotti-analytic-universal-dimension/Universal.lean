import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped ENNReal

namespace UniversalMIsometry

noncomputable abbrev H := lp (fun _ : ℕ => ℂ) 2

noncomputable def affine (a : ℝ) (n : ℕ) : ℝ := 1 + a * (n : ℝ)
noncomputable def ratio (a : ℝ) (n : ℕ) : ℝ := affine a (n+1) / affine a n
noncomputable def weight (a : ℝ) (n : ℕ) : ℝ := Real.sqrt (ratio a n)

private theorem affine_pos {a : ℝ} (ha : 0 ≤ a) (n : ℕ) : 0 < affine a n := by
  unfold affine
  positivity

private theorem ratio_nonneg {a : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    0 ≤ ratio a n :=
  div_nonneg (affine_pos ha _).le (affine_pos ha _).le

private theorem ratio_le {a : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    ratio a n ≤ 1+a := by
  apply (div_le_iff₀ (affine_pos ha n)).2
  have h := mul_nonneg (sq_nonneg a) (Nat.cast_nonneg n)
  simp [affine, Nat.cast_add]
  nlinarith

private theorem ratio_two_step {a : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    ratio a (n+1) * ratio a n + 1 = 2 * ratio a n := by
  unfold ratio
  field_simp [(affine_pos ha (n+1)).ne', (affine_pos ha n).ne']
  simp [affine, Nat.cast_add]
  ring

private theorem l2_hasSum (x : H) : HasSum (fun n => ‖x n‖ ^ (2 : ℕ)) (‖x‖ ^ (2 : ℕ)) := by
  have h : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  simpa [ENNReal.toReal_ofNat, Real.rpow_natCast] using lp.hasSum_norm h x

private theorem weighted_summable {a : ℝ} (ha : 0 ≤ a) (x : H) :
    Summable (fun n => ratio a n * ‖x n‖ ^ (2 : ℕ)) := by
  refine Summable.of_nonneg_of_le ?_ ?_ ((l2_hasSum x).summable.mul_left (1+a))
  · intro n
    exact mul_nonneg (ratio_nonneg ha n) (sq_nonneg _)
  · intro n
    exact mul_le_mul_of_nonneg_right (ratio_le ha n) (sq_nonneg _)

private noncomputable def raw (a : ℝ) (x : H) : ℕ → ℂ
  | 0 => 0
  | n+1 => (weight a n : ℂ) * x n

private theorem raw_succ_sq {a : ℝ} (ha : 0 ≤ a) (x : H) (n : ℕ) :
    ‖raw a x (n+1)‖ ^ (2 : ℕ) = ratio a n * ‖x n‖ ^ (2 : ℕ) := by
  change ‖(weight a n : ℂ) * x n‖ ^ (2 : ℕ) = _
  rw [weight, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg (ratio a n)), mul_pow, Real.sq_sqrt (ratio_nonneg ha n)]

private theorem raw_mem {a : ℝ} (ha : 0 ≤ a) (x : H) : Memℓp (raw a x) 2 := by
  apply memℓp_gen
  have h : Summable (fun n => ‖raw a x n‖ ^ (2 : ℕ)) := by
    apply (summable_nat_add_iff 1).mp
    simpa only [raw_succ_sq ha] using weighted_summable ha x
  simpa [ENNReal.toReal_ofNat, Real.rpow_natCast] using h

private noncomputable def asLinear {a : ℝ} (ha : 0 ≤ a) : H →ₗ[ℂ] H where
  toFun x := ⟨raw a x, raw_mem ha x⟩
  map_add' x y := by
    apply lp.ext
    funext i
    cases i with
    | zero => change (0 : ℂ) = 0+0; simp
    | succ i =>
      change (weight a i : ℂ) * (x i+y i) =
        (weight a i : ℂ) * x i + (weight a i : ℂ) * y i
      exact mul_add _ _ _
  map_smul' c x := by
    apply lp.ext
    funext i
    cases i with
    | zero => change (0 : ℂ) = c*0; simp
    | succ i =>
      change (weight a i : ℂ) * (c*x i) = c * ((weight a i : ℂ)*x i)
      ring

private theorem lin_norm_sq {a : ℝ} (ha : 0 ≤ a) (x : H) :
    ‖asLinear ha x‖^2 = ∑' n, ratio a n * ‖x n‖^2 := by
  rw [← (l2_hasSum (asLinear ha x)).tsum_eq,
    (l2_hasSum (asLinear ha x)).summable.tsum_eq_zero_add]
  change ‖raw a x 0‖ ^ (2 : ℕ) + (∑' n, ‖raw a x (n+1)‖ ^ (2 : ℕ)) = _
  have h : raw a x 0 = 0 := rfl
  rw [h]
  simp [raw_succ_sq ha]

private theorem lin_bound {a : ℝ} (ha : 0 ≤ a) (x : H) :
    ‖asLinear ha x‖ ≤ Real.sqrt (1+a) * ‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [lin_norm_sq ha, mul_pow, Real.sq_sqrt (by positivity),
    ← (l2_hasSum x).tsum_eq, ← tsum_mul_left]
  exact (weighted_summable ha x).tsum_le_tsum
    (fun n => mul_le_mul_of_nonneg_right (ratio_le ha n) (sq_nonneg _))
    ((l2_hasSum x).summable.mul_left _)

noncomputable def shift {a : ℝ} (ha : 0 ≤ a) : H →L[ℂ] H :=
  (asLinear ha).mkContinuous (Real.sqrt (1+a)) (lin_bound ha)

private theorem shift_norm_sq {a : ℝ} (ha : 0 ≤ a) (x : H) :
    ‖shift ha x‖ ^ (2 : ℕ) = ∑' n, ratio a n * ‖x n‖ ^ (2 : ℕ) :=
  lin_norm_sq ha x

private theorem two_norm_sq {a : ℝ} (ha : 0 ≤ a) (x : H) :
    ‖shift ha (shift ha x)‖ ^ (2 : ℕ) = ∑' n, (ratio a (n+1) * ratio a n) * ‖x n‖ ^ (2 : ℕ) := by
  rw [shift_norm_sq ha, (weighted_summable ha (shift ha x)).tsum_eq_zero_add]
  change ratio a 0 * ‖raw a x 0‖ ^ (2 : ℕ) +
    (∑' n, ratio a (n+1) * ‖raw a x (n+1)‖ ^ (2 : ℕ)) = _
  have h : raw a x 0 = 0 := rfl
  rw [h]
  simp [raw_succ_sq ha, mul_assoc]

private theorem two_summable {a : ℝ} (ha : 0 ≤ a) (x : H) :
    Summable (fun n => (ratio a (n+1) * ratio a n) * ‖x n‖ ^ (2 : ℕ)) := by
  have h := (summable_nat_add_iff 1).mpr (weighted_summable ha (shift ha x))
  change Summable (fun n => ratio a (n+1) * ‖raw a x (n+1)‖ ^ (2 : ℕ)) at h
  simpa [raw_succ_sq ha, mul_assoc] using h

theorem shift_two_defect {a : ℝ} (ha : 0 ≤ a) (x : H) :
    ‖shift ha (shift ha x)‖ ^ (2 : ℕ) + ‖x‖ ^ (2 : ℕ) =
      2 * ‖shift ha x‖ ^ (2 : ℕ) := by
  rw [two_norm_sq ha, ← (l2_hasSum x).tsum_eq, ← (two_summable ha x).tsum_add
    (l2_hasSum x).summable, shift_norm_sq ha, ← tsum_mul_left]
  congr 1
  funext n
  have he := congrArg (fun t : ℝ => t * ‖x n‖ ^ (2 : ℕ)) (ratio_two_step ha n)
  linear_combination he

def defect {K : Type*} [NormedAddCommGroup K] (T : K → K) : ℕ → K → ℝ
  | 0, x => ‖x‖ ^ (2 : ℕ)
  | n+1, x => defect T n (T x) - defect T n x

theorem shift_all_higher {a : ℝ} (ha : 0 ≤ a) (m : ℕ) (x : H) :
    defect (shift ha) (m+2) x = 0 := by
  induction m generalizing x with
  | zero =>
    simp only [defect]
    linarith [shift_two_defect ha x]
  | succ m ih =>
    change defect (shift ha) (m+2) (shift ha x) -
      defect (shift ha) (m+2) x = 0
    rw [ih, ih, sub_self]

private noncomputable def ezero : H := lp.single 2 0 1

private theorem norm_ezero : ‖ezero‖ = 1 := by
  rw [ezero, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_one]

private theorem norm_shift_ezero_lb {a : ℝ} (ha : 0 ≤ a) :
    Real.sqrt (1+a) ≤ ‖shift ha ezero‖ := by
  have h := lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) (shift ha ezero) 1
  change ‖raw a ezero 1‖ ≤ _ at h
  simpa [raw, ezero, weight, ratio, affine,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)] using h

theorem norm_shift {a : ℝ} (ha : 0 ≤ a) : ‖shift ha‖ = Real.sqrt (1+a) := by
  apply le_antisymm
  · exact (shift ha).opNorm_le_bound (Real.sqrt_nonneg _) (lin_bound ha)
  · have h := (shift ha).le_opNorm ezero
    rw [norm_ezero, mul_one] at h
    exact (norm_shift_ezero_lb ha).trans h

-- An intertwining linear isometry identifies a bounded operator with an invariant restriction.
def Realizes {K : Type*} [NormedAddCommGroup K] [NormedSpace ℂ K]
    (A : K →L[ℂ] K) (T : H →L[ℂ] H) : Prop :=
  ∃ i : H →ₗᵢ[ℂ] K, ∀ x, A (i x) = i (T x)

theorem no_bounded_universal {K : Type*} [NormedAddCommGroup K] [NormedSpace ℂ K]
    (A : K →L[ℂ] K) (m : ℕ) :
    ¬ ∀ T : H →L[ℂ] H, (∀ x, defect T (m+2) x = 0) → Realizes A T := by
  intro h
  let a : ℝ := (‖A‖+1)^2
  have ha : 0 ≤ a := sq_nonneg _
  obtain ⟨i, hi⟩ := h (shift ha) (shift_all_higher ha m)
  have hl := norm_shift_ezero_lb ha
  have hu := A.le_opNorm (i ezero)
  rw [hi, i.norm_map, i.norm_map, norm_ezero, mul_one] at hu
  have hs : (Real.sqrt (1+a))^2 ≤ ‖A‖^2 :=
    (sq_le_sq₀ (Real.sqrt_nonneg _) (norm_nonneg _)).mpr (hl.trans hu)
  rw [Real.sq_sqrt (by positivity)] at hs
  dsimp [a] at hs
  nlinarith [norm_nonneg A]

-- An analytic Brownian shift on the same ℓ², using its zero coordinate
-- for the scalar summand and its positive coordinates for the shift summand.
private noncomputable def brownRaw (ζ : ℂ) (σ : ℝ) (x : H) : ℕ → ℂ
  | 0 => ζ * x 0
  | 1 => (σ : ℂ) * x 0
  | n+2 => x (n+1)

private theorem brown_mem (ζ : ℂ) (σ : ℝ) (x : H) :
    Memℓp (brownRaw ζ σ x) 2 := by
  apply memℓp_gen
  have h : Summable (fun n => ‖brownRaw ζ σ x n‖ ^ (2 : ℕ)) := by
    apply (summable_nat_add_iff 2).mp
    change Summable (fun n => ‖x (n+1)‖ ^ (2 : ℕ))
    exact (summable_nat_add_iff 1).mpr (l2_hasSum x).summable
  simpa [ENNReal.toReal_ofNat, Real.rpow_natCast] using h

private noncomputable def brownLin (ζ : ℂ) (σ : ℝ) : H →ₗ[ℂ] H where
  toFun x := ⟨brownRaw ζ σ x, brown_mem ζ σ x⟩
  map_add' x y := by
    apply lp.ext
    funext i
    rcases i with _ | _ | i
    · change ζ*(x 0+y 0) = ζ*x 0+ζ*y 0
      exact mul_add _ _ _
    · change (σ : ℂ)*(x 0+y 0) = (σ : ℂ)*x 0+(σ : ℂ)*y 0
      exact mul_add _ _ _
    · rfl
  map_smul' c x := by
    apply lp.ext
    funext i
    rcases i with _ | _ | i
    · change ζ*(c*x 0) = c*(ζ*x 0)
      ring
    · change (σ : ℂ)*(c*x 0) = c*((σ : ℂ)*x 0)
      ring
    · rfl

private theorem brownLin_norm_sq {ζ : ℂ} (hζ : ‖ζ‖ = 1) (σ : ℝ) (x : H) :
    ‖brownLin ζ σ x‖ ^ (2 : ℕ) = ‖x‖ ^ (2 : ℕ) + σ^2 * ‖x 0‖^2 := by
  let g := fun n => ‖brownRaw ζ σ x n‖ ^ (2 : ℕ)
  have hg : Summable g := (l2_hasSum (brownLin ζ σ x)).summable
  have hg' : Summable (fun n => g (n+1)) := (summable_nat_add_iff 1).mpr hg
  rw [← (l2_hasSum (brownLin ζ σ x)).tsum_eq, ← (l2_hasSum x).tsum_eq]
  change (∑' n, g n) = (∑' n, ‖x n‖ ^ (2 : ℕ)) + σ^2 * ‖x 0‖^2
  rw [hg.tsum_eq_zero_add, hg'.tsum_eq_zero_add, (l2_hasSum x).summable.tsum_eq_zero_add]
  change ‖ζ*x 0‖ ^ (2 : ℕ) + (‖(σ : ℂ)*x 0‖ ^ (2 : ℕ) +
    (∑' n, ‖x (n+1)‖ ^ (2 : ℕ))) =
      (‖x 0‖ ^ (2 : ℕ) + (∑' n, ‖x (n+1)‖ ^ (2 : ℕ))) + σ^2 * ‖x 0‖^2
  simp only [norm_mul, hζ, one_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

private theorem brown_bound {ζ : ℂ} (hζ : ‖ζ‖ = 1) (σ : ℝ) (x : H) :
    ‖brownLin ζ σ x‖ ≤ Real.sqrt (1+σ^2) * ‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  have h := lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) x 0
  have h0 := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr h
  have h1 := mul_le_mul_of_nonneg_left h0 (sq_nonneg σ)
  rw [brownLin_norm_sq hζ, mul_pow, Real.sq_sqrt (by positivity)]
  nlinarith

noncomputable def brownian {ζ : ℂ} (hζ : ‖ζ‖ = 1) (σ : ℝ) : H →L[ℂ] H :=
  (brownLin ζ σ).mkContinuous (Real.sqrt (1+σ^2)) (brown_bound hζ σ)

theorem brownian_energy {ζ : ℂ} (hζ : ‖ζ‖ = 1) (σ : ℝ) (x : H) :
    ‖brownian hζ σ x‖ ^ (2 : ℕ) - ‖x‖ ^ (2 : ℕ) = σ^2 * ‖x 0‖^2 := by
  change ‖brownLin ζ σ x‖ ^ (2 : ℕ) - ‖x‖ ^ (2 : ℕ) = _
  rw [brownLin_norm_sq hζ]
  ring

theorem brownian_zero {ζ : ℂ} (hζ : ‖ζ‖ = 1) (σ : ℝ) (x : H) :
    brownian hζ σ x 0 = ζ * x 0 := rfl

theorem brownian_defect {ζ : ℂ} (hζ : ‖ζ‖ = 1) (σ : ℝ) (x : H) :
    defect (brownian hζ σ) 2 x = 0 := by
  have hx := brownian_energy hζ σ x
  have hxx := brownian_energy hζ σ (brownian hζ σ x)
  rw [brownian_zero, norm_mul, hζ, one_mul] at hxx
  simp only [defect]
  linarith

theorem brownian_norm {ζ : ℂ} (hζ : ‖ζ‖ = 1) (σ : ℝ) :
    ‖brownian hζ σ‖ = Real.sqrt (1+σ^2) := by
  apply le_antisymm
  · exact (brownian hζ σ).opNorm_le_bound (Real.sqrt_nonneg _) (brown_bound hζ σ)
  · have h := (brownian hζ σ).le_opNorm ezero
    rw [norm_ezero, mul_one] at h
    have hn := brownian_energy hζ σ ezero
    rw [norm_ezero] at hn
    have h0 : ezero 0 = 1 := lp.single_apply_self 2 0 1
    rw [h0, norm_one, one_pow, mul_one] at hn
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (norm_nonneg _)).mp
    rw [Real.sq_sqrt (by positivity)]
    have hsq := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr h
    linarith

private def iterate (T : H → H) : ℕ → H → H
  | 0, x => x
  | n+1, x => T (iterate T n x)

private theorem brown_phase {ζ : ℂ} (hζ : ‖ζ‖ = 1) (σ : ℝ)
    (k j : ℕ) (hj : 1 ≤ j) (hjk : j ≤ k) (x : H) :
    ζ^j * iterate (brownian hζ σ) k x j =
      (σ : ℂ) * iterate (brownian hζ σ) k x 0 := by
  induction k generalizing j with
  | zero => omega
  | succ k ih =>
    rcases j with _ | _ | j
    · omega
    · change ζ^1 * ((σ : ℂ) * iterate (brownian hζ σ) k x 0) =
        (σ : ℂ) * (ζ * iterate (brownian hζ σ) k x 0)
      ring
    · change ζ^(j+2) * iterate (brownian hζ σ) k x (j+1) =
        (σ : ℂ) * (ζ * iterate (brownian hζ σ) k x 0)
      rw [pow_succ, mul_comm (ζ^(j+1)) ζ, mul_assoc, ih (j+1) (by omega) (by omega)]
      ring

theorem brownian_analytic {ζ : ℂ} (hζ : ‖ζ‖ = 1) {σ : ℝ} (hσ : σ ≠ 0)
    (y : H) (hy : ∀ k : ℕ, ∃ x, iterate (brownian hζ σ) k x = y) :
    y = 0 := by
  have hphase (j : ℕ) (hj : 1 ≤ j) : ζ^j * y j = (σ : ℂ) * y 0 := by
    obtain ⟨x, hx⟩ := hy j
    rw [← hx]
    exact brown_phase hζ σ j j hj le_rfl x
  have hnorm (i : ℕ) : ‖y (i+1)‖ = |σ| * ‖y 0‖ := by
    have h := congrArg norm (hphase (i+1) (by omega))
    simpa [norm_mul, norm_pow, hζ, Complex.norm_real, Real.norm_eq_abs] using h
  have hs : Summable (fun i : ℕ => (|σ| * ‖y 0‖)^2) := by
    have h := (summable_nat_add_iff 1).mpr (l2_hasSum y).summable
    simpa only [hnorm] using h
  have hprod : (|σ| * ‖y 0‖)^2 = 0 := by
    have ht := hs.tendsto_atTop_zero
    exact tendsto_nhds_unique tendsto_const_nhds ht
  have hy0 : y 0 = 0 := by
    have h := sq_eq_zero_iff.mp hprod
    exact norm_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (abs_ne_zero.mpr hσ))
  apply lp.ext
  funext j
  cases j with
  | zero => exact hy0
  | succ j =>
    apply norm_eq_zero.mp
    rw [hnorm, hy0, norm_zero, mul_zero]

section Host

open scoped InnerProductSpace ComplexConjugate
open ContinuousLinearMap

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

omit [CompleteSpace K] in
private theorem energy_orbit (A : K →L[ℂ] K) (ha : ∀ x, defect A 2 x = 0)
    (x : K) (n : ℕ) :
    ‖(A^n) x‖^2 = ‖x‖^2 + (n : ℝ) * defect A 1 x := by
  have he (y : K) : defect A 1 (A y) = defect A 1 y := sub_eq_zero.mp (ha y)
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    change ‖(A^n) (A x)‖^2 = _
    rw [ih, he, Nat.cast_succ]
    simp only [defect]
    ring

omit [CompleteSpace K] in
private theorem expanding (A : K →L[ℂ] K) (ha : ∀ x, defect A 2 x = 0) (x : K) :
    ‖x‖ ≤ ‖A x‖ := by
  by_contra! h
  have hsq := (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr h
  have hn : 0 < -defect A 1 x := by
    simp only [defect]
    linarith
  obtain ⟨n, hn'⟩ := exists_nat_gt (‖x‖^2 / (-defect A 1 x))
  have hb := (div_lt_iff₀ hn).mp hn'
  have hp := sq_nonneg ‖(A^n) x‖
  rw [energy_orbit A ha] at hp
  linarith

theorem host_defect_factor (A : K →L[ℂ] K) (ha : ∀ x, defect A 2 x = 0) :
    ∃ D : K →L[ℂ] K, ∀ x, ‖D x‖^2 = defect A 1 x := by
  let Δ : K →L[ℂ] K := adjoint A ∘L A - 1
  have hle : (1 : K →L[ℂ] K) ≤ adjoint A ∘L A := by
    simpa only [one_def, adjoint_id, id_comp] using
      (norm_map_le_norm_map_iff_le (.id ℂ K) A).mp (expanding A ha)
  have hΔ : Δ.IsPositive := le_def.mp hle
  obtain ⟨D, hs, _, hD⟩ := CFC.exists_sqrt_of_isSelfAdjoint_of_quasispectrumRestricts
    hΔ.isSelfAdjoint hΔ.spectrumRestricts
  refine ⟨D, fun x => ?_⟩
  have hmul : adjoint D ∘L D = Δ := calc
    adjoint D ∘L D = D^2 := by rw [← star_eq_adjoint, hs.star_eq, sq]; rfl
    _ = Δ := hD
  rw [apply_norm_sq_eq_inner_adjoint_left, hmul]
  simp only [Δ, sub_apply, inner_sub_left, map_sub, one_apply_eq_self, defect,
    ← apply_norm_sq_eq_inner_adjoint_left, inner_self_eq_norm_sq]

omit [CompleteSpace K] in
private theorem inner_of_equal_norms (D E : K →L[ℂ] K) (h : ∀ x, ‖D x‖ = ‖E x‖)
    (x y : K) : ⟪D x, D y⟫_ℂ = ⟪E x, E y⟫_ℂ := by
  rw [inner_eq_sum_norm_sq_div_four, inner_eq_sum_norm_sq_div_four]
  simp only [← map_smul, ← map_add, ← map_sub, h]

private theorem brownian_basis_transition {ζ : ℂ} (hζ : ‖ζ‖ = 1) (σ : ℝ) :
    brownian hζ σ ezero = ζ • ezero + (σ : ℂ) • (lp.single 2 1 1 : H) := by
  apply lp.ext
  funext n
  rcases n with _ | _ | n
  · change ζ * ezero 0 = ζ * ezero 0 + (σ : ℂ) * (lp.single 2 1 1 : H) 0
    simp
  · change (σ : ℂ) * ezero 0 = ζ * ezero 1 + (σ : ℂ) * (lp.single 2 1 1 : H) 1
    simp [ezero]
  · change ezero (n+1) = ζ * ezero (n+2) + (σ : ℂ) * (lp.single 2 1 1 : H) (n+2)
    simp [ezero]

/-- Brownian inputs of distinct phases yield nonzero orthogonal defect vectors in a 2-isometric host. -/
theorem orthogonal_host_vectors (A : K →L[ℂ] K) (ha : ∀ x, defect A 2 x = 0)
    {I : Type*} (phase : I → ℂ) (unit : ∀ i, ‖phase i‖ = 1) (hinj : Function.Injective phase)
    {σ : ℝ} (hσ : σ ≠ 0) (J : I → H →ₗᵢ[ℂ] K)
    (hJ : ∀ i x, A (J i x) = J i (brownian (unit i) σ x)) :
    ∃ w : I → K, (∀ i, w i ≠ 0) ∧ (∀ i j, i ≠ j → ⟪w i, w j⟫_ℂ = 0) := by
  obtain ⟨D, hD⟩ := host_defect_factor A ha
  have henergy (i : I) (x : H) : ‖D (J i x)‖^2 = σ^2 * ‖x 0‖^2 := by
    rw [hD]
    simp only [defect, hJ, LinearIsometry.norm_map]
    exact brownian_energy (unit i) σ x
  let eone : H := lp.single 2 1 1
  have hk (i : I) : D (J i eone) = 0 := by
    apply norm_eq_zero.mp
    apply sq_eq_zero_iff.mp
    rw [henergy]
    simp [eone]
  have hw (i : I) : D (J i ezero) ≠ 0 := by
    intro hz
    have h := henergy i ezero
    rw [hz] at h
    simp only [norm_zero, zero_pow two_ne_zero, ezero, lp.single_apply_self,
      norm_one, one_pow, mul_one] at h
    exact hσ (sq_eq_zero_iff.mp h.symm)
  have hv (i : I) : D (A (J i ezero)) = phase i • D (J i ezero) := by
    rw [hJ, brownian_basis_transition, map_add, map_smul, map_smul, map_add,
      map_smul, map_smul]
    change _ + (σ : ℂ) • D (J i eone) = _
    rw [hk, smul_zero, add_zero]
  have hnorm (x : K) : ‖D (A x)‖ = ‖D x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [hD, hD]
    exact sub_eq_zero.mp (ha x)
  refine ⟨fun i => D (J i ezero), hw, fun i j hij => ?_⟩
  have h := inner_of_equal_norms (D ∘L A) D hnorm (J i ezero) (J j ezero)
  change ⟪D (A (J i ezero)), D (A (J j ezero))⟫_ℂ = _ at h
  rw [hv, hv, inner_smul_left, inner_smul_right, starRingEnd_apply] at h
  have hne : star (phase i) * phase j ≠ 1 := by
    intro he
    have hunit : phase i * star (phase i) = 1 := by
      change phase i * conj (phase i) = _
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, unit i]
      norm_num
    apply hij
    apply hinj
    calc
      phase i = phase i * 1 := by simp
      _ = phase i * (star (phase i) * phase j) := by rw [he]
      _ = phase j := by rw [← mul_assoc, hunit, one_mul]
  have hf : (star (phase i) * phase j - 1) * ⟪D (J i ezero), D (J j ezero)⟫_ℂ = 0 := by
    linear_combination h
  exact (mul_eq_zero.mp hf).resolve_left (sub_ne_zero.mpr hne)

end Host

end UniversalMIsometry
