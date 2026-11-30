import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.ProdL2

open scoped BigOperators
open Filter Topology

namespace FiniteDefect

theorem shift_energy {x y xTail yTail xHead yHead d dTail : ℝ}
    (hd : x - y = d) (hdTail : xTail - yTail = dTail)
    (hx : x = xHead + xTail) (hy : y = yHead + yTail) :
    dTail + xHead = d + yHead := by linarith

section Isometry

variable {𝕜 H V : Type*} [RCLike 𝕜] [AddCommGroup H] [Module 𝕜 H]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]

theorem extend_equal_norm (F G : H →ₗ[𝕜] V) (h : ∀ x, ‖F x‖ = ‖G x‖) :
    ∃ U : V ≃ₗᵢ[𝕜] V, ∀ x, U (F x) = G x := by
  have hker : LinearMap.ker F ≤ LinearMap.ker G := by
    intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    apply norm_eq_zero.mp
    rw [← h, hx, norm_zero]
  let L : LinearMap.range F →ₗ[𝕜] V :=
    (LinearMap.ker F).liftQ G hker ∘ₗ F.quotKerEquivRange.symm.toLinearMap
  have hL (x : H) : L (F.rangeRestrict x) = G x := by
    change (LinearMap.ker F).liftQ G hker (F.quotKerEquivRange.symm (F.rangeRestrict x)) = G x
    have hmk : F.quotKerEquivRange (Submodule.Quotient.mk x) = F.rangeRestrict x := Subtype.ext (by simp)
    rw [← hmk, LinearEquiv.symm_apply_apply]
    rfl
  let I : LinearMap.range F →ₗᵢ[𝕜] V :=
    { toLinearMap := L
      norm_map' := by
        intro v
        obtain ⟨x, hx⟩ := v.property
        have hvr : F.rangeRestrict x = v := Subtype.ext hx
        rw [← hvr, hL]
        exact (h x).symm }
  let U := I.extend
  refine ⟨LinearIsometryEquiv.ofSurjective U (LinearMap.surjective_of_injective U.injective), ?_⟩
  intro x
  change U (F x) = G x
  exact (I.extend_apply (F.rangeRestrict x)).trans (hL x)

end Isometry

section Realization

variable {𝕜 H L V W : Type*} [RCLike 𝕜] [AddCommGroup H] [Module 𝕜 H]
  [NormedAddCommGroup L] [NormedSpace 𝕜 L]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
  [NormedAddCommGroup W] [InnerProductSpace 𝕜 W] [FiniteDimensional 𝕜 W]

theorem shift_defect_realization
    (S : H →ₗ[𝕜] H) (X Y : H →ₗ[𝕜] L) (d : H →ₗ[𝕜] V)
    (x y : H →ₗ[𝕜] W)
    (hD : ∀ h, ‖X h‖ ^ 2 - ‖Y h‖ ^ 2 = ‖d h‖ ^ 2)
    (hX : ∀ h, ‖X h‖ ^ 2 = ‖x h‖ ^ 2 + ‖X (S h)‖ ^ 2)
    (hY : ∀ h, ‖Y h‖ ^ 2 = ‖y h‖ ^ 2 + ‖Y (S h)‖ ^ 2) :
    ∃ U : WithLp 2 (V × W) ≃ₗᵢ[𝕜] WithLp 2 (V × W),
      ∀ h, U (WithLp.toLp 2 (d (S h), x h)) = WithLp.toLp 2 (d h, y h) := by
  let F : H →ₗ[𝕜] WithLp 2 (V × W) :=
    (WithLp.linearEquiv 2 𝕜 (V × W)).symm.toLinearMap ∘ₗ ((d ∘ₗ S).prod x)
  let G : H →ₗ[𝕜] WithLp 2 (V × W) :=
    (WithLp.linearEquiv 2 𝕜 (V × W)).symm.toLinearMap ∘ₗ (d.prod y)
  exact extend_equal_norm F G fun h => by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    exact shift_energy (hD h) (hD (S h)) (hX h) (hY h)

omit [FiniteDimensional 𝕜 V] [FiniteDimensional 𝕜 W] in
theorem transfer_energy
    (U : WithLp 2 (V × W) ≃ₗᵢ[𝕜] WithLp 2 (V × W))
    (z : 𝕜) (w : V) (v output : W)
    (hU : U (WithLp.toLp 2 (w, v)) = WithLp.toLp 2 (z⁻¹ • w, output)) :
    ‖v‖ ^ 2 - ‖output‖ ^ 2 = (‖z‖⁻¹ ^ 2 - 1) * ‖w‖ ^ 2 := by
  have h := congrArg (fun u : WithLp 2 (V × W) => ‖u‖ ^ 2) hU
  simp only [LinearIsometryEquiv.norm_map, WithLp.prod_norm_sq_eq_of_L2,
    WithLp.fst, WithLp.snd, norm_smul, norm_inv, mul_pow] at h
  linarith

end Realization

section Recursion

variable {𝕜 V W : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  [NormedAddCommGroup W] [NormedSpace 𝕜 W]

variable (A : V →L[𝕜] V) (B : W →L[𝕜] V) (C : V →L[𝕜] W)
  (E : W →L[𝕜] W) (d : ℕ → V) (x y : ℕ → W)

theorem state_truncation
    (hd : ∀ k, d k = A (d (k+1)) + B (x k)) (k m : ℕ) :
    d k = (A ^ m) (d (k+m)) +
      ∑ j ∈ Finset.range m, (A ^ j) (B (x (k+j))) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, pow_succ]
    nth_rw 1 [ih]
    nth_rw 1 [hd (k+m)]
    change _ = (A ^ m) (A (d (k+(m+1)))) + _
    rw [map_add]
    ac_rfl

theorem output_truncation
    (hd : ∀ k, d k = A (d (k+1)) + B (x k))
    (hy : ∀ k, y k = C (d (k+1)) + E (x k)) (k m : ℕ) :
    y k = E (x k) + (∑ j ∈ Finset.range m, C ((A ^ j) (B (x (k+1+j))))) +
      C ((A ^ m) (d (k+1+m))) := by
  rw [hy, state_truncation A B d x hd (k+1) m, map_add, map_sum]
  ac_rfl

theorem output_tendsto
    (hd : ∀ k, d k = A (d (k+1)) + B (x k))
    (hy : ∀ k, y k = C (d (k+1)) + E (x k))
    (hA : ‖A‖ ≤ 1) (hzero : Tendsto d atTop (𝓝 0)) (k : ℕ) :
    Tendsto
      (fun m : ℕ => E (x k) + ∑ j ∈ Finset.range m, C ((A ^ j) (B (x (k+1+j)))))
      atTop (𝓝 (y k)) := by
  have htail : Tendsto (fun m : ℕ => d (k+1+m)) atTop (𝓝 0) := by
    apply hzero.comp
    exact tendsto_atTop_mono (fun n => by simp) tendsto_id
  have hs : Tendsto (fun m : ℕ => (A ^ m) (d (k+1+m))) atTop (𝓝 0) := by
    apply squeeze_zero_norm
    · intro m
      calc
        ‖(A ^ m) (d (k+1+m))‖ ≤ ‖A ^ m‖ * ‖d (k+1+m)‖ := (A ^ m).le_opNorm _
        _ ≤ ‖d (k+1+m)‖ := by
          have hp : ∀ n : ℕ, ‖A ^ n‖ ≤ 1 := by
            intro n
            induction n with
            | zero =>
              rw [pow_zero]
              change ‖ContinuousLinearMap.id 𝕜 V‖ ≤ 1
              exact ContinuousLinearMap.norm_id_le
            | succ n hn =>
              rw [pow_succ]
              exact (norm_mul_le _ _).trans
                (by simpa using mul_le_mul hn hA (norm_nonneg _) zero_le_one)
          specialize hp m
          nlinarith [norm_nonneg (d (k+1+m))]
    · simpa only [norm_zero] using htail.norm
  have hc : Tendsto (fun m : ℕ => C ((A ^ m) (d (k+1+m)))) atTop (𝓝 0) := by
    have hcomp := (C.continuous.tendsto 0).comp hs
    rw [map_zero] at hcomp
    exact hcomp
  have heq : ∀ m, E (x k) + (∑ j ∈ Finset.range m, C ((A ^ j) (B (x (k+1+j))))) =
      y k - C ((A ^ m) (d (k+1+m))) := by
    intro m
    exact eq_sub_of_add_eq (output_truncation A B C E d x y hd hy k m).symm
  simpa only [heq, sub_zero] using (tendsto_const_nhds (x := y k)).sub hc

end Recursion

section Degree

variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

theorem determinant_row_degree (M : Matrix ι ι (Polynomial R))
    (bound : ι → ℕ) (h : ∀ i j, (M i j).natDegree ≤ bound i) :
    M.det.natDegree ≤ ∑ i, bound i := by
  rw [Matrix.det_apply]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro σ _
  calc
    _ ≤ (∏ i, M (σ i) i).natDegree := Polynomial.natDegree_smul_le _ _
    _ ≤ ∑ i, (M (σ i) i).natDegree := Polynomial.natDegree_prod_le _ _
    _ ≤ ∑ i, bound (σ i) := Finset.sum_le_sum (fun i _ => h (σ i) i)
    _ = ∑ i, bound i := Equiv.sum_comp σ bound

theorem determinant_affine_rows {r n : ℕ}
    (M : Matrix (Fin r ⊕ Fin n) (Fin r ⊕ Fin n) (Polynomial R))
    (hTop : ∀ i j, (M (Sum.inl i) j).natDegree ≤ 1)
    (hBottom : ∀ i j, (M (Sum.inr i) j).natDegree = 0) :
    M.det.natDegree ≤ r := by
  have h := determinant_row_degree M (Sum.elim (fun _ => 1) (fun _ => 0))
    (fun i j => by cases i with
      | inl i => exact hTop i j
      | inr i => simp [hBottom i j])
  simpa [Fintype.sum_sum_type] using h

end Degree

#print axioms shift_energy
#print axioms shift_defect_realization
#print axioms transfer_energy
#print axioms output_truncation
#print axioms output_tendsto
#print axioms determinant_affine_rows

end FiniteDefect
