import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Instances.RealVectorSpace
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting

open Filter Topology
open scoped ZeroAtInfty

noncomputable section
namespace BanachTorus

abbrev Circle := AddCircle (1 : ℝ)
abbrev Seq (ι A : Type*) [TopologicalSpace ι] [TopologicalSpace A] [Zero A] := C₀(ι, A)

variable {ι A : Type*} [TopologicalSpace ι] [SeminormedAddCommGroup A]

lemma norm_apply_le (f : Seq ι A) (i : ι) : ‖f i‖ ≤ ‖f‖ :=
  f.toBCF.norm_coe_le_norm i

lemma norm_le_of_apply (f : Seq ι A) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i, ‖f i‖ ≤ C) : ‖f‖ ≤ C :=
  (BoundedContinuousFunction.norm_le hC).mpr h

lemma coe_circle_norm_le (s : ℝ) : ‖(s : Circle)‖ ≤ ‖s‖ := by
  rw [AddCircle.norm_eq, Real.norm_eq_abs]
  simpa using (round_le (α := ℝ) s 0)

lemma circle_exists_representative (z : Circle) :
    ∃ s : ℝ, (s : Circle) = z ∧ ‖s‖ = ‖z‖ := by
  obtain ⟨x⟩ := z
  refine ⟨x - (round x : ℤ), ?_, ?_⟩
  · change (((x - (round x : ℤ)) : ℝ) : Circle) = (x : Circle)
    rw [AddCircle.coe_sub]
    have h : (((round x : ℤ) : ℝ) : Circle) = 0 := by
      rw [AddCircle.coe_eq_zero_iff]
      exact ⟨round x, by simp [zsmul_eq_mul]⟩
    rw [h, sub_zero]
  · change ‖x - (round x : ℤ)‖ = ‖(x : Circle)‖
    simp [Real.norm_eq_abs, AddCircle.norm_eq]

variable {I : Type*} [TopologicalSpace I] [DiscreteTopology I]

def quotientHom : Seq I ℝ →+ Seq I Circle where
  toFun f :=
    ⟨⟨fun i => (f i : Circle), continuous_of_discreteTopology⟩, by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [(Metric.tendsto_nhds.mp f.zero_at_infty' ε hε)] with i hi
      simp only [dist_zero_right] at hi ⊢
      exact (coe_circle_norm_le _).trans_lt hi⟩
  map_zero' := by ext i; change ((0 : ℝ) : Circle) = 0; rfl
  map_add' f g := by ext i; exact AddCircle.coe_add _ _ _

lemma quotient_norm_le (f : Seq I ℝ) : ‖quotientHom f‖ ≤ ‖f‖ :=
  norm_le_of_apply _ (norm_nonneg _) fun _i =>
    (coe_circle_norm_le _).trans (norm_apply_le _ _)

lemma quotient_continuous : Continuous (quotientHom : Seq I ℝ → Seq I Circle) := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← map_sub]
  exact quotient_norm_le _

lemma quotient_surj_norm (g : Seq I Circle) :
    ∃ f : Seq I ℝ, quotientHom f = g ∧ ‖f‖ = ‖g‖ := by
  choose x hx hnorm using fun i => circle_exists_representative (g i)
  let f : Seq I ℝ :=
    ⟨⟨x, continuous_of_discreteTopology⟩, by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [(Metric.tendsto_nhds.mp g.zero_at_infty' ε hε)] with i hi
      change dist (g i) 0 < ε at hi
      simpa only [dist_zero_right, hnorm i] using hi⟩
  have hq : quotientHom f = g := by ext i; exact hx i
  refine ⟨f, hq, le_antisymm ?_ ?_⟩
  · exact norm_le_of_apply _ (norm_nonneg _) (fun i => (hnorm i).trans_le (norm_apply_le _ _))
  · rw [← hq]; exact quotient_norm_le _

lemma quotient_open : IsOpenMap (quotientHom : Seq I ℝ → Seq I Circle) := by
  intro s hs
  rw [Metric.isOpen_iff]
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp hs x hx
  refine ⟨ε, hε, ?_⟩
  intro g hg
  obtain ⟨f, hf, hn⟩ := quotient_surj_norm (g - quotientHom x)
  refine ⟨x + f, hsub ?_, ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    rw [Metric.mem_ball, dist_eq_norm] at hg
    exact hn.trans_lt hg
  · rw [map_add, hf, add_sub_cancel]

lemma quotient_kernel_discrete : IsDiscrete ((quotientHom : Seq I ℝ →+ Seq I Circle).ker : Set (Seq I ℝ)) := by
  rw [isDiscrete_iff_forall_mem_exists_isOpen]
  intro x hx
  refine ⟨Metric.ball x 1, Metric.isOpen_ball, Set.Subset.antisymm ?_ ?_⟩
  · rintro y ⟨hy, hk⟩
    rw [Set.mem_singleton_iff]
    have hzero : quotientHom (y - x) = 0 := by
      rw [map_sub, (AddMonoidHom.mem_ker.mp hk), (AddMonoidHom.mem_ker.mp hx), sub_zero]
    apply sub_eq_zero.mp
    ext i
    have hz : (((y - x) i : ℝ) : Circle) = 0 := congrArg (fun f : Seq I Circle => f i) hzero
    obtain ⟨z, hz⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hz
    have hlt : ‖(y - x) i‖ < 1 := (norm_apply_le _ _).trans_lt (by simpa [dist_eq_norm] using hy)
    have hzlt : |z| < 1 := by
      rw [← hz, zsmul_eq_mul, mul_one, Real.norm_eq_abs] at hlt
      exact_mod_cast hlt
    have hh : z = 0 := by rcases abs_lt.mp hzlt with ⟨hl, hu⟩; omega
    simpa [hh] using hz.symm
  · intro y hy
    rw [Set.mem_singleton_iff] at hy
    subst y
    exact ⟨Metric.mem_ball_self zero_lt_one, hx⟩

lemma quotient_cover : IsCoveringMap (quotientHom : Seq I ℝ → Seq I Circle) := by
  have hs : Function.Surjective (quotientHom : Seq I ℝ → Seq I Circle) :=
    fun g => ⟨(quotient_surj_norm g).choose, (quotient_surj_norm g).choose_spec.1⟩
  have hq := quotient_open.isQuotientMap quotient_continuous hs
  exact (hq.isAddQuotientCoveringMap_of_isDiscrete_ker_addMonoidHom
    quotient_kernel_discrete).isCoveringMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem embedding_lifts_to_linear (f : E →+ Seq I Circle) (hf : IsEmbedding f) :
    ∃ L : E →L[ℝ] Seq I ℝ, IsEmbedding L ∧ (quotientHom : Seq I ℝ → Seq I Circle) ∘ L = f := by
  let fc : C(E, Seq I Circle) := ⟨f, hf.continuous⟩
  obtain ⟨F, ⟨hF0, hFq⟩, huni⟩ := (quotient_cover (I := I)).existsUnique_continuousMap_lifts
    fc 0 0 (by simp [fc])
  have eqF (x : E) : quotientHom (F x) = f x := congrFun hFq x
  have hAdd (x y : E) : F (x + y) = F x + F y := by
    let addF : C(E × E, Seq I ℝ) := ⟨fun p => F (p.1 + p.2), by fun_prop⟩
    let Fadd : C(E × E, Seq I ℝ) := ⟨fun p => F p.1 + F p.2, by fun_prop⟩
    let addf : C(E × E, Seq I Circle) := ⟨fun p => fc (p.1 + p.2), by fun_prop⟩
    obtain ⟨Q, -, hQ⟩ := (quotient_cover (I := I)).existsUnique_continuousMap_lifts
      addf (0, 0) 0 (by simp [addf, fc])
    have h1 : addF = Q := hQ _ ⟨by simpa [addF] using hF0,
      funext fun p => eqF (p.1 + p.2)⟩
    have h2 : Fadd = Q := hQ _ ⟨by simp [Fadd, hF0],
      funext fun p => by
        change quotientHom (F p.1 + F p.2) = f (p.1 + p.2)
        rw [map_add, eqF, eqF, map_add]⟩
    exact congrArg (fun h : C(E × E, Seq I ℝ) => h (x, y)) (h1.trans h2.symm)
  let Fa : E →+ Seq I ℝ := ⟨⟨F, hF0⟩, hAdd⟩
  let L : E →L[ℝ] Seq I ℝ := Fa.toRealLinearMap F.continuous
  refine ⟨L, IsEmbedding.of_comp F.continuous quotient_continuous ?_, hFq⟩
  change IsEmbedding ((quotientHom : Seq I ℝ → Seq I Circle) ∘ F)
  rw [hFq]
  exact hf

lemma dyadic_detect (x : ℝ) :
    ∃ k : ℕ, min ‖x‖ (1 / 4) ≤ ‖((x / 2 ^ k : ℝ) : Circle)‖ := by
  by_cases hx : ‖x‖ ≤ 1/4
  · refine ⟨0, ?_⟩
    rw [pow_zero, div_one, min_eq_left hx,
      (AddCircle.norm_coe_eq_abs_iff 1 (by norm_num)).mpr ?_, Real.norm_eq_abs]
    rw [Real.norm_eq_abs] at hx
    norm_num
    linarith
  · have h : ∃ k : ℕ, ‖x‖ / (2 : ℝ) ^ k ≤ 1/2 := by
      obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (2*‖x‖) (show (1 : ℝ) < 2 by norm_num)
      refine ⟨k, (div_le_iff₀ (by positivity)).2 ?_⟩
      linarith
    let k := Nat.find h
    have hk : ‖x‖ / (2 : ℝ) ^ k ≤ 1/2 := Nat.find_spec h
    refine ⟨k, ?_⟩
    rw [min_eq_right (le_of_lt (not_le.mp hx))]
    rw [(AddCircle.norm_coe_eq_abs_iff 1 (by norm_num)).mpr ?_]
    · rw [← Real.norm_eq_abs, norm_div, norm_pow, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
      cases hk0 : k with
      | zero => simpa [hk0] using (le_of_lt (not_le.mp hx))
      | succ j =>
        have hj := Nat.find_min h (show j < Nat.find h by
          change j < k
          rw [hk0]
          exact Nat.lt_succ_self j)
        have ht : 1/2 < ‖x‖ / (2 : ℝ) ^ j := lt_of_not_ge hj
        have he : ‖x‖ / (2 : ℝ) ^ (j + 1) = (‖x‖ / (2 : ℝ) ^ j) / 2 := by
          rw [pow_succ, div_div]
        rw [he]
        linarith
    · rw [← Real.norm_eq_abs, norm_div, norm_pow, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
      simpa using hk


lemma scale_norm_le (s : ℝ) (k : ℕ) : ‖s / 2 ^ k‖ ≤ ‖s‖ := by
  rw [norm_div, norm_pow, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  exact div_le_self (norm_nonneg _) (one_le_pow₀ (by norm_num))

def dyadicHom : Seq ℕ ℝ →+ Seq ℕ Circle where
  toFun f :=
    ⟨⟨fun i => ((f (Nat.pairEquiv.symm i).1 / 2 ^ (Nat.pairEquiv.symm i).2 : ℝ) : Circle),
      continuous_of_discreteTopology⟩, by
      rw [Metric.tendsto_nhds]
      intro ε hε
      rw [Filter.cocompact_eq_cofinite, Filter.eventually_cofinite]
      have hfin : {n : ℕ | ¬ dist (f n) 0 < ε}.Finite := by
        have h := Metric.tendsto_nhds.mp f.zero_at_infty' ε hε
        rwa [Filter.cocompact_eq_cofinite, Filter.eventually_cofinite] at h
      obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (‖f‖ / ε) (show (1:ℝ) < 2 by norm_num)
      have hk' : ∀ j : ℕ, k ≤ j → ‖f‖ / (2:ℝ)^j < ε := by
        intro j hj
        have hh : ‖f‖ / ε < (2:ℝ)^j :=
          hk.trans_le (pow_le_pow_right₀ (by norm_num) hj)
        exact (div_lt_iff₀ (by positivity)).2 (by
          simpa only [mul_comm] using (div_lt_iff₀ hε).1 hh)
      apply ((hfin.prod (Set.finite_Iio k)).preimage
        (Nat.pairEquiv.symm.injective.injOn)).subset
      intro i hi
      change ¬ dist ((f (Nat.pairEquiv.symm i).1 / 2 ^ (Nat.pairEquiv.symm i).2 : ℝ) : Circle) 0 < ε at hi
      rw [dist_zero_right] at hi
      have hi' := not_lt.mp hi
      refine ⟨?_, ?_⟩
      · change ¬ dist (f (Nat.pairEquiv.symm i).1) 0 < ε
        rw [dist_zero_right]
        exact not_lt.mpr (hi'.trans ((coe_circle_norm_le _).trans (scale_norm_le _ _)))
      · change (Nat.pairEquiv.symm i).2 < k
        refine lt_of_not_ge fun hge => hi ((coe_circle_norm_le _).trans_lt ?_)
        rw [norm_div, norm_pow, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
        apply lt_of_le_of_lt (div_le_div_of_nonneg_right (norm_apply_le _ _) (by positivity))
        exact hk' _ hge⟩
  map_zero' := by ext i; simp
  map_add' f g := by
    ext i
    change (((f _ + g _) / _ : ℝ) : Circle) = _ + _
    rw [add_div, AddCircle.coe_add]
    rfl

lemma dyadic_upper (f : Seq ℕ ℝ) : ‖dyadicHom f‖ ≤ ‖f‖ :=
  norm_le_of_apply _ (norm_nonneg _) fun i =>
    (coe_circle_norm_le _).trans ((scale_norm_le (f (Nat.pairEquiv.symm i).1) _).trans (norm_apply_le _ _))

lemma dyadic_lower (f : Seq ℕ ℝ) : min ‖f‖ (1/4) ≤ ‖dyadicHom f‖ := by
  by_contra! h
  have hquarter := h.trans_le (min_le_right _ _)
  have hs : ‖f‖ ≤ ‖dyadicHom f‖ := norm_le_of_apply _ (norm_nonneg _) fun n => by
    obtain ⟨k, hk⟩ := dyadic_detect (f n)
    have hkn : ‖((f n / 2 ^ k : ℝ) : Circle)‖ ≤ ‖dyadicHom f‖ := by
      have ht := norm_apply_le (dyadicHom f) (Nat.pairEquiv (n,k))
      change ‖((f (Nat.pairEquiv.symm (Nat.pairEquiv (n,k))).1 /
        2 ^ (Nat.pairEquiv.symm (Nat.pairEquiv (n,k))).2 : ℝ) : Circle)‖ ≤ _ at ht
      simpa only [Equiv.symm_apply_apply] using ht
    have hl := hk.trans hkn
    exact (min_le_iff.mp hl).resolve_right (not_le.mpr hquarter)
  exact (h.trans_le (min_le_left _ _)).not_ge hs

lemma dyadic_uniformEmbedding : IsUniformEmbedding dyadicHom := by
  rw [Metric.isUniformEmbedding_iff]
  have hdist (x y : Seq ℕ ℝ) : min (dist x y) (1/4) ≤ dist (dyadicHom x) (dyadicHom y) := by
    simp only [dist_eq_norm, ← map_sub]
    exact dyadic_lower _
  refine ⟨?_, ?_, ?_⟩
  · intro x y h
    rw [← dist_eq_zero]
    by_contra! hne
    have hxy : 0 < dist x y := lt_of_le_of_ne dist_nonneg (Ne.symm hne)
    simpa [h] using (lt_of_lt_of_le (lt_min hxy (by norm_num : (0:ℝ) < 1/4)) (hdist x y))
  · apply LipschitzWith.uniformContinuous (K := 1)
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← map_sub]
    exact dyadic_upper _
  · intro δ hδ
    refine ⟨min δ (1/4), lt_min hδ (by norm_num), ?_⟩
    intro x y hxy
    by_contra! h
    have hmin : min δ (1/4) ≤ min (dist x y) (1/4) :=
      le_min ((min_le_left _ _).trans h) (min_le_right _ _)
    exact (not_lt_of_ge (hmin.trans (hdist x y))) hxy

/-- The additive group of a real normed space embeds in the uniformly topologized
null-sequence torus exactly when the space embeds linearly in real null sequences. -/
theorem banach_group_embedding_iff :
    (∃ f : E →+ Seq ℕ Circle, IsEmbedding f) ↔
      ∃ L : E →L[ℝ] Seq ℕ ℝ, IsEmbedding L := by
  constructor
  · rintro ⟨f,hf⟩
    obtain ⟨L,hL,-⟩ := embedding_lifts_to_linear f hf
    exact ⟨L,hL⟩
  · rintro ⟨L,hL⟩
    exact ⟨dyadicHom.comp L.toLinearMap.toAddMonoidHom, dyadic_uniformEmbedding.isEmbedding.comp hL⟩


theorem banach_closed_embedding_iff [CompleteSpace E] :
    (∃ f : E →+ Seq ℕ Circle, IsEmbedding f) ↔
      ∃ L : E →L[ℝ] Seq ℕ ℝ, IsClosedEmbedding L := by
  rw [banach_group_embedding_iff]
  constructor
  · rintro ⟨L, hL⟩
    exact ⟨L, (AddMonoidHom.isUniformEmbedding_of_isEmbedding hL).isClosedEmbedding⟩
  · rintro ⟨L, hL⟩
    exact ⟨L, hL.isEmbedding⟩

section InnerProduct
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma orthogonal_unit_with_zero_coordinates (hE : ¬ FiniteDimensional ℝ H)
    (L : H →L[ℝ] Seq ℕ ℝ) (x : H) (k : ℕ) :
    ∃ y : H, ‖y‖ = 1 ∧ inner ℝ x y = 0 ∧ ∀ j < k, (L y) j = 0 := by
  let evals : H →ₗ[ℝ] (Fin k → ℝ) := LinearMap.pi fun i =>
    { toFun := fun y => (L y) i
      map_add' := by intro _ _; simp
      map_smul' := by intro _ _; simp }
  let joint := ((innerSL ℝ x).toLinearMap).prod evals
  have hN : ¬Function.Injective joint :=
    fun hi => hE (FiniteDimensional.of_injective joint hi)
  obtain ⟨u, v, huv, hn⟩ := Function.not_injective_iff.mp hN
  let z := u - v
  have hz : z ≠ 0 := sub_ne_zero.mpr hn
  have hj : joint z = 0 := by simp [z, huv]
  have hinner : inner ℝ x z = 0 := congrArg Prod.fst hj
  have hzeros (j : Fin k) : (L z) j = 0 :=
    congrArg (fun q : ℝ × (Fin k → ℝ) => q.2 j) hj
  refine ⟨‖z‖⁻¹ • z, ?_, ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀]
    exact norm_ne_zero_iff.mpr hz
  · simp [inner_smul_right, hinner]
  · intro j hj
    have hzero : (L z) j = 0 := hzeros ⟨j,hj⟩
    simp [hzero]

private lemma arbitrarily_large_vectors_mapped_into_ball (hE : ¬ FiniteDimensional ℝ H)
    (L : H →L[ℝ] Seq ℕ ℝ) (m : ℕ) :
    ∃ x : H, ‖x‖ ^ 2 = m ∧ ‖L x‖ ≤ ‖L‖ + 1 := by
  induction m with
  | zero => exact ⟨0, by simp, by simpa using add_nonneg (norm_nonneg L) zero_le_one⟩
  | succ m ih =>
    obtain ⟨x, hx, hLx⟩ := ih
    have ht := Metric.tendsto_nhds.mp (L x).zero_at_infty' 1 zero_lt_one
    rw [Filter.cocompact_eq_cofinite, Nat.cofinite_eq_atTop] at ht
    obtain ⟨k, hk⟩ := eventually_atTop.mp ht
    obtain ⟨y, hy, hinner, hzero⟩ := orthogonal_unit_with_zero_coordinates hE L x k
    refine ⟨x+y, by simp [norm_add_sq_real, hx, hy, hinner], ?_⟩
    apply norm_le_of_apply _ (by positivity)
    intro j
    by_cases hj : j < k
    · simpa [hzero j hj] using (norm_apply_le (L x) j).trans hLx
    · have hxj : ‖(L x) j‖ < 1 := by simpa [dist_zero_right] using hk j (le_of_not_gt hj)
      have hyj : ‖(L y) j‖ ≤ ‖L‖ := (norm_apply_le _ _).trans (L.unit_le_opNorm y hy.le)
      rw [map_add]
      change ‖(L x) j + (L y) j‖ ≤ ‖L‖ + 1
      exact (norm_add_le _ _).trans (by linarith)

theorem no_infinite_dimensional_inner_product_group_embedding
    (hE : ¬ FiniteDimensional ℝ H) : ¬ ∃ f : H →+ Seq ℕ Circle, IsEmbedding f := by
  rw [banach_group_embedding_iff]
  rintro ⟨L, hL⟩
  have ha := AddMonoidHom.isUniformInducing_of_isInducing hL.isInducing
  obtain ⟨ε, hε, hball⟩ := (Metric.isUniformInducing_iff.mp ha).2 1 zero_lt_one
  let c := ε / (‖L‖ + 2)
  have hc : 0 < c := div_pos hε (by positivity)
  obtain ⟨m, hm⟩ := exists_nat_gt ((c⁻¹)^2)
  obtain ⟨x, hx, hLx⟩ := arbitrarily_large_vectors_mapped_into_ball hE L m
  have hb : ‖L (c • x)‖ < ε := by
    rw [L.map_smul, norm_smul, Real.norm_of_nonneg hc.le]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hLx hc.le)
    dsimp [c]
    have hD : 0 < ‖L‖ + 2 := by positivity
    rw [div_mul_eq_mul_div, div_lt_iff₀ hD]
    linarith
  have hsmall := hball (a := c • x) (b := 0) (by simpa using hb)
  have hcsmall : c * ‖x‖ < 1 := by simpa [norm_smul, Real.norm_of_nonneg hc.le] using hsmall
  have hnx : c⁻¹ < ‖x‖ := by
    by_contra! hh
    exact (not_lt.mpr ((sq_le_sq₀ (norm_nonneg _) (inv_nonneg.mpr hc.le)).2 hh)) (hx ▸ hm)
  have hcgt := mul_lt_mul_of_pos_left hnx hc
  rw [mul_inv_cancel₀ hc.ne'] at hcgt
  exact (not_lt_of_ge hcgt.le) hcsmall

theorem real_l2_not_embeddable :
    ¬ ∃ f : lp (fun _ : ℕ => ℝ) 2 →+ Seq ℕ Circle, IsEmbedding f := by
  apply no_infinite_dimensional_inner_product_group_embedding
  intro hfin
  let b : HilbertBasis ℕ ℝ (lp (fun _ : ℕ => ℝ) 2) := default
  have hlt := b.orthonormal.linearIndependent.lt_aleph0_of_finiteDimensional
  simp at hlt

/-- The actual ℓ₂ specialization of the author's published necessary condition
for characterizability, Corollary 1.29, yields its negative instance. The
published implication is an input, with its target stated explicitly. -/
theorem real_l2_not_characterizable_of_corollary_1_29
    (CharacterizableL2 : Prop)
    (published_implication : CharacterizableL2 →
      ∃ f : lp (fun _ : ℕ => ℝ) 2 →+ Seq ℕ Circle, IsEmbedding f) :
    ¬ CharacterizableL2 := by
  exact fun h => real_l2_not_embeddable (published_implication h)

end InnerProduct

end BanachTorus
