import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Bases
import Mathlib.Tactic

/-!
Leiderman–Morris, Axioms 8 (2019), §4.5 Problem 7:
a compact separable subgroup of countable index need not imply membership
in the class generated from compact separable and countable groups.
-/

namespace GeneratedGroup

open Set Filter Topology TopologicalSpace

noncomputable section

def HasCompactNormalQuotient (G : Type*) [Group G] [TopologicalSpace G] : Prop :=
  ∃ N : Subgroup G, N.Normal ∧ IsCompact (N : Set G) ∧ Countable (G ⧸ N)

def HasCompactSeparableSubgroup (G : Type*) [Group G] [TopologicalSpace G] : Prop :=
  ∃ K : Subgroup G, IsCompact (K : Set G) ∧ SeparableSpace K ∧ Countable (G ⧸ K)

theorem compact_generator (G : Type*) [Group G] [TopologicalSpace G] [CompactSpace G] :
    HasCompactNormalQuotient G := by
  refine ⟨⊤, inferInstance, ?_, inferInstance⟩
  simpa using (isCompact_univ : IsCompact (univ : Set G))

theorem countable_generator (G : Type*) [Group G] [TopologicalSpace G] [Countable G] :
    HasCompactNormalQuotient G :=
  ⟨⊥, inferInstance, by simp,
    Function.Surjective.countable QuotientGroup.mk_surjective⟩

theorem product_closure {G H : Type*} [Group G] [Group H] [TopologicalSpace G]
    [TopologicalSpace H] (hG : HasCompactNormalQuotient G) (hH : HasCompactNormalQuotient H) :
    HasCompactNormalQuotient (G × H) := by
  obtain ⟨N, hN, hcN, hqN⟩ := hG
  obtain ⟨M, hM, hcM, hqM⟩ := hH
  let : N.Normal := hN
  let : M.Normal := hM
  let : Countable (G ⧸ N) := hqN
  let : Countable (H ⧸ M) := hqM
  refine ⟨N.prod M, inferInstance, hcN.prod hcM, ?_⟩
  let f : G × H →* (G ⧸ N) × (H ⧸ M) :=
    (QuotientGroup.mk' N).prodMap (QuotientGroup.mk' M)
  have hker : f.ker = N.prod M := by
    ext x
    simp [f, MonoidHom.mem_ker, Prod.ext_iff, QuotientGroup.eq_one_iff, Subgroup.mem_prod]
  rw [← hker]
  exact (QuotientGroup.quotientKerEquivRange f).injective.countable

theorem subgroup_closure {G : Type*} [Group G] [TopologicalSpace G] [T2Space G]
    (L : Subgroup G) (hL : IsClosed (L : Set G)) (hG : HasCompactNormalQuotient G) :
    HasCompactNormalQuotient L := by
  obtain ⟨N, hN, hcN, hqN⟩ := hG
  let : N.Normal := hN
  let : Countable (G ⧸ N) := hqN
  refine ⟨N.subgroupOf L, inferInstance, ?_, ?_⟩
  · apply (Topology.IsEmbedding.subtypeVal).isCompact_iff.mpr
    have heq : Subtype.val '' (N.subgroupOf L : Set L) = (N : Set G) ∩ (L : Set G) := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨hy, y.property⟩
      · rintro ⟨hxN, hxL⟩
        exact ⟨⟨x, hxL⟩, hxN, rfl⟩
    rw [heq]
    exact hcN.inter_right hL
  · let f : L ⧸ N.subgroupOf L →* G ⧸ N :=
      QuotientGroup.map (N.subgroupOf L) N L.subtype (fun _ hx => hx)
    apply Function.Injective.countable (f := f)
    intro x y hxy
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y
    apply QuotientGroup.eq.mpr
    exact (QuotientGroup.eq (s := N)).mp hxy

theorem image_closure {G H : Type*} [Group G] [Group H] [TopologicalSpace G]
    [TopologicalSpace H] (f : G →* H) (hf : Continuous f) (hs : Function.Surjective f)
    (hG : HasCompactNormalQuotient G) : HasCompactNormalQuotient H := by
  obtain ⟨N, hN, hcN, hqN⟩ := hG
  let : N.Normal := hN
  let : (N.map f).Normal := hN.map f hs
  let : Countable (G ⧸ N) := hqN
  refine ⟨N.map f, inferInstance, hcN.image hf, ?_⟩
  let F := QuotientGroup.map N (N.map f) f (fun x hx => ⟨x, hx, rfl⟩)
  apply Function.Surjective.countable (f := F)
  intro y
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y
  obtain ⟨x, rfl⟩ := hs y
  exact ⟨QuotientGroup.mk x, rfl⟩

universe u

/-- Membership in the smallest class closed under the three operations in Proposition 2.4. -/
inductive InGeneratedClass : (G : Type u) → [Group G] → [TopologicalSpace G] → Prop
  | compact (G : Type u) [Group G] [TopologicalSpace G] [CompactSpace G] [SeparableSpace G] :
      InGeneratedClass G
  | countable (G : Type u) [Group G] [TopologicalSpace G] [Countable G] :
      InGeneratedClass G
  | prod {G H : Type u} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H] :
      InGeneratedClass G → InGeneratedClass H → InGeneratedClass (G × H)
  | subgroup {G : Type u} [Group G] [TopologicalSpace G] [T2Space G]
      (H : Subgroup G) (hH : IsClosed (H : Set G)) :
      InGeneratedClass G → InGeneratedClass H
  | image {G H : Type u} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
      (f : G →* H) (hf : Continuous f) (hs : Function.Surjective f) :
      InGeneratedClass G → InGeneratedClass H

theorem generated_invariant {G : Type u} [Group G] [TopologicalSpace G]
    (h : InGeneratedClass G) : HasCompactNormalQuotient G := by
  induction h
  case compact => exact compact_generator _
  case countable => exact countable_generator _
  case prod hG hH ihG ihH => exact product_closure ihG ihH
  case subgroup H hH hG ih => exact subgroup_closure H hH ih
  case image f hf hs hG ih => exact image_closure f hf hs ih

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

abbrev Q₂ := ℚ_[2]
abbrev Z₂ := ℤ_[2]
abbrev Translation := Multiplicative Q₂
abbrev Exponent := Multiplicative ℤ

noncomputable def act : Exponent →* MulAut Translation where
  toFun n := {
    toFun := fun x => Multiplicative.ofAdd ((2 : Q₂) ^ n.toAdd * x.toAdd)
    invFun := fun x => Multiplicative.ofAdd ((2 : Q₂) ^ (-n.toAdd) * x.toAdd)
    left_inv := by
      intro x
      change (2 : Q₂) ^ (-n.toAdd) * ((2 : Q₂) ^ n.toAdd * x.toAdd) = x.toAdd
      rw [← mul_assoc, ← zpow_add₀ (by norm_num : (2 : Q₂) ≠ 0)]
      simp
    right_inv := by
      intro x
      change (2 : Q₂) ^ n.toAdd * ((2 : Q₂) ^ (-n.toAdd) * x.toAdd) = x.toAdd
      rw [← mul_assoc, ← zpow_add₀ (by norm_num : (2 : Q₂) ≠ 0)]
      simp
    map_mul' := by
      intro x y
      change (2 : Q₂) ^ n.toAdd * (x.toAdd + y.toAdd) = (2 : Q₂) ^ n.toAdd * x.toAdd + (2 : Q₂) ^ n.toAdd * y.toAdd
      exact mul_add ..
  }
  map_one' := by
    ext x
    change (2 : Q₂) ^ (0 : ℤ) * x.toAdd = x.toAdd
    simp
  map_mul' := by
    intro n m
    ext x
    change (2 : Q₂) ^ (n.toAdd + m.toAdd) * x.toAdd = (2 : Q₂) ^ n.toAdd * ((2 : Q₂) ^ m.toAdd * x.toAdd)
    rw [zpow_add₀ (by norm_num : (2 : Q₂) ≠ 0), mul_assoc]

abbrev Affine := Translation ⋊[act] Exponent

instance : TopologicalSpace Affine :=
  TopologicalSpace.induced SemidirectProduct.equivProd inferInstance

noncomputable def prodHomeo : Affine ≃ₜ Translation × Exponent :=
  { SemidirectProduct.equivProd with
    continuous_toFun := continuous_induced_dom
    continuous_invFun := continuous_induced_rng.mpr continuous_id }

theorem continuous_left : Continuous (@SemidirectProduct.left _ _ _ _ act) :=
  continuous_fst.comp prodHomeo.continuous

theorem continuous_left_toAdd : Continuous (fun g : Affine => g.left.toAdd) := continuous_left

theorem continuous_right : Continuous (@SemidirectProduct.right _ _ _ _ act) :=
  continuous_snd.comp prodHomeo.continuous

instance : T2Space Affine := prodHomeo.isEmbedding.t2Space
instance : SecondCountableTopology Affine := prodHomeo.secondCountableTopology

theorem continuous_scale : Continuous (fun n : Exponent => (2 : Q₂) ^ n.toAdd) :=
  continuous_of_discreteTopology

instance : IsTopologicalGroup Affine where
  continuous_mul := by
    apply continuous_induced_rng.mpr
    change Continuous (fun p : Affine × Affine =>
      (Multiplicative.ofAdd (p.1.left.toAdd +
          (2 : Q₂) ^ p.1.right.toAdd * p.2.left.toAdd),
        p.1.right * p.2.right))
    exact ((continuous_left_toAdd.comp continuous_fst).add
      ((continuous_scale.comp (continuous_right.comp continuous_fst)).mul
        (continuous_left_toAdd.comp continuous_snd))).prodMk
      ((continuous_right.comp continuous_fst).mul (continuous_right.comp continuous_snd))
  continuous_inv := by
    apply continuous_induced_rng.mpr
    change Continuous (fun p : Affine =>
      (Multiplicative.ofAdd ((2 : Q₂) ^ (-p.right.toAdd) * (-p.left.toAdd)), p.right⁻¹))
    exact ((continuous_scale.comp continuous_right.inv).mul continuous_left_toAdd.neg).prodMk
      continuous_right.inv

def intEmbedding : Multiplicative Z₂ →* Affine where
  toFun x := ⟨Multiplicative.ofAdd (x.toAdd : Q₂), 1⟩
  map_one' := rfl
  map_mul' x y := by
    ext
    · change ((x.toAdd + y.toAdd : Z₂) : Q₂) =
        ((x.toAdd : Z₂) : Q₂) + (2 : Q₂) ^ (0 : ℤ) * ((y.toAdd : Z₂) : Q₂)
      simp [PadicInt.coe_add]
    · rfl

theorem continuous_embedding : Continuous intEmbedding :=
  continuous_induced_rng.mpr (continuous_subtype_val.prodMk continuous_const)

def unitSubgroup : Subgroup Affine := intEmbedding.range

theorem isOpen_unitSubgroup : IsOpen (unitSubgroup : Set Affine) := by
  have heq : (unitSubgroup : Set Affine) =
      SemidirectProduct.equivProd ⁻¹' (Set.range (fun x : Z₂ => Multiplicative.ofAdd (x : Q₂)) ×ˢ ({1} : Set Exponent)) := by
    ext x
    change (∃ y : Multiplicative Z₂, intEmbedding y = x) ↔ _
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨⟨y, rfl⟩, rfl⟩
    · rintro ⟨⟨y, hy⟩, hz⟩
      exact ⟨Multiplicative.ofAdd y, SemidirectProduct.ext hy hz.symm⟩
  rw [heq]
  exact (PadicInt.isOpenEmbedding_coe.isOpen_range.prod (isOpen_discrete _)).preimage
    prodHomeo.continuous

theorem affine_compact_separable : HasCompactSeparableSubgroup Affine := by
  refine ⟨unitSubgroup, ?_, ?_, ?_⟩
  · exact isCompact_range continuous_embedding
  · let f : Multiplicative Z₂ → unitSubgroup := fun x => ⟨intEmbedding x, ⟨x, rfl⟩⟩
    have hf : Continuous f := continuous_embedding.subtype_mk _
    have hs : Function.Surjective f := by
      intro x
      obtain ⟨y, hy⟩ := x.property
      exact ⟨y, Subtype.ext hy⟩
    exact hs.denseRange.separableSpace hf
  · let : DiscreteTopology (Affine ⧸ unitSubgroup) :=
      discreteTopology_iff_isOpen_singleton.mpr (fun q => by
        obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
        have h : ({(QuotientGroup.mk x : Affine ⧸ unitSubgroup)} :
            Set (Affine ⧸ unitSubgroup)) =
            QuotientGroup.mk '' ((fun y : Affine => x * y) '' (unitSubgroup : Set Affine)) := by
          ext q
          constructor
          · intro hq
            simp only [mem_singleton_iff] at hq
            subst q
            exact ⟨x, ⟨1, unitSubgroup.one_mem, mul_one x⟩, rfl⟩
          · rintro ⟨z, ⟨y, hy, rfl⟩, rfl⟩
            exact (QuotientGroup.eq.mpr (by simpa using hy)).symm
        rw [h]
        exact QuotientGroup.isOpenMap_coe _ ((isOpenMap_mul_left x) _ isOpen_unitSubgroup))
    exact separableSpace_iff_countable.mp inferInstance

theorem norm_two : ‖(2 : Q₂)‖ = (2 : ℝ)⁻¹ := by
  exact Padic.norm_p (p := 2)

theorem padic_uncountable : ¬ Countable Q₂ := by
  intro hc
  let : Countable Q₂ := hc
  have hUnion : ⋃ x : Q₂, ({x} : Set Q₂) = univ := by
    ext x; simp
  have hd : Dense (⋃ x : Q₂, interior ({x} : Set Q₂)) :=
    dense_iUnion_interior_of_closed (fun _ => isClosed_singleton) hUnion
  have hEmpty (x : Q₂) : interior ({x} : Set Q₂) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro y hy
    have hxy : y = x := mem_singleton_iff.mp (interior_subset hy)
    subst y
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hy)
    have hp : Tendsto (fun n : ℕ => (2 : Q₂) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by rw [norm_two]; norm_num)
    obtain ⟨n, hn⟩ := Metric.tendsto_atTop.mp hp ε hε
    have hmem : x + (2 : Q₂) ^ n ∈ Metric.ball x ε := by
      rw [Metric.mem_ball, dist_eq_norm_sub]
      simpa [dist_eq_norm] using hn n le_rfl
    have heq := mem_singleton_iff.mp (hsub hmem)
    have hp0 : (2 : Q₂) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
    exact hp0 (by linear_combination heq)
  have hz := hd (0 : Q₂)
  simp [hEmpty] at hz

theorem affine_uncountable : ¬ Countable Affine := by
  intro h
  let : Countable Affine := h
  exact padic_uncountable (Function.Injective.countable
    (f := fun x : Q₂ => (⟨Multiplicative.ofAdd x, 1⟩ : Affine))
    (fun _ _ hxy => congrArg (fun g : Affine => g.left.toAdd) hxy))

theorem normal_right_one (N : Subgroup Affine) (hc : IsCompact (N : Set Affine))
    {g : Affine} (hg : g ∈ N) : g.right = 1 := by
  let f (x : Affine) : ℝ := |(x.right.toAdd : ℝ)|
  have hf : Continuous f :=
    (continuous_of_discreteTopology (f := fun n : Exponent => |(n.toAdd : ℝ)|)).comp continuous_right
  obtain ⟨C, hC⟩ := hc.bddAbove_image hf.continuousOn
  by_contra hne
  have hne0 : g.right.toAdd ≠ 0 := hne
  have hpos : 0 < |(g.right.toAdd : ℝ)| := abs_pos.mpr (by exact_mod_cast hne0)
  obtain ⟨n, hn⟩ := exists_nat_gt (C / |(g.right.toAdd : ℝ)|)
  have hbound : f (g ^ n) ≤ C := hC ⟨g ^ n, N.pow_mem hg n, rfl⟩
  have heq : f (g ^ n) = (n : ℝ) * |(g.right.toAdd : ℝ)| := by
    change |((SemidirectProduct.rightHom (g ^ n)).toAdd : ℝ)| = _
    rw [map_pow]
    change |((n • g.right.toAdd : ℤ) : ℝ)| = _
    simp [abs_mul]
  rw [heq] at hbound
  exact (not_lt_of_ge hbound) ((div_lt_iff₀ hpos).mp hn)

theorem affine_compact_normal_trivial (N : Subgroup Affine) [N.Normal]
    (hc : IsCompact (N : Set Affine)) : N = ⊥ := by
  apply bot_unique
  intro g hg
  have hgR := normal_right_one N hc hg
  have hgform : g = SemidirectProduct.inl g.left := SemidirectProduct.ext rfl hgR
  let f (x : Affine) : ℝ := ‖x.left.toAdd‖
  have hf : Continuous f := continuous_left_toAdd.norm
  obtain ⟨C, hC⟩ := hc.bddAbove_image hf.continuousOn
  have hgL : g.left.toAdd = 0 := by
    by_contra hne
    have hpos : 0 < ‖g.left.toAdd‖ := norm_pos_iff.mpr hne
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (C / ‖g.left.toAdd‖) (by norm_num : (1 : ℝ) < 2)
    let j : Exponent := Multiplicative.ofAdd (-(n : ℤ))
    have hic : (SemidirectProduct.inl (act j g.left) : Affine) ∈ N := by
      rw [SemidirectProduct.inl_aut, ← hgform]
      simpa only [map_inv] using Subgroup.Normal.conj_mem (H := N) _ hg (SemidirectProduct.inr j)
    have hbound : f (SemidirectProduct.inl (act j g.left)) ≤ C := hC ⟨_, hic, rfl⟩
    have hvalue : f (SemidirectProduct.inl (act j g.left)) = (2 : ℝ)^n * ‖g.left.toAdd‖ := by
      change ‖(2 : Q₂) ^ (-(n : ℤ)) * g.left.toAdd‖ = _
      rw [norm_mul, norm_zpow, norm_two, inv_zpow, zpow_neg, inv_inv, zpow_natCast]
    rw [hvalue] at hbound
    exact (not_lt_of_ge hbound) ((div_lt_iff₀ hpos).mp hn)
  exact Subgroup.mem_bot.mpr (SemidirectProduct.ext hgL hgR)

theorem affine_refutes_compact_normal : ¬ HasCompactNormalQuotient Affine := by
  rintro ⟨N, hN, hc, hq⟩
  let : N.Normal := hN
  have heq := affine_compact_normal_trivial N hc
  subst N
  let : Countable (Affine ⧸ (⊥ : Subgroup Affine)) := hq
  exact affine_uncountable (QuotientGroup.quotientBot (G := Affine)).surjective.countable

/-- The compact-subgroup criterion in Problem 7 does not imply membership. -/
theorem leiderman_morris_problem_7 :
    HasCompactSeparableSubgroup Affine ∧ ¬ InGeneratedClass Affine :=
  ⟨affine_compact_separable,
    fun h => affine_refutes_compact_normal (generated_invariant h)⟩

#print axioms leiderman_morris_problem_7

end

end GeneratedGroup
