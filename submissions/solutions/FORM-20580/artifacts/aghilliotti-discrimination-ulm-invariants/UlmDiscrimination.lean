import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.Algebra.Module.ZMod
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.DFinsupp.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic

namespace UlmDiscrimination

def Discriminating (A : Type*) [AddCommGroup A] : Prop :=
  ∀ F : Finset (A × A), (∀ x ∈ F, x ≠ 0) →
    ∃ f : A × A →+ A, ∀ x ∈ F, f x ≠ 0

/-- The finite obstruction provided by a scalar endomorphism orbit at the prime 2. -/
theorem not_discriminating_of_scalar_two {A : Type*} [AddCommGroup A] (h : A)
    (hne : h ≠ 0) (htwo : h + h = 0)
    (hscalar : ∀ f : A →+ A, f h = 0 ∨ f h = h) :
    ¬ Discriminating A := by
  classical
  intro discr
  let F : Finset (A × A) := {(h, 0), (0, h), (h, h)}
  obtain ⟨f, hf⟩ := discr F (by
    intro x hx
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> simp [hne])
  have left : f (h, 0) = h := by
    rcases hscalar (f.comp (AddMonoidHom.inl A A)) with hzero | hsame
    · exact False.elim (hf (h, 0) (by simp [F]) hzero)
    · exact hsame
  have right : f (0, h) = h := by
    rcases hscalar (f.comp (AddMonoidHom.inr A A)) with hzero | hsame
    · exact False.elim (hf (0, h) (by simp [F]) hzero)
    · exact hsame
  apply hf (h, h) (by simp [F])
  calc
    f (h, h) = f ((h, 0) + (0, h)) := by simp
    _ = 0 := by rw [map_add, left, right, htwo]

/-- The first Ulm subgroup at the prime 2, as actual divisibility by every finite power. -/
def firstUlm {A : Type*} [AddCommGroup A] (x : A) : Prop :=
  ∀ n : ℕ, ∃ y : A, (2 ^ n : ℕ) • y = x

theorem firstUlm_map {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) {x : A} (hx : firstUlm x) : firstUlm (f x) := by
  intro n
  obtain ⟨y, hy⟩ := hx n
  exact ⟨f y, by rw [← map_nsmul, hy]⟩

theorem padded_nondiscriminating {B C : Type*} [AddCommGroup B] [AddCommGroup C]
    (h : B) (hne : h ≠ 0) (htwo : h + h = 0) (hUlm : firstUlm h)
    (hscalar : ∀ f : B →+ B, f h = 0 ∨ f h = h)
    (hC : ∀ c : C, firstUlm c → c = 0) : ¬ Discriminating (B × C) := by
  apply not_discriminating_of_scalar_two (h, 0)
  · simpa using hne
  · simpa using htwo
  · intro f
    have hproj : (f (h, 0)).2 = 0 :=
      hC _ (firstUlm_map ((AddMonoidHom.snd B C).comp (f.comp (AddMonoidHom.inl B C))) hUlm)
    rcases hscalar ((AddMonoidHom.fst B C).comp (f.comp (AddMonoidHom.inl B C))) with hz | hh
    · exact Or.inl (Prod.ext hz hproj)
    · exact Or.inr (Prod.ext hh hproj)

private def evenEmbedding : ℕ ↪ ℕ where
  toFun n := 2 * n
  inj' := by intro a b h; change 2 * a = 2 * b at h; omega

private def oddEmbedding : ℕ ↪ ℕ where
  toFun n := 2 * n + 1
  inj' := by intro a b h; change 2 * a + 1 = 2 * b + 1 at h; omega

private noncomputable def reslot {A : Type*} [AddCommGroup A] (e : ℕ ↪ ℕ) :
    (ℕ →₀ A) →+ (ℕ →₀ A) where
  toFun := Finsupp.embDomain e
  map_zero' := Finsupp.embDomain_zero e
  map_add' := Finsupp.embDomain_add e

theorem countable_sum_discriminating (A : Type*) [AddCommGroup A] :
    Discriminating (ℕ →₀ A) := by
  intro F hF
  let f := (reslot evenEmbedding).comp (AddMonoidHom.fst (ℕ →₀ A) (ℕ →₀ A)) +
    (reslot oddEmbedding).comp (AddMonoidHom.snd (ℕ →₀ A) (ℕ →₀ A))
  refine ⟨f, ?_⟩
  intro x hx hzero
  apply hF x hx
  apply Prod.ext
  · ext i
    have hodd : evenEmbedding i ∉ Set.range oddEmbedding := by
      rintro ⟨j, h⟩
      change 2 * j + 1 = 2 * i at h
      omega
    have hi := congrArg (fun y : ℕ →₀ A => y (evenEmbedding i)) hzero
    change (Finsupp.embDomain evenEmbedding x.1 +
      Finsupp.embDomain oddEmbedding x.2) (evenEmbedding i) = 0 at hi
    simpa only [Finsupp.add_apply, Finsupp.embDomain_apply_self,
      Finsupp.embDomain_of_notMem_range oddEmbedding x.2 _ hodd, add_zero, Prod.fst_zero, Finsupp.zero_apply] using hi
  · ext i
    have heven : oddEmbedding i ∉ Set.range evenEmbedding := by
      rintro ⟨j, h⟩
      change 2 * j = 2 * i + 1 at h
      omega
    have hi := congrArg (fun y : ℕ →₀ A => y (oddEmbedding i)) hzero
    change (Finsupp.embDomain evenEmbedding x.1 +
      Finsupp.embDomain oddEmbedding x.2) (oddEmbedding i) = 0 at hi
    simpa only [Finsupp.add_apply, Finsupp.embDomain_apply_self,
      Finsupp.embDomain_of_notMem_range evenEmbedding x.1 _ heven, zero_add, Prod.snd_zero, Finsupp.zero_apply] using hi

/-- The actual countable cyclic padding, with a copy for each pair of indices. -/
abbrev Padding := Π₀ i : ℕ × ℕ, ZMod (2 ^ (i.1 + 1))

theorem padding_no_infinite_height (x : Padding) (hx : firstUlm x) : x = 0 := by
  classical
  ext i
  obtain ⟨y, hy⟩ := hx (i.1 + 1)
  have hi := congrArg (fun z : Padding => z i) hy
  rw [DFinsupp.nsmul_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul] at hi
  rw [← hi]
  rfl

theorem scalar_host_pair {B : Type*} [AddCommGroup B]
    (h : B) (hne : h ≠ 0) (htwo : h + h = 0) (hUlm : firstUlm h)
    (hscalar : ∀ f : B →+ B, f h = 0 ∨ f h = h) :
    ¬ Discriminating (B × Padding) ∧ Discriminating (ℕ →₀ (B × Padding)) :=
  ⟨padded_nondiscriminating h hne htwo hUlm hscalar padding_no_infinite_height,
    countable_sum_discriminating (B × Padding)⟩

/-- First Ulm membership is computed coordinatewise in a finite-support sum. -/
theorem firstUlm_finsupp_iff {I A : Type*} [AddCommGroup A] (x : I →₀ A) :
    firstUlm x ↔ ∀ i, firstUlm (x i) := by
  classical
  constructor
  · intro hx i n
    obtain ⟨y, hy⟩ := hx n
    exact ⟨y i, by simpa only [Finsupp.nsmul_apply] using congrArg (fun z : I →₀ A => z i) hy⟩
  · intro hx n
    choose y hy using fun i => hx i n
    refine ⟨Finsupp.onFinset x.support (fun i => if i ∈ x.support then y i else 0) ?_, ?_⟩
    · intro i hi
      by_contra hnot
      exact hi (ite_eq_right hnot)
    · ext i
      rw [Finsupp.nsmul_apply, Finsupp.onFinset_apply]
      by_cases hi : i ∈ x.support
      · rw [ite_eq_left hi, hy]
      · rw [ite_eq_right hi, nsmul_zero]
        exact (Finsupp.notMem_support_iff.mp hi).symm

open Cardinal in
theorem repeated_infinite_rank {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    (h : ℵ₀ ≤ Module.rank K V) :
    Module.rank K (ℕ →₀ V) = Module.rank K V := by
  rw [rank_finsupp]
  simpa using Cardinal.aleph0_mul_eq h

#print axioms scalar_host_pair
#print axioms firstUlm_finsupp_iff
#print axioms repeated_infinite_rank

#print axioms padded_nondiscriminating
#print axioms countable_sum_discriminating


/-- Divisibility by the finite powers of 2, or by all of them at the limit stage. -/
def powerSubgroup (A : Type*) [AddCommGroup A] (k : ℕ) : AddSubgroup A :=
  (DistribSMul.toAddMonoidHom A (2 ^ k : ℕ)).range

def omegaSubgroup (A : Type*) [AddCommGroup A] : AddSubgroup A :=
  ⨅ k, powerSubgroup A k

def socleLayer (A : Type*) [AddCommGroup A] (k : WithTop ℕ) : AddSubgroup A :=
  (if k = ⊤ then omegaSubgroup A else powerSubgroup A (WithTop.untopD 0 k)) ⊓
    (DistribSMul.toAddMonoidHom A (2 : ℕ)).ker

theorem mem_powerSubgroup (A : Type*) [AddCommGroup A] (k : ℕ) (x : A) :
    x ∈ powerSubgroup A k ↔ ∃ y : A, (2 ^ k : ℕ) • y = x := Iff.rfl

theorem mem_omegaSubgroup (A : Type*) [AddCommGroup A] (x : A) :
    x ∈ omegaSubgroup A ↔ firstUlm x := by
  simp [omegaSubgroup, firstUlm, mem_powerSubgroup]

theorem powers_descend (A : Type*) [AddCommGroup A] (k : ℕ) :
    powerSubgroup A (k+1) ≤ powerSubgroup A k := by
  rintro x ⟨y, rfl⟩
  exact ⟨2 • y, by change (2 ^ k : ℕ) • (2 : ℕ) • y = (2 ^ (k+1) : ℕ) • y; rw [← mul_nsmul, pow_succ, Nat.mul_comm]⟩

def nextLayer (A : Type*) [AddCommGroup A] (k : WithTop ℕ) : AddSubgroup A :=
  if k = ⊤ then ⊥ else socleLayer A (((WithTop.untopD 0 k) + 1 : ℕ) : WithTop ℕ)

theorem mem_socleLayer_nat (A : Type*) [AddCommGroup A] (k : ℕ) (x : A) :
    x ∈ socleLayer A k ↔ (∃ y : A, (2 ^ k : ℕ) • y = x) ∧ (2 : ℕ) • x = 0 := by
  have hcoe : WithTop.untopD 0 (↑k : WithTop ℕ) = k := rfl
  simp [socleLayer, hcoe, mem_powerSubgroup, AddMonoidHom.mem_ker]

theorem mem_socleLayer_omega (A : Type*) [AddCommGroup A] (x : A) :
    x ∈ socleLayer A ⊤ ↔ firstUlm x ∧ (2 : ℕ) • x = 0 := by
  simp [socleLayer, mem_omegaSubgroup, AddMonoidHom.mem_ker]

instance socleLayerModule (A : Type*) [AddCommGroup A] (k : WithTop ℕ) :
    Module (ZMod 2) (socleLayer A k) :=
  AddCommGroup.zmodModule (fun x => Subtype.ext x.property.2)

def nextSubmodule (A : Type*) [AddCommGroup A] (k : WithTop ℕ) :
    Submodule (ZMod 2) (socleLayer A k) :=
  AddSubgroup.toZModSubmodule 2 ((nextLayer A k).comap (socleLayer A k).subtype)

abbrev UlmQuotient (A : Type*) [AddCommGroup A] (k : WithTop ℕ) :=
  socleLayer A k ⧸ nextSubmodule A k

open Cardinal in
noncomputable def inv2 (A : Type*) [AddCommGroup A] (k : WithTop ℕ) : Cardinal :=
  Module.rank (ZMod 2) (UlmQuotient A k)


theorem root_finsupp_iff {I A : Type*} [AddCommGroup A] (r : ℕ) (x : I →₀ A) :
    (∃ y : I →₀ A, r • y = x) ↔ ∀ i, ∃ y : A, r • y = x i := by
  classical
  constructor
  · rintro ⟨y, rfl⟩ i
    exact ⟨y i, by rw [Finsupp.nsmul_apply]⟩
  · intro hx
    choose y hy using hx
    refine ⟨Finsupp.onFinset x.support (fun i => if i ∈ x.support then y i else 0) ?_, ?_⟩
    · intro i hi
      by_contra hnot
      exact hi (ite_eq_right hnot)
    · ext i
      rw [Finsupp.nsmul_apply, Finsupp.onFinset_apply]
      by_cases hi : i ∈ x.support
      · rw [ite_eq_left hi, hy]
      · rw [ite_eq_right hi, nsmul_zero]
        exact (Finsupp.notMem_support_iff.mp hi).symm

theorem socle_finsupp_iff {I A : Type*} [AddCommGroup A] (k : WithTop ℕ)
    (x : I →₀ A) : x ∈ socleLayer (I →₀ A) k ↔ ∀ i, x i ∈ socleLayer A k := by
  cases k using WithTop.recTopCoe with
  | top =>
    simp_rw [mem_socleLayer_omega, firstUlm_finsupp_iff, Finsupp.ext_iff,
      Finsupp.nsmul_apply, Finsupp.zero_apply]
    exact ⟨fun h i => ⟨h.1 i,h.2 i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩
  | coe k =>
    change (x ∈ socleLayer (I →₀ A) (↑k : WithTop ℕ)) ↔
      ∀ i, x i ∈ socleLayer A (↑k : WithTop ℕ)
    simp only [mem_socleLayer_nat]
    rw [root_finsupp_iff]
    simp only [Finsupp.ext_iff, Finsupp.nsmul_apply, Finsupp.zero_apply]
    exact ⟨fun h i => ⟨h.1 i,h.2 i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩

theorem next_finsupp_iff {I A : Type*} [AddCommGroup A] (k : WithTop ℕ)
    (x : I →₀ A) : x ∈ nextLayer (I →₀ A) k ↔ ∀ i, x i ∈ nextLayer A k := by
  by_cases h : k = ⊤
  · simpa [nextLayer, h] using Finsupp.ext_iff (f := x) (g := 0)
  · simp only [nextLayer, ite_eq_right h, socle_finsupp_iff]

noncomputable def socleFinsupp {I A : Type*} [AddCommGroup A] (k : WithTop ℕ)
    (x : socleLayer (I →₀ A) k) : I →₀ socleLayer A k :=
  Finsupp.onFinset x.val.support
    (fun i => ⟨x.val i, (socle_finsupp_iff k x.val).mp x.prop i⟩)
    (fun _ hi => Finsupp.mem_support_iff.mpr (fun hz => hi (Subtype.ext hz)))

noncomputable def socleFinsuppAdd {I A : Type*} [AddCommGroup A] (k : WithTop ℕ) :
    socleLayer (I →₀ A) k →+ (I →₀ socleLayer A k) where
  toFun := socleFinsupp k
  map_zero' := by ext i; simp [socleFinsupp]
  map_add' x y := by ext i; simp [socleFinsupp]

theorem socleFinsupp_surjective {I A : Type*} [AddCommGroup A] (k : WithTop ℕ) :
    Function.Surjective (socleFinsuppAdd (I := I) (A := A) k) := by
  intro x
  let y : I →₀ A := Finsupp.mapRange (socleLayer A k).subtype (by simp) x
  have hy : y ∈ socleLayer (I →₀ A) k := by
    rw [socle_finsupp_iff]
    intro i
    exact (x i).property
  refine ⟨⟨y,hy⟩, ?_⟩
  ext i
  simp [socleFinsuppAdd, socleFinsupp, y]


noncomputable def ulmFinsuppMap {I A : Type*} [AddCommGroup A] (k : WithTop ℕ) :
    socleLayer (I →₀ A) k →ₗ[ZMod 2] (I →₀ UlmQuotient A k) :=
  (Finsupp.mapRange.linearMap (nextSubmodule A k).mkQ).comp
    ((socleFinsuppAdd k).toZModLinearMap 2)

theorem ulmFinsuppMap_surjective {I A : Type*} [AddCommGroup A] (k : WithTop ℕ) :
    Function.Surjective (ulmFinsuppMap (I := I) (A := A) k) :=
  (Finsupp.mapRange_surjective _ (map_zero (nextSubmodule A k).mkQ)
    (nextSubmodule A k).mkQ_surjective).comp (socleFinsupp_surjective k)

theorem ulmFinsuppMap_ker {I A : Type*} [AddCommGroup A] (k : WithTop ℕ) :
    LinearMap.ker (ulmFinsuppMap (I := I) (A := A) k) = nextSubmodule (I →₀ A) k := by
  ext x
  rw [LinearMap.mem_ker, Finsupp.ext_iff]
  change (∀ i, (nextSubmodule A k).mkQ ((socleFinsupp k x) i) = 0) ↔
    x.val ∈ nextLayer (I →₀ A) k
  change ((∀ i, (Submodule.Quotient.mk ((socleFinsupp k x) i) : UlmQuotient A k) = 0) ↔ _)
  simp_rw [Submodule.Quotient.mk_eq_zero]
  exact (next_finsupp_iff k x.val).symm

set_option maxHeartbeats 800000 in
noncomputable def ulmFinsuppEquiv {I A : Type*} [AddCommGroup A] (k : WithTop ℕ) :
    UlmQuotient (I →₀ A) k ≃ₗ[ZMod 2] (I →₀ UlmQuotient A k) :=
  let f := ulmFinsuppMap (I := I) (A := A) k
  (Submodule.quotEquivOfEq (nextSubmodule (I →₀ A) k) f.ker
      (ulmFinsuppMap_ker (I := I) (A := A) k).symm).trans
    (f.quotKerEquivOfSurjective (ulmFinsuppMap_surjective (I := I) (A := A) k))

open Cardinal in
theorem repeated_ulm_invariant {A : Type*} [AddCommGroup A] (k : WithTop ℕ)
    (h : ℵ₀ ≤ inv2 A k) : inv2 (ℕ →₀ A) k = inv2 A k := by
  unfold inv2
  rw [(ulmFinsuppEquiv (I := ℕ) (A := A) k).rank_eq]
  exact repeated_infinite_rank h


theorem mem_nextLayer_nat (A : Type*) [AddCommGroup A] (k : ℕ) (x : A) :
    x ∈ nextLayer A k ↔ x ∈ socleLayer A (↑(k+1 : ℕ) : WithTop ℕ) := by
  have hcoe : WithTop.untopD 0 (↑k : WithTop ℕ) = k := rfl
  simp [nextLayer, hcoe]

noncomputable def paddingPoint (k j : ℕ) : Padding :=
  DFinsupp.single (k,j) ((2 ^ k : ℕ) : ZMod (2 ^ (k+1)))

theorem paddingPoint_eq_nsmul (k j : ℕ) :
    paddingPoint k j = (2 ^ k : ℕ) •
      (DFinsupp.single (k,j) (1 : ZMod (2 ^ (k+1))) : Padding) := by
  classical
  ext i
  by_cases hi : i = (k,j)
  · subst i
    simp [paddingPoint, DFinsupp.nsmul_apply, nsmul_eq_mul]
  · simp [paddingPoint, Ne.symm hi]

theorem two_nsmul_paddingPoint (k j : ℕ) : (2 : ℕ) • paddingPoint k j = 0 := by
  classical
  ext i
  by_cases hi : i = (k,j)
  · subst i
    simp only [DFinsupp.nsmul_apply, paddingPoint, DFinsupp.single_eq_same,
      DFinsupp.zero_apply, nsmul_eq_mul]
    rw [← Nat.cast_ofNat, ← Nat.cast_mul, ← pow_succ', ZMod.natCast_self]
  · simp [paddingPoint, Ne.symm hi]

noncomputable def paddedSoclePoint (B : Type*) [AddCommGroup B] (k j : ℕ) :
    socleLayer (B × Padding) k :=
  ⟨(0,paddingPoint k j), (mem_socleLayer_nat (B × Padding) k _).mpr
    ⟨⟨(0, DFinsupp.single (k,j) 1), by apply Prod.ext <;> simp [paddingPoint_eq_nsmul]⟩,
     by apply Prod.ext <;> simp [two_nsmul_paddingPoint]⟩⟩

theorem paddingPoint_not_zero (k : ℕ) : ((2 ^ k : ℕ) : ZMod (2 ^ (k+1))) ≠ 0 := by
  intro hz
  have hh := (ZMod.natCast_eq_zero_iff _ _).mp hz
  have hlt : (2 ^ k : ℕ) < 2 ^ (k+1) := by
    rw [pow_succ]
    have hp : (0 : ℕ) < 2 ^ k := by positivity
    omega
  exact (not_le_of_gt hlt) (Nat.le_of_dvd (by positivity) hh)

theorem paddedQuotient_injection (B : Type*) [AddCommGroup B] (k : ℕ) :
    Function.Injective (fun j : ℕ => (nextSubmodule (B × Padding) k).mkQ
      (paddedSoclePoint B k j)) := by
  intro j l heq
  change (nextSubmodule (B × Padding) k).mkQ (paddedSoclePoint B k j) =
    (nextSubmodule (B × Padding) k).mkQ (paddedSoclePoint B k l) at heq
  by_contra hn
  have h0 : (nextSubmodule (B × Padding) k).mkQ
      (paddedSoclePoint B k j - paddedSoclePoint B k l) = 0 := by
    rw [map_sub, heq, sub_self]
  have hm := (Submodule.Quotient.mk_eq_zero _).mp h0
  change (paddedSoclePoint B k j - paddedSoclePoint B k l).val ∈
    nextLayer (B × Padding) k at hm
  rw [mem_nextLayer_nat, mem_socleLayer_nat] at hm
  obtain ⟨y,hy⟩ := hm.1
  have hc := congrArg (fun x : B × Padding => x.2 (k,j)) hy
  change ((2 ^ (k+1) : ℕ) • y.2) (k,j) =
    (paddingPoint k j - paddingPoint k l) (k,j) at hc
  simp only [DFinsupp.nsmul_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
    DFinsupp.sub_apply, paddingPoint, DFinsupp.single_eq_same,
    DFinsupp.single_eq_of_ne (show (k,j) ≠ (k,l) from fun h => hn (congrArg Prod.snd h)),
    sub_zero] at hc
  exact paddingPoint_not_zero k hc.symm

open Cardinal in
theorem infinite_rank_two {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Infinite V] :
    ℵ₀ ≤ Module.rank (ZMod 2) V := by
  by_contra! hr
  have := Module.rank_lt_aleph0_iff.mp hr
  have := Module.finite_of_finite (ZMod 2) (M := V)
  exact not_finite V

open Cardinal in
theorem padded_nat_rank (B : Type*) [AddCommGroup B] (k : ℕ) :
    ℵ₀ ≤ inv2 (B × Padding) k := by
  let _ : Infinite (UlmQuotient (B × Padding) k) :=
    Infinite.of_injective _ (paddedQuotient_injection B k)
  exact infinite_rank_two


theorem firstUlm_prod_iff {A B : Type*} [AddCommGroup A] [AddCommGroup B] (x : A × B) :
    firstUlm x ↔ firstUlm x.1 ∧ firstUlm x.2 := by
  constructor
  · intro hx
    exact ⟨firstUlm_map (AddMonoidHom.fst A B) hx,
      firstUlm_map (AddMonoidHom.snd A B) hx⟩
  · rintro ⟨ha,hb⟩ n
    obtain ⟨a,ha⟩ := ha n
    obtain ⟨b,hb⟩ := hb n
    exact ⟨(a,b), Prod.ext ha hb⟩

/-- The actual multiplier on the first Ulm subgroup has zero image. -/
def OmegaKilled (A : Type*) [AddCommGroup A] : Prop :=
  ∀ x : A, firstUlm x → (2 : ℕ) • x = 0

theorem omegaKilled_padded {B : Type*} [AddCommGroup B] (hb : OmegaKilled B) :
    OmegaKilled (B × Padding) := by
  intro x hx
  obtain ⟨hx₁,hx₂⟩ := (firstUlm_prod_iff x).mp hx
  apply Prod.ext (hb x.1 hx₁)
  change (2 : ℕ) • x.2 = 0
  rw [padding_no_infinite_height _ hx₂, nsmul_zero]

theorem omegaKilled_finsupp {A I : Type*} [AddCommGroup A] (ha : OmegaKilled A) :
    OmegaKilled (I →₀ A) := by
  intro x hx
  ext i
  simp only [Finsupp.nsmul_apply, Finsupp.zero_apply]
  exact ha _ ((firstUlm_finsupp_iff x).mp hx i)

def omegaSuccessor (A : Type*) [AddCommGroup A] : AddSubgroup A :=
  (omegaSubgroup A).map (DistribSMul.toAddMonoidHom A (2 : ℕ))

theorem omega_successor_bot (A : Type*) [AddCommGroup A] (h : OmegaKilled A) :
    omegaSuccessor A = ⊥ := by
  apply le_antisymm _ bot_le
  rintro x ⟨y,hy,rfl⟩
  exact h y ((mem_omegaSubgroup A y).mp hy)

theorem omegaNextSubmodule_bot (A : Type*) [AddCommGroup A] :
    nextSubmodule A ⊤ = ⊥ := by
  ext x
  change (x.val ∈ nextLayer A ⊤) ↔ x = 0
  simp [nextLayer]

noncomputable def paddedOmegaInjection (B : Type*) [AddCommGroup B] (hb : OmegaKilled B) :
    omegaSubgroup B → socleLayer (B × Padding) (⊤ : WithTop ℕ) :=
  fun x => ⟨(x.val,0), (mem_socleLayer_omega (B × Padding) _).mpr
    ⟨firstUlm_map (AddMonoidHom.inl B Padding) ((mem_omegaSubgroup B x.val).mp x.property),
     Prod.ext (hb _ ((mem_omegaSubgroup B x.val).mp x.property)) (by simp)⟩⟩

open Cardinal in
theorem padded_omega_rank (B : Type*) [AddCommGroup B] [Infinite (omegaSubgroup B)]
    (hb : OmegaKilled B) : ℵ₀ ≤ inv2 (B × Padding) ⊤ := by
  have hi : Function.Injective (paddedOmegaInjection B hb) := by
    intro x y h
    apply Subtype.ext
    exact congrArg (fun v : socleLayer (B × Padding) (⊤ : WithTop ℕ) => v.val.1) h
  let e := (nextSubmodule (B × Padding) ⊤).quotEquivOfEqBot (omegaNextSubmodule_bot _)
  let _ : Infinite (UlmQuotient (B × Padding) ⊤) :=
    Infinite.of_injective _ (e.symm.injective.comp hi)
  exact infinite_rank_two

/-- A 2-primary abelian group has every element killed by some power of 2. -/
def TwoPrimary (A : Type*) [AddCommGroup A] : Prop :=
  ∀ x : A, ∃ n : ℕ, (2 ^ n : ℕ) • x = 0

theorem bigger_power_kills {A : Type*} [AddCommGroup A] (x : A) {k l : ℕ}
    (hkl : k ≤ l) (hx : (2 ^ k : ℕ) • x = 0) : (2 ^ l : ℕ) • x = 0 := by
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hkl
  rw [hr, pow_add, mul_nsmul, hx, nsmul_zero]

theorem padding_primary : TwoPrimary Padding := by
  classical
  intro x
  let n := x.support.sup (fun i => i.1 + 1)
  refine ⟨n,?_⟩
  ext i
  simp only [DFinsupp.nsmul_apply, DFinsupp.zero_apply]
  by_cases hi : i ∈ x.support
  · apply bigger_power_kills (x i) (Finset.le_sup (f := fun j => j.1+1) hi)
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  · rw [DFinsupp.notMem_support_iff.mp hi, nsmul_zero]

theorem twoPrimary_prod {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (ha : TwoPrimary A) (hb : TwoPrimary B) : TwoPrimary (A × B) := by
  intro x
  obtain ⟨k,hk⟩ := ha x.1
  obtain ⟨l,hl⟩ := hb x.2
  exact ⟨max k l, Prod.ext (bigger_power_kills x.1 (le_max_left _ _) hk)
    (bigger_power_kills x.2 (le_max_right _ _) hl)⟩

theorem twoPrimary_finsupp {I A : Type*} [AddCommGroup A]
    (ha : TwoPrimary A) : TwoPrimary (I →₀ A) := by
  classical
  intro x
  choose k hk using fun i => ha (x i)
  refine ⟨x.support.sup k, ?_⟩
  ext i
  simp only [Finsupp.nsmul_apply, Finsupp.zero_apply]
  by_cases hi : i ∈ x.support
  · exact bigger_power_kills _ (Finset.le_sup hi) (hk i)
  · rw [Finsupp.notMem_support_iff.mp hi, nsmul_zero]

theorem same_ulm_invariants {B : Type*} [AddCommGroup B] [Infinite (omegaSubgroup B)]
    (hb : OmegaKilled B) :
    ∀ k : WithTop ℕ, inv2 (ℕ →₀ (B × Padding)) k = inv2 (B × Padding) k := by
  intro k
  refine repeated_ulm_invariant k ?_
  cases k using WithTop.recTopCoe with
  | top => exact padded_omega_rank B hb
  | coe k => exact padded_nat_rank B k

/-- Fine–Rosenberger D2, prime two. The input host is supplied by Corner's
realization theorem. All invariant and discrimination assertions concern
the same two explicit constructed groups. -/
theorem d2_counterexample_from_corner {B : Type*} [AddCommGroup B]
    (primary : TwoPrimary B)
    (host : (ℕ →₀ ZMod 2) ≃+ omegaSubgroup B)
    (restriction : ∀ (f : B →+ B) (x : B), firstUlm x → f x = 0 ∨ f x = x) :
    TwoPrimary (B × Padding) ∧ TwoPrimary (ℕ →₀ (B × Padding)) ∧
    omegaSuccessor (B × Padding) = ⊥ ∧
    omegaSuccessor (ℕ →₀ (B × Padding)) = ⊥ ∧
    (∀ k : WithTop ℕ, inv2 (ℕ →₀ (B × Padding)) k = inv2 (B × Padding) k) ∧
    ¬ Discriminating (B × Padding) ∧ Discriminating (ℕ →₀ (B × Padding)) := by
  have omegaKilled : OmegaKilled B := by
    intro x hx
    let y : omegaSubgroup B := ⟨x,(mem_omegaSubgroup B x).mpr hx⟩
    obtain ⟨s,hs⟩ := host.surjective y
    have h2 : (2 : ℕ) • s = 0 := by
      ext n
      rw [Finsupp.nsmul_apply, Finsupp.zero_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    have hy : (2 : ℕ) • y = 0 := by
      rw [← hs, ← map_nsmul, h2, map_zero]
    exact congrArg Subtype.val hy
  let _ : Infinite (omegaSubgroup B) := Infinite.of_injective host host.injective
  let hSub := host (Finsupp.single 0 1)
  have hSubUlm := (mem_omegaSubgroup B hSub.val).mp hSub.property
  have hSubNe : hSub.val ≠ 0 := by
    intro h
    have hs : hSub = 0 := Subtype.ext h
    have hn : (Finsupp.single 0 1 : ℕ →₀ ZMod 2) = 0 := host.injective (hs.trans host.map_zero.symm)
    exact (show (1 : ZMod 2) ≠ 0 from one_ne_zero)
      (by simpa using congrArg (fun x : ℕ →₀ ZMod 2 => x 0) hn)
  have hSubTwo : hSub.val + hSub.val = 0 := by
    simpa [two_nsmul] using omegaKilled _ hSubUlm
  have nondisc := scalar_host_pair hSub.val hSubNe hSubTwo hSubUlm
    (fun f => restriction f hSub.val hSubUlm)
  have hprimary := twoPrimary_prod primary padding_primary
  have hkill := omegaKilled_padded omegaKilled
  exact ⟨hprimary, twoPrimary_finsupp hprimary, omega_successor_bot _ hkill,
    omega_successor_bot _ (omegaKilled_finsupp hkill), same_ulm_invariants omegaKilled,
    nondisc.1, nondisc.2⟩

#print axioms same_ulm_invariants
#print axioms d2_counterexample_from_corner


open Ordinal Order

/-- The transfinite 2-power filtration using multiplication at successors and
intersection at every nonzero limit ordinal. -/
noncomputable def transPower (A : Type*) [AddCommGroup A] (α : Ordinal) : AddSubgroup A :=
  Ordinal.limitRecOn α ⊤
    (fun _ M => M.map (DistribSMul.toAddMonoidHom A (2 : ℕ)))
    (fun α _ F => ⨅ i : Set.Iio α, F i.1 i.2)

@[simp] theorem transPower_zero (A : Type*) [AddCommGroup A] :
    transPower A 0 = ⊤ := by simp [transPower]

theorem transPower_succ (A : Type*) [AddCommGroup A] (α : Ordinal) :
    transPower A (α+1) = (transPower A α).map (DistribSMul.toAddMonoidHom A (2 : ℕ)) := by
  simp [transPower]

theorem transPower_limit (A : Type*) [AddCommGroup A] (α : Ordinal) (h : IsSuccLimit α) :
    transPower A α = ⨅ i : Set.Iio α, transPower A i.1 := by
  simp [transPower, Ordinal.limitRecOn_limit _ _ _ _ h]

theorem transPower_nat (A : Type*) [AddCommGroup A] (k : ℕ) :
    transPower A (k : Ordinal) = powerSubgroup A k := by
  induction k with
  | zero =>
    simp only [Nat.cast_zero, transPower_zero]
    ext x
    simp [mem_powerSubgroup]
  | succ k ih =>
    rw [Nat.cast_succ, transPower_succ, ih]
    ext x
    constructor
    · rintro ⟨_, ⟨y,rfl⟩, rfl⟩
      exact ⟨y, by change (2 ^ (k+1) : ℕ) • y = (2 : ℕ) • (2 ^ k : ℕ) • y
                   rw [← mul_nsmul, pow_succ]⟩
    · rintro ⟨y,rfl⟩
      refine ⟨(2 ^ k : ℕ) • y, ⟨y,rfl⟩, ?_⟩
      change (2 : ℕ) • (2 ^ k : ℕ) • y = (2 ^ (k+1) : ℕ) • y
      rw [← mul_nsmul, pow_succ]

theorem transPower_omega (A : Type*) [AddCommGroup A] :
    transPower A ω = omegaSubgroup A := by
  rw [transPower_limit _ _ Ordinal.isSuccLimit_omega0]
  ext x
  simp only [AddSubgroup.mem_iInf, mem_omegaSubgroup, firstUlm]
  refine ⟨fun h k => ?_, fun hx i => ?_⟩
  · have hh := h ⟨k, Ordinal.natCast_lt_omega0 k⟩
    change x ∈ transPower A (k : Ordinal) at hh
    rwa [transPower_nat, mem_powerSubgroup] at hh
  · obtain ⟨k,hk⟩ := Ordinal.lt_omega0.mp i.2
    rw [hk, transPower_nat, mem_powerSubgroup]
    exact hx k

theorem transPower_omega_succ (A : Type*) [AddCommGroup A] (h : OmegaKilled A) :
    transPower A (ω+1) = ⊥ := by
  rw [transPower_succ, transPower_omega]
  exact omega_successor_bot A h

theorem transPower_zero_later (A : Type*) [AddCommGroup A] (h : OmegaKilled A)
    (α : Ordinal) (ha : ω+1 ≤ α) : transPower A α = ⊥ := by
  revert ha
  induction α using Ordinal.limitRecOn with
  | zero => simp
  | add_one α ih =>
    intro ha
    rcases eq_or_lt_of_le ha with heq | hlt
    · rw [← heq]
      exact transPower_omega_succ A h
    · have hs : ω+1 < Order.succ α := by simpa only [succ_eq_add_one] using hlt
      rw [transPower_succ, ih (Order.lt_succ_iff.mp hs), AddSubgroup.map_bot]
  | limit α hlim _ =>
    intro ha
    have hlt : ω + 1 < α := lt_of_le_of_ne ha (fun hEq => by
      have hlt := Order.lt_succ ω
      rw [succ_eq_add_one, hEq] at hlt
      have hs := hlim.succ_lt hlt
      rw [succ_eq_add_one, hEq] at hs
      exact (lt_irrefl α) hs)
    rw [transPower_limit _ _ hlim]
    refine le_antisymm ?_ bot_le
    exact (iInf_le _ ⟨ω+1,hlt⟩).trans (transPower_omega_succ A h).le

#print axioms transPower_zero_later


/-- The rank of the 2-torsion in a given subgroup modulo the next layer. -/
noncomputable def layerRank {A : Type*} [AddCommGroup A] (M N : AddSubgroup A) : Cardinal :=
  let S := M ⊓ (DistribSMul.toAddMonoidHom A (2 : ℕ)).ker
  let _ : Module (ZMod 2) S := AddCommGroup.zmodModule (fun x => Subtype.ext x.property.2)
  Module.rank (ZMod 2) (S ⧸ AddSubgroup.toZModSubmodule 2 (N.comap S.subtype))

/-- The Ulm invariant at an arbitrary ordinal, as the actual rank of the
quotient of successive 2-socles in the transfinite filtration. -/
noncomputable def ordinalInvariant (A : Type*) [AddCommGroup A] (α : Ordinal) : Cardinal :=
  layerRank (transPower A α)
    (transPower A (α+1) ⊓ (DistribSMul.toAddMonoidHom A (2 : ℕ)).ker)

theorem ordinalInvariant_nat (A : Type*) [AddCommGroup A] (k : ℕ) :
    ordinalInvariant A (k : Ordinal) = inv2 A k := by
  have hk : WithTop.untopD 0 (↑k : WithTop ℕ) = k := rfl
  have hs : WithTop.untopD 0 ((↑k : WithTop ℕ)+1) = k+1 := rfl
  unfold ordinalInvariant
  rw [← Nat.cast_succ, transPower_nat, transPower_nat]
  change layerRank (powerSubgroup A k)
     (powerSubgroup A (k+1) ⊓ (DistribSMul.toAddMonoidHom A (2 : ℕ)).ker) =
    layerRank (if (↑k : WithTop ℕ) = ⊤ then omegaSubgroup A else
      powerSubgroup A (WithTop.untopD 0 (↑k : WithTop ℕ))) (nextLayer A k)
  simp [nextLayer, socleLayer, hk, hs]

theorem ordinalInvariant_omega (A : Type*) [AddCommGroup A] (h : OmegaKilled A) :
    ordinalInvariant A ω = inv2 A ⊤ := by
  unfold ordinalInvariant
  rw [transPower_omega, transPower_omega_succ A h, bot_inf_eq]
  change layerRank (omegaSubgroup A) ⊥ =
    layerRank (if (⊤ : WithTop ℕ) = ⊤ then omegaSubgroup A else
      powerSubgroup A (WithTop.untopD 0 (⊤ : WithTop ℕ))) (nextLayer A ⊤)
  simp [nextLayer]

theorem ordinalInvariant_zero_later (A : Type*) [AddCommGroup A] (h : OmegaKilled A)
    (α : Ordinal) (ha : ω+1 ≤ α) : ordinalInvariant A α = 0 := by
  unfold ordinalInvariant
  rw [transPower_zero_later A h α ha]
  let zeroLayer : AddSubgroup A := ⊥ ⊓ (DistribSMul.toAddMonoidHom A (2 : ℕ)).ker
  let _ : Module (ZMod 2) zeroLayer :=
    AddCommGroup.zmodModule (fun x => Subtype.ext x.property.2)
  let next := transPower A (α+1) ⊓ (DistribSMul.toAddMonoidHom A (2 : ℕ)).ker
  let Q := AddSubgroup.toZModSubmodule 2 (next.comap zeroLayer.subtype)
  change Module.rank (ZMod 2) (zeroLayer ⧸ Q) = 0
  refine rank_zero_iff.mpr ⟨?_⟩
  intro x y
  obtain ⟨a,rfl⟩ := Submodule.Quotient.mk_surjective Q x
  obtain ⟨b,rfl⟩ := Submodule.Quotient.mk_surjective Q y
  have ha : a.val = 0 := a.property.1
  have hb : b.val = 0 := b.property.1
  exact congrArg _ (Subtype.ext (ha.trans hb.symm))

theorem ordinalInvariant_finsupp {A : Type*} [AddCommGroup A]
    (hA : OmegaKilled A) (copy : ∀ k : WithTop ℕ, inv2 (ℕ →₀ A) k = inv2 A k)
    (α : Ordinal) : ordinalInvariant (ℕ →₀ A) α = ordinalInvariant A α := by
  have hS : OmegaKilled (ℕ →₀ A) := omegaKilled_finsupp hA
  rcases lt_trichotomy α ω with hlt | heq | hgt
  · obtain ⟨k,rfl⟩ := Ordinal.lt_omega0.mp hlt
    rw [ordinalInvariant_nat, ordinalInvariant_nat]
    exact copy k
  · rw [heq, ordinalInvariant_omega _ hS, ordinalInvariant_omega _ hA]
    exact copy ⊤
  · have hw : ω+1 ≤ α := by
      rw [← succ_eq_add_one, Order.succ_le_iff]
      exact hgt
    rw [ordinalInvariant_zero_later _ hS _ hw, ordinalInvariant_zero_later _ hA _ hw]

theorem omegaKilled_iff_successor_bot {A : Type*} [AddCommGroup A] :
    OmegaKilled A ↔ omegaSuccessor A = ⊥ := by
  refine ⟨omega_successor_bot A, fun heq x hx => ?_⟩
  have h : (2 : ℕ) • x ∈ omegaSuccessor A :=
    ⟨x, (mem_omegaSubgroup A x).mpr hx, rfl⟩
  simpa [heq] using h

/-- Fine–Rosenberger D2, with rank equality at every ordinal. The only
external construction is the host given by Corner's Theorem 6.1. -/
theorem d2_ordinal_counterexample_from_corner {B : Type*} [AddCommGroup B]
    (primary : TwoPrimary B)
    (host : (ℕ →₀ ZMod 2) ≃+ omegaSubgroup B)
    (restriction : ∀ (f : B →+ B) (x : B), firstUlm x → f x = 0 ∨ f x = x) :
    TwoPrimary (B × Padding) ∧ TwoPrimary (ℕ →₀ (B × Padding)) ∧
    transPower (B × Padding) (ω+1 : Ordinal) = ⊥ ∧
    transPower (ℕ →₀ (B × Padding)) (ω+1 : Ordinal) = ⊥ ∧
    (∀ α : Ordinal, ordinalInvariant (ℕ →₀ (B × Padding)) α =
      ordinalInvariant (B × Padding) α) ∧
    ¬ Discriminating (B × Padding) ∧ Discriminating (ℕ →₀ (B × Padding)) := by
  obtain ⟨hp,hps,hk,hks,hInv,hn,hy⟩ := d2_counterexample_from_corner primary host restriction
  have hA := omegaKilled_iff_successor_bot.mpr hk
  have hS := omegaKilled_iff_successor_bot.mpr hks
  exact ⟨hp,hps,transPower_omega_succ _ hA,transPower_omega_succ _ hS,
    ordinalInvariant_finsupp hA hInv,hn,hy⟩

#print axioms d2_ordinal_counterexample_from_corner

end UlmDiscrimination
