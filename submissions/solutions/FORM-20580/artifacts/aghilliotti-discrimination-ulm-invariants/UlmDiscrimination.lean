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

end UlmDiscrimination
