import Mathlib.GroupTheory.Sylow
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

namespace SphericalOrders

theorem prime_cyclic_conjugacy {G : Type*} [Group G] [Finite G]
    (p : ℕ) [Fact p.Prime]
    (unique : ∀ a b : G, orderOf a = p → orderOf b = p → Commute a b →
      Subgroup.zpowers a = Subgroup.zpowers b)
    (a b : G) (ha : orderOf a = p) (hb : orderOf b = p) :
    ∃ g : G, Subgroup.zpowers (g * a * g⁻¹) = Subgroup.zpowers b := by
  have pgroup (x : G) (hx : orderOf x = p) : IsPGroup p (Subgroup.zpowers x) :=
    IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hx, pow_one])
  obtain ⟨P, hP⟩ := (pgroup a ha).exists_le_sylow
  obtain ⟨Q, hQ⟩ := (pgroup b hb).exists_le_sylow
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G P Q
  have haP : a ∈ (P : Subgroup G) := hP (Subgroup.mem_zpowers a)
  have hbQ : b ∈ (Q : Subgroup G) := hQ (Subgroup.mem_zpowers b)
  have hgaQ : g * a * g⁻¹ ∈ (Q : Subgroup G) := by
    rw [← hg, Sylow.coe_subgroup_smul]
    exact ⟨a, haP, by simp [MulAut.conj_apply]⟩
  have hga : orderOf (g * a * g⁻¹) = p := by
    simpa [MulAut.conj_apply, ha] using
      (orderOf_injective (MulAut.conj g).toMonoidHom (MulAut.conj g).injective a)
  have : Nontrivial (Q : Subgroup G) := by
    apply nontrivial_of_ne ⟨b, hbQ⟩ 1
    intro eq
    have he : b = 1 := congrArg Subtype.val eq
    rw [he, orderOf_one] at hb
    exact (Fact.out : p.Prime).ne_one hb.symm
  have : Nontrivial (Subgroup.center (Q : Subgroup G)) := Q.isPGroup.center_nontrivial
  have hpcenter := Q.isPGroup.to_subgroup (Subgroup.center (Q : Subgroup G))
  obtain ⟨n, hn, hcard⟩ := (IsPGroup.nontrivial_iff_card hpcenter).mp inferInstance
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := Subgroup.center (Q : Subgroup G)) p
    (by rw [hcard]; exact dvd_pow_self p (ne_of_gt hn))
  have hzG : orderOf (z.val.val : G) = p := by
    simpa only [Subgroup.orderOf_coe] using hz
  have hc (x : G) (hx : x ∈ (Q : Subgroup G)) : Commute x z.val.val := by
    have h := (Subgroup.mem_center_iff.mp z.property) ⟨x, hx⟩
    exact congrArg Subtype.val h
  exact ⟨g, (unique _ _ hga hzG (hc _ hgaQ)).trans (unique _ _ hb hzG (hc _ hbQ)).symm⟩

section FixedPointFree

open Module.End

variable {K V G : Type*} [Field K] [IsAlgClosed K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Nontrivial V]
  [Group G] [Finite G]

/-- Two commuting linear operators over an algebraically closed field
have a common eigenvector, by restricting the second to an eigenspace of the first. -/
theorem common_vector (A B : Module.End K V) (h : Commute A B) :
    ∃ (lam mu : K) (v : V), A.HasEigenvector lam v ∧ B.HasEigenvector mu v := by
  obtain ⟨lam, hlam⟩ := A.exists_eigenvalue
  let E := A.eigenspace lam
  have : Nontrivial E := Submodule.nontrivial_iff_ne_bot.mpr hlam
  let C : Module.End K E := B.restrict (A.mapsTo_genEigenspace_of_comm h lam 1)
  obtain ⟨mu, hmu⟩ := C.exists_eigenvalue
  obtain ⟨v, hv⟩ := hmu.exists_hasEigenvector
  have hv0 : (v : V) ≠ 0 := fun he => hv.2 (Subtype.ext he)
  refine ⟨lam, mu, v, ⟨v.property, hv0⟩, ?_, hv0⟩
  exact mem_eigenspace_iff.mpr (congrArg Subtype.val hv.apply_eq_smul)

/-- Fixed-point freeness in the complexification forces commuting elements
of order p to generate the same subgroup. -/
theorem commuting_prime_cyclic (ρ : G →* Module.End K V)
    (free : ∀ g : G, ∀ v : V, v ≠ 0 → ρ g v = v → g = 1)
    (p : ℕ) [Fact p.Prime] (a b : G)
    (ha : orderOf a = p) (hb : orderOf b = p) (hab : Commute a b) :
    Subgroup.zpowers a = Subgroup.zpowers b := by
  obtain ⟨lam, mu, v, hvA, hvB⟩ := common_vector (ρ a) (ρ b) (hab.map ρ)
  have hv0 := hvA.2
  have pow_one (c : G) (hc : orderOf c = p) (u : K) (hv : (ρ c).HasEigenvector u v) :
      u ^ p = 1 := by
    have h := hv.pow_apply p
    rw [← map_pow, ← hc, pow_orderOf_eq_one, map_one] at h
    apply smul_left_injective K hv0
    simpa [hc] using h.symm
  have hlne : lam ≠ 1 := by
    intro hl
    have h := hvA.apply_eq_smul
    rw [hl, one_smul] at h
    have hane := (orderOf_eq_prime_iff.mp ha).2
    exact hane (free a v hv0 h)
  have hlam : IsPrimitiveRoot lam p :=
    IsPrimitiveRoot.iff_orderOf.mpr (orderOf_eq_prime_iff.mpr ⟨pow_one a ha lam hvA, hlne⟩)
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  obtain ⟨k, -, hk⟩ := hlam.eq_pow_of_pow_eq_one (pow_one b hb mu hvB)
  have hPow : ρ (a ^ k) v = ρ b v := by
    rw [map_pow, hvA.pow_apply, hk, hvB.apply_eq_smul]
  have hFixed : ρ (b⁻¹ * a ^ k) v = v := by
    rw [map_mul, mul_apply_eq_comp, hPow, ← mul_apply_eq_comp, ← map_mul]
    simp
  have hEq : b = a ^ k := eq_of_inv_mul_eq_one (free _ _ hv0 hFixed)
  symm
  apply Subgroup.eq_of_le_of_card_ge
  · exact Subgroup.zpowers_le.mpr (hEq ▸ Subgroup.pow_mem _ (Subgroup.mem_zpowers a) k)
  · rw [Nat.card_zpowers, Nat.card_zpowers, ha, hb]

/-- Group-theoretic obstruction for an orthogonal action after complexification. -/
theorem fixed_point_free_prime_cyclic_conjugacy (ρ : G →* Module.End K V)
    (free : ∀ g : G, ∀ v : V, v ≠ 0 → ρ g v = v → g = 1)
    (p : ℕ) [Fact p.Prime] (a b : G) (ha : orderOf a = p) (hb : orderOf b = p) :
    ∃ g : G, Subgroup.zpowers (g * a * g⁻¹) = Subgroup.zpowers b :=
  prime_cyclic_conjugacy p (commuting_prime_cyclic ρ free p) a b ha hb

end FixedPointFree

def repeatedWeights (a : ZMod 5) : List (ZMod 5) := [a, -a, a, -a]
def distinctWeights (a : ZMod 5) : List (ZMod 5) := [a, -a, 2 * a, -(2 * a)]

theorem repeated_weights : ¬ (repeatedWeights 1).Nodup := by decide

theorem distinct_nonidentity_weights :
    ∀ a : ZMod 5, a ≠ 0 → (distinctWeights a).Nodup := by decide

theorem nonisometric_residue_obstruction :
    ∀ a : ZMod 5, a ≠ 0 → ¬ (repeatedWeights 1).Perm (distinctWeights a) := by
  intro a ha h
  exact repeated_weights (h.nodup_iff.mpr (distinct_nonidentity_weights a ha))

#print axioms fixed_point_free_prime_cyclic_conjugacy
#print axioms nonisometric_residue_obstruction
end SphericalOrders
