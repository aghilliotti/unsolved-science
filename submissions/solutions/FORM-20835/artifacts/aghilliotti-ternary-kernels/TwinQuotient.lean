import Mathlib.Analysis.MeanInequalities
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Order.WellQuasiOrder
import Mathlib.Tactic

open BigOperators
open scoped Matrix
noncomputable section
namespace TwinQuotient

variable {I : Type*} [Fintype I] [DecidableEq I]

abbrev Vertices (m : I → ℕ) := Σ i : I, Fin (m i)

def aggregate (m : I → ℕ) : (Vertices m → ℝ) →ₗ[ℝ] (I → ℝ) where
  toFun x i := ∑ j : Fin (m i), x ⟨i,j⟩
  map_add' x y := by
    funext i
    exact Finset.sum_add_distrib
  map_smul' c x := by
    funext i
    exact (Finset.mul_sum ..).symm

def ternary {α : Type*} (x : α → ℝ) : Prop :=
  ∀ p, x p = -1 ∨ x p = 0 ∨ x p = 1

def boxed (m : I → ℕ) (x : I → ℝ) : Prop :=
  ∃ z : I → ℤ, (∀ i, -(m i : ℤ) ≤ z i ∧ z i ≤ (m i : ℤ)) ∧
    ∀ i, x i = z i

def spike {α : Type*} [DecidableEq α] (p : α) : α → ℝ :=
  fun q => if q = p then 1 else 0

theorem finite_integer_lift (n : ℕ) (z : ℤ) (h₁ : -(n : ℤ) ≤ z) (h₂ : z ≤ n) :
    ∃ x : Fin n → ℝ, ternary x ∧ ∑ j, x j = z := by
  by_cases hz : 0 ≤ z
  · have hn : z.toNat ≤ n := by omega
    obtain ⟨s,_,hs⟩ := Finset.exists_subset_card_eq
      (show z.toNat ≤ (Finset.univ : Finset (Fin n)).card by simpa using hn)
    refine ⟨fun j => if j ∈ s then 1 else 0, ?_, ?_⟩
    · intro j
      by_cases hj : j ∈ s <;> norm_num [hj]
    · simp [Finset.sum_ite_mem, hs]
      exact_mod_cast Int.toNat_of_nonneg hz
  · have hn : (-z).toNat ≤ n := by omega
    obtain ⟨s,_,hs⟩ := Finset.exists_subset_card_eq
      (show (-z).toNat ≤ (Finset.univ : Finset (Fin n)).card by simpa using hn)
    refine ⟨fun j => if j ∈ s then -1 else 0, ?_, ?_⟩
    · intro j
      by_cases hj : j ∈ s <;> norm_num [hj]
    · simp [Finset.sum_ite_mem, hs]
      have he : ((-z).toNat : ℝ) = ((-z : ℤ) : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ -z by omega)
      simpa using congrArg Neg.neg he

theorem image_ternary (m : I → ℕ) (x : I → ℝ) :
    (∃ v, ternary v ∧ aggregate m v = x) ↔ boxed m x := by
  constructor
  · rintro ⟨v,hv,rfl⟩
    have ht (p : Vertices m) : ∃ a : ℤ, -1 ≤ a ∧ a ≤ 1 ∧ v p = a := by
      rcases hv p with h | h | h
      · exact ⟨-1, by norm_num, by norm_num, by simpa using h⟩
      · exact ⟨0, by norm_num, by norm_num, by simpa using h⟩
      · exact ⟨1, by norm_num, by norm_num, by simpa using h⟩
    choose a ha₁ ha₂ ha₃ using ht
    refine ⟨fun i => ∑ j, a ⟨i,j⟩, ?_, ?_⟩
    · intro i
      constructor
      · simpa using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (m i))))
          (fun j _ => ha₁ ⟨i,j⟩)
      · simpa using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (m i))))
          (fun j _ => ha₂ ⟨i,j⟩)
    · intro i
      change ∑ j : Fin (m i), v ⟨i,j⟩ = ((∑ j : Fin (m i), a ⟨i,j⟩ : ℤ) : ℝ)
      simp [ha₃]
  · rintro ⟨z,hbounds,hz⟩
    have hl (i : I) : ∃ v : Fin (m i) → ℝ, ternary v ∧ ∑ j, v j = z i :=
      finite_integer_lift _ _ (hbounds i).1 (hbounds i).2
    choose v hv_sum using hl
    refine ⟨fun p => v p.1 p.2, fun p => (hv_sum p.1).1 p.2, ?_⟩
    funext i
    exact (hv_sum i).2.trans (hz i).symm

theorem aggregate_spike (m : I → ℕ) (i : I) (j : Fin (m i)) :
    aggregate m (spike ⟨i,j⟩) = spike i := by
  funext k
  by_cases hk : k = i
  · subst k
    change (∑ l : Fin (m i), (if (⟨i,l⟩ : Vertices m) = ⟨i,j⟩ then (1:ℝ) else 0)) = _
    simp [Sigma.mk.injEq, spike]
  · change (∑ l : Fin (m k), (if (⟨k,l⟩ : Vertices m) = ⟨i,j⟩ then (1:ℝ) else 0)) = _
    simp [Sigma.mk.injEq, spike, hk]

def classRoot (m : I → ℕ) (hm : ∀ i, 0 < m i) (p : Vertices m) : Vertices m :=
  ⟨p.1, ⟨0, hm p.1⟩⟩

def originalWitnesses (m : I → ℕ) (K : Submodule ℝ (I → ℝ)) : Set (Vertices m → ℝ) :=
  {v | aggregate m v ∈ K ∧ ternary v}

def quotientWitnesses (m : I → ℕ) (K : Submodule ℝ (I → ℝ)) : Set (I → ℝ) :=
  {v | v ∈ K ∧ boxed m v}

theorem image_witnesses (m : I → ℕ) (K : Submodule ℝ (I → ℝ)) :
    aggregate m '' originalWitnesses m K = quotientWitnesses m K := by
  ext x
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact ⟨hv.1, (image_ternary m _).mp ⟨v,hv.2,rfl⟩⟩
  · rintro ⟨hx,hbox⟩
    obtain ⟨v,hv,he⟩ := (image_ternary m _).mpr hbox
    exact ⟨v, ⟨he.symm ▸ hx, hv⟩, he⟩

theorem differences_generate_kernel (m : I → ℕ) (hm : ∀ i, 0 < m i)
    (K : Submodule ℝ (I → ℝ)) (v : Vertices m → ℝ) (hv : aggregate m v = 0) :
    v ∈ Submodule.span ℝ (originalWitnesses m K) := by
  classical
  let basisDiff := fun p : Vertices m => spike p - spike (classRoot m hm p)
  have hmem (p : Vertices m) : basisDiff p ∈ originalWitnesses m K := by
    refine ⟨?_, ?_⟩
    · rcases p with ⟨i,j⟩
      simp [basisDiff, classRoot, aggregate_spike]
    · intro q
      change (if q = p then (1:ℝ) else 0) - (if q = classRoot m hm p then (1:ℝ) else 0) = -1 ∨
        (if q = p then (1:ℝ) else 0) - (if q = classRoot m hm p then (1:ℝ) else 0) = 0 ∨
        (if q = p then (1:ℝ) else 0) - (if q = classRoot m hm p then (1:ℝ) else 0) = 1
      split_ifs <;> norm_num
  have he : ∑ p, v p • basisDiff p = v := by
    funext q
    have hx : ∑ p, v p * spike p q = v q := by simp [spike, mul_ite]
    have hz : ∑ p, v p * spike (classRoot m hm p) q = 0 := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_eq_zero
      intro i _
      change ∑ j : Fin (m i), v ⟨i,j⟩ * spike ⟨i, ⟨0, hm i⟩⟩ q = 0
      rw [← Finset.sum_mul]
      have hi : ∑ j : Fin (m i), v ⟨i,j⟩ = 0 := congrFun hv i
      rw [hi, zero_mul]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, basisDiff, Pi.sub_apply, mul_sub,
      Finset.sum_sub_distrib, hx, hz, sub_zero]
  rw [← he]
  exact Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (Submodule.subset_span (hmem p))

theorem aggregate_surjective (m : I → ℕ) (hm : ∀ i, 0 < m i) :
    Function.Surjective (aggregate m) := by
  intro x
  refine ⟨fun p => if p.2 = ⟨0, hm p.1⟩ then x p.1 else 0, ?_⟩
  funext i
  change (∑ j : Fin (m i), if j = ⟨0, hm i⟩ then x i else 0) = x i
  simp

/-- The bounded integer class sums decide ternary generation in any block-constant kernel. -/
theorem quotient_criterion (m : I → ℕ) (hm : ∀ i, 0 < m i)
    (K : Submodule ℝ (I → ℝ)) :
    Submodule.span ℝ (originalWitnesses m K) = K.comap (aggregate m) ↔
      Submodule.span ℝ (quotientWitnesses m K) = K := by
  have himage : (Submodule.span ℝ (originalWitnesses m K)).map (aggregate m) =
      Submodule.span ℝ (quotientWitnesses m K) := by
    rw [Submodule.map_span, image_witnesses]
  have hall : (K.comap (aggregate m)).map (aggregate m) = K := by
    ext x
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact hv
    · intro hx
      obtain ⟨v,he⟩ := aggregate_surjective m hm x
      refine ⟨v, ?_, he⟩
      change aggregate m v ∈ K
      rwa [he]
  constructor
  · intro h
    rw [← himage, h, hall]
  · intro h
    refine le_antisymm (Submodule.span_le.mpr (fun _ hv => hv.1)) ?_
    intro v hv
    have hx : aggregate m v ∈ (Submodule.span ℝ (originalWitnesses m K)).map (aggregate m) := by
      rw [himage, h]
      exact hv
    obtain ⟨w,hw,he⟩ := Submodule.mem_map.mp hx
    have hz : aggregate m (v-w) = 0 := by rw [map_sub, he, sub_self]
    have hsum := Submodule.add_mem _ (differences_generate_kernel m hm K _ hz) hw
    rwa [sub_add_cancel] at hsum

def blockMatrix (m : I → ℕ) (Q : Matrix I I ℝ) : Matrix (Vertices m) (Vertices m) ℝ :=
  Matrix.of fun p q => Q p.1 q.1

theorem block_mulVec (m : I → ℕ) (Q : Matrix I I ℝ) (x : Vertices m → ℝ) (p : Vertices m) :
    (blockMatrix m Q *ᵥ x) p = (Q *ᵥ aggregate m x) p.1 := by
  simp only [Matrix.mulVec, dotProduct, blockMatrix, Matrix.of_apply]
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro j _
  change (∑ k : Fin (m j), Q p.1 j * x ⟨j,k⟩) =
    Q p.1 j * ∑ k : Fin (m j), x ⟨j,k⟩
  rw [Finset.mul_sum]

theorem block_kernel (m : I → ℕ) (hm : ∀ i, 0 < m i) (Q : Matrix I I ℝ) :
    LinearMap.ker (Matrix.mulVecLin (blockMatrix m Q)) =
      (LinearMap.ker (Matrix.mulVecLin Q)).comap (aggregate m) := by
  ext x
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Submodule.mem_comap]
  constructor
  · intro h
    funext i
    exact (block_mulVec m Q x ⟨i, ⟨0, hm i⟩⟩).symm.trans (congrFun h ⟨i, ⟨0, hm i⟩⟩)
  · intro h
    funext p
    exact (block_mulVec m Q x p).trans (congrFun h p.1)

/-- Ternary kernel generation of a graph expanded from false-twin classes
is equivalent to integral, class-size-bounded generation in the quotient. -/
theorem matrix_quotient_criterion (m : I → ℕ) (hm : ∀ i, 0 < m i) (Q : Matrix I I ℝ) :
    Submodule.span ℝ {v | blockMatrix m Q *ᵥ v = 0 ∧ ternary v} =
        LinearMap.ker (Matrix.mulVecLin (blockMatrix m Q)) ↔
      Submodule.span ℝ {u | Q *ᵥ u = 0 ∧ boxed m u} =
        LinearMap.ker (Matrix.mulVecLin Q) := by
  let K := LinearMap.ker (Matrix.mulVecLin Q)
  have hleft : {v | blockMatrix m Q *ᵥ v = 0 ∧ ternary v} = originalWitnesses m K := by
    ext v
    change (blockMatrix m Q *ᵥ v = 0 ∧ ternary v) ↔ (aggregate m v ∈ K ∧ ternary v)
    have he : blockMatrix m Q *ᵥ v = 0 ↔ aggregate m v ∈ K := by
      have h := congrArg (fun S : Submodule ℝ (Vertices m → ℝ) => v ∈ S) (block_kernel m hm Q)
      simpa [K] using iff_of_eq h
    exact ⟨fun h => ⟨he.mp h.1,h.2⟩, fun h => ⟨he.mpr h.1,h.2⟩⟩
  have hright : {u | Q *ᵥ u = 0 ∧ boxed m u} = quotientWitnesses m K := by
    ext u
    simp [quotientWitnesses, K]
  rw [hleft, hright, block_kernel m hm Q]
  exact quotient_criterion m hm K

def realVector (z : I → ℤ) : I → ℝ := fun i => z i

def conformal (u z : I → ℤ) : Prop :=
  ∀ i, min 0 (z i) ≤ u i ∧ u i ≤ max 0 (z i)

def primitive (K : Submodule ℝ (I → ℝ)) (z : I → ℤ) : Prop :=
  z ≠ 0 ∧ realVector z ∈ K ∧
    ∀ u, u ≠ 0 → realVector u ∈ K → conformal u z → u = z

def primitiveWitnesses (m : I → ℕ) (K : Submodule ℝ (I → ℝ)) : Set (I → ℝ) :=
  {v | ∃ z, primitive K z ∧ (∀ i, -(m i : ℤ) ≤ z i ∧ z i ≤ (m i : ℤ)) ∧ v = realVector z}

def mass (z : I → ℤ) : ℕ := ∑ i, (z i).natAbs

theorem positive_mass {z : I → ℤ} (hz : z ≠ 0) : 0 < mass z := by
  have h : ∃ i, z i ≠ 0 := by
    by_contra! h
    exact hz (funext h)
  obtain ⟨i,hi⟩ := h
  change 0 < ∑ j, (z j).natAbs
  exact (Int.natAbs_pos.mpr hi).trans_le (Finset.single_le_sum
    (f := fun j => (z j).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))

theorem conformal_sub {u z : I → ℤ} (h : conformal u z) : conformal (z-u) z := by
  intro i
  have hi := h i
  change min 0 (z i) ≤ z i - u i ∧ z i - u i ≤ max 0 (z i)
  by_cases hp : 0 ≤ z i
  · simp only [min_eq_left hp, max_eq_right hp] at hi ⊢
    omega
  · have hn : z i ≤ 0 := le_of_not_ge hp
    simp only [min_eq_right hn, max_eq_left hn] at hi ⊢
    omega

theorem conformal_mass {u z : I → ℤ} (h : conformal u z) :
    mass z = mass u + mass (z-u) := by
  unfold mass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hi := h i
  change (z i).natAbs = (u i).natAbs + (z i-u i).natAbs
  apply Int.ofNat.inj
  change ((z i).natAbs : ℤ) = (((u i).natAbs + (z i-u i).natAbs : ℕ) : ℤ)
  rw [Int.natCast_add]
  by_cases hp : 0 ≤ z i
  · simp only [min_eq_left hp, max_eq_right hp] at hi
    rw [Int.natAbs_of_nonneg hp, Int.natAbs_of_nonneg hi.1, Int.natAbs_of_nonneg (by omega)]
    omega
  · have hn : z i ≤ 0 := le_of_not_ge hp
    simp only [min_eq_right hn, max_eq_left hn] at hi
    rw [Int.ofNat_natAbs_of_nonpos hn, Int.ofNat_natAbs_of_nonpos hi.2,
      Int.ofNat_natAbs_of_nonpos (by omega)]
    omega

theorem conformal_bounds {m : I → ℕ} {u z : I → ℤ} (h : conformal u z)
    (hb : ∀ i, -(m i : ℤ) ≤ z i ∧ z i ≤ (m i : ℤ)) :
    ∀ i, -(m i : ℤ) ≤ u i ∧ u i ≤ (m i : ℤ) := by
  intro i
  exact ⟨(le_min (by omega) (hb i).1).trans (h i).1,
    (h i).2.trans (max_le (by omega) (hb i).2)⟩

/-- Within any integer box the conformally primitive points span exactly the
same real subspace as every boxed integer kernel point. -/
theorem primitive_span (m : I → ℕ) (K : Submodule ℝ (I → ℝ)) :
    Submodule.span ℝ (quotientWitnesses m K) = Submodule.span ℝ (primitiveWitnesses m K) := by
  have hall (n : ℕ) (z : I → ℤ) (hn : mass z = n) (hk : realVector z ∈ K)
      (hb : ∀ i, -(m i : ℤ) ≤ z i ∧ z i ≤ (m i : ℤ)) :
      realVector z ∈ Submodule.span ℝ (primitiveWitnesses m K) := by
    induction n using Nat.strong_induction_on generalizing z with
    | ind n ih =>
      by_cases hz : z = 0
      · subst z
        have h : realVector (0 : I → ℤ) = 0 := by funext i; simp [realVector]
        rw [h]
        exact Submodule.zero_mem _
      by_cases hp : primitive K z
      · exact Submodule.subset_span ⟨z,hp,hb,rfl⟩
      have hex : ∃ u, u ≠ 0 ∧ realVector u ∈ K ∧ conformal u z ∧ u ≠ z := by
        by_contra! h
        exact hp ⟨hz,hk,h⟩
      obtain ⟨u,hu,huk,hc,huz⟩ := hex
      have hd : z-u ≠ 0 := fun he => huz (sub_eq_zero.mp he).symm
      have hadd := conformal_mass hc
      have hu_lt : mass u < n := by have := positive_mass hd; omega
      have hd_lt : mass (z-u) < n := by have := positive_mass hu; omega
      have hsub : realVector (z-u) = realVector z - realVector u := by
        funext i
        simp [realVector]
      have hv := ih (mass u) hu_lt u rfl huk (conformal_bounds hc hb)
      have hw := ih (mass (z-u)) hd_lt (z-u) rfl (hsub.symm ▸ K.sub_mem hk huk)
        (conformal_bounds (conformal_sub hc) hb)
      have hsum := Submodule.add_mem _ hw hv
      rwa [hsub, sub_add_cancel] at hsum
  apply le_antisymm <;> apply Submodule.span_le.mpr
  · rintro v ⟨hv,z,hb,hz⟩
    have he : v = realVector z := funext hz
    subst v
    exact hall _ z rfl hv hb
  · rintro v ⟨z,hp,hb,rfl⟩
    exact Submodule.subset_span ⟨hp.2.1, z, hb, fun _ => rfl⟩

def signs (z : I → ℤ) : I → Bool := fun i => decide (0 ≤ z i)

def absolute (z : I → ℤ) : I → ℕ := fun i => (z i).natAbs

theorem conformal_of_signs_le {u z : I → ℤ} (hsgn : signs u = signs z)
    (hab : absolute u ≤ absolute z) : conformal u z := by
  intro i
  have hs : (0 ≤ u i) ↔ (0 ≤ z i) := by
    simpa [signs] using congrFun hsgn i
  have hle : ((u i).natAbs : ℤ) ≤ ((z i).natAbs : ℤ) := by
    exact_mod_cast hab i
  by_cases hp : 0 ≤ z i
  · have hu := hs.mpr hp
    rw [Int.natAbs_of_nonneg hu, Int.natAbs_of_nonneg hp] at hle
    simpa [min_eq_left hp, max_eq_right hp] using And.intro hu hle
  · have hz' : z i ≤ 0 := le_of_not_ge hp
    have hu : u i ≤ 0 := le_of_not_ge (fun h => hp (hs.mp h))
    rw [Int.ofNat_natAbs_of_nonpos hu, Int.ofNat_natAbs_of_nonpos hz'] at hle
    simpa [min_eq_right hz', max_eq_left hz'] using And.intro (neg_le_neg_iff.mp hle) hu

/-- Dickson's lemma in the finitely many sign patterns bounds the primitive list. -/
theorem finite_primitives (K : Submodule ℝ (I → ℝ)) :
    {z | primitive K z}.Finite := by
  classical
  let S (sgn : I → Bool) := {z | primitive K z ∧ signs z = sgn}
  have hfinite (sgn : I → Bool) : (S sgn).Finite := by
    have hct : IsAntichain (· ≤ ·) (absolute '' S sgn) := by
      rintro a ⟨u,hu,rfl⟩ b ⟨z,hz,rfl⟩ hneq hle
      have hc := conformal_of_signs_le (hu.2.trans hz.2.symm) hle
      exact hneq (congrArg absolute (hz.1.2.2 u hu.1.1 hu.1.2.1 hc))
    apply (WellQuasiOrderedLE.finite_of_isAntichain hct).of_finite_image
    intro u hu z hz he
    have hc := conformal_of_signs_le (hu.2.trans hz.2.symm) he.le
    exact hz.1.2.2 u hu.1.1 hu.1.2.1 hc
  apply (Set.finite_iUnion hfinite).subset
  intro z hz
  exact Set.mem_iUnion.mpr ⟨signs z, hz, rfl⟩

theorem matrix_primitive_criterion (m : I → ℕ) (hm : ∀ i, 0 < m i) (Q : Matrix I I ℝ) :
    Submodule.span ℝ {v | blockMatrix m Q *ᵥ v = 0 ∧ ternary v} =
        LinearMap.ker (Matrix.mulVecLin (blockMatrix m Q)) ↔
      Submodule.span ℝ (primitiveWitnesses m (LinearMap.ker (Matrix.mulVecLin Q))) =
        LinearMap.ker (Matrix.mulVecLin Q) := by
  rw [matrix_quotient_criterion m hm Q]
  change Submodule.span ℝ (quotientWitnesses m Q.mulVecLin.ker) = Q.mulVecLin.ker ↔
    Submodule.span ℝ (primitiveWitnesses m Q.mulVecLin.ker) = Q.mulVecLin.ker
  rw [primitive_span]

theorem primitive_cap (m : I → ℕ) (K : Submodule ℝ (I → ℝ)) (B : ℕ)
    (hB : ∀ z, primitive K z → ∀ i, -(B : ℤ) ≤ z i ∧ z i ≤ B) :
    primitiveWitnesses (fun i => min (m i) B) K = primitiveWitnesses m K := by
  ext v
  constructor
  · rintro ⟨z,hz,hbox,rfl⟩
    refine ⟨z,hz,?_,rfl⟩
    intro i
    have hle : (min (m i) B : ℕ) ≤ m i := min_le_left _ _
    have hlei : ((min (m i) B : ℕ) : ℤ) ≤ (m i : ℤ) := by exact_mod_cast hle
    have h := hbox i
    exact ⟨(neg_le_neg hlei).trans h.1, h.2.trans hlei⟩
  · rintro ⟨z,hz,hbox,rfl⟩
    refine ⟨z,hz,?_,rfl⟩
    intro i
    by_cases h : m i ≤ B
    · simpa [min_eq_left h] using hbox i
    · simpa [min_eq_right (le_of_not_ge h)] using hB z hz i

/-- Subject to a bound on the primitive integer kernel vectors, truncating
every class at that bound preserves the complete ternary-basis predicate. -/
theorem matrix_cap (m : I → ℕ) (hm : ∀ i, 0 < m i) (Q : Matrix I I ℝ) (B : ℕ)
    (hpos : 0 < B)
    (hB : ∀ z, primitive (LinearMap.ker (Matrix.mulVecLin Q)) z →
      ∀ i, -(B : ℤ) ≤ z i ∧ z i ≤ B) :
    let mc := fun i => min (m i) B
    (Submodule.span ℝ {v | blockMatrix mc Q *ᵥ v = 0 ∧ ternary v} =
        LinearMap.ker (Matrix.mulVecLin (blockMatrix mc Q))) ↔
    (Submodule.span ℝ {v | blockMatrix m Q *ᵥ v = 0 ∧ ternary v} =
        LinearMap.ker (Matrix.mulVecLin (blockMatrix m Q))) := by
  dsimp
  have hmc (i : I) : 0 < min (m i) B := lt_min (hm i) hpos
  rw [matrix_primitive_criterion _ hmc Q, matrix_primitive_criterion _ hm Q,
    primitive_cap _ _ B hB]



section ActualGraphs

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

def twinSetoid : Setoid V where
  r u v := G.Adj u = G.Adj v
  iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h j => h.trans j⟩

abbrev Classes := Quotient (twinSetoid G)

def classOf (v : V) : Classes G := Quotient.mk _ v

abbrev ClassFiber (i : Classes G) := {v : V // classOf G v = i}

local instance classesFintype : Fintype (Classes G) := Fintype.ofFinite _
local instance classesDecidableEq : DecidableEq (Classes G) := Classical.decEq _
local instance classFiberFintype (i : Classes G) : Fintype (ClassFiber G i) :=
  Fintype.ofFinite _

def classSize (i : Classes G) : ℕ := Fintype.card (ClassFiber G i)

theorem classSize_pos (i : Classes G) : 0 < classSize G i := by
  letI : Nonempty (ClassFiber G i) := ⟨⟨i.out, Quotient.out_eq i⟩⟩
  exact Fintype.card_pos

def reducedGraph : SimpleGraph (Classes G) where
  Adj i j := G.Adj i.out j.out
  symm := ⟨fun _ _ h => G.adj_symm h⟩
  loopless := ⟨fun _ => G.irrefl⟩

local instance reducedGraphDecidable : DecidableRel (reducedGraph G).Adj :=
  fun i j => inferInstanceAs (Decidable (G.Adj i.out j.out))

theorem reducedGraph_mk (u v : V) :
    (reducedGraph G).Adj (classOf G u) (classOf G v) ↔ G.Adj u v := by
  have h₁ : G.Adj (classOf G u).out = G.Adj u :=
    Quotient.exact (Quotient.out_eq (classOf G u))
  have h₂ : G.Adj (classOf G v).out = G.Adj v :=
    Quotient.exact (Quotient.out_eq (classOf G v))
  change G.Adj (classOf G u).out (classOf G v).out ↔ _
  rw [h₁, G.adj_comm, h₂, G.adj_comm]

theorem reducedGraph_no_false_twins {i j : Classes G}
    (h : (reducedGraph G).Adj i = (reducedGraph G).Adj j) : i = j := by
  suffices he : G.Adj i.out = G.Adj j.out by
    exact (Quotient.out_eq i).symm.trans ((Quotient.sound he).trans (Quotient.out_eq j))
  funext v
  apply propext
  have hi := reducedGraph_mk G i.out v
  have hj := reducedGraph_mk G j.out v
  rw [show classOf G i.out = i from Quotient.out_eq i] at hi
  rw [show classOf G j.out = j from Quotient.out_eq j] at hj
  exact hi.symm.trans ((iff_of_eq (congrFun h (classOf G v))).trans hj)

def expandVertices : Vertices (classSize G) ≃ V :=
  (Equiv.sigmaCongrRight fun i => (Fintype.equivFin (ClassFiber G i)).symm).trans
    (Equiv.sigmaFiberEquiv (classOf G))

theorem expandVertices_class (p : Vertices (classSize G)) :
    classOf G (expandVertices G p) = p.1 :=
  ((Fintype.equivFin (ClassFiber G p.1)).symm p.2).property

theorem graph_adjacency_blocks :
    (G.adjMatrix ℝ).submatrix (expandVertices G) (expandVertices G) =
      blockMatrix (classSize G) ((reducedGraph G).adjMatrix ℝ) := by
  ext p q
  have he := reducedGraph_mk G (expandVertices G p) (expandVertices G q)
  rw [expandVertices_class, expandVertices_class] at he
  simp only [Matrix.submatrix_apply, blockMatrix, Matrix.of_apply, SimpleGraph.adjMatrix_apply]
  exact if_congr he.symm rfl rfl

theorem graph_relabel_kernel :
    Submodule.span ℝ {v | G.adjMatrix ℝ *ᵥ v = 0 ∧ ternary v} =
        LinearMap.ker (G.adjMatrix ℝ).mulVecLin ↔
      Submodule.span ℝ {v | blockMatrix (classSize G) ((reducedGraph G).adjMatrix ℝ) *ᵥ v = 0 ∧
        ternary v} = LinearMap.ker (blockMatrix (classSize G) ((reducedGraph G).adjMatrix ℝ)).mulVecLin := by
  classical
  let e := expandVertices G
  let T := LinearEquiv.funCongrLeft ℝ ℝ e
  let A := G.adjMatrix ℝ
  let B := blockMatrix (classSize G) ((reducedGraph G).adjMatrix ℝ)
  have hmul (v : V → ℝ) : B.mulVecLin (T v) = T (A.mulVecLin v) := by
    rw [show B = A.submatrix e e from (graph_adjacency_blocks G).symm]
    change A.submatrix e e *ᵥ (v ∘ e) = (A *ᵥ v) ∘ e
    rw [Matrix.submatrix_mulVec_equiv]
    simp [Function.comp_def]
  have hkernel (v : V → ℝ) : B *ᵥ T v = 0 ↔ A *ᵥ v = 0 := by
    change B.mulVecLin (T v) = 0 ↔ A.mulVecLin v = 0
    rw [hmul v, ← map_zero T]
    exact T.injective.eq_iff
  have hternary (v : V → ℝ) : ternary (T v) ↔ ternary v := by
    constructor
    · intro h q
      obtain ⟨p,rfl⟩ := e.surjective q
      exact h p
    · intro h p
      exact h (e p)
  have hmapKer : (LinearMap.ker A.mulVecLin).map T.toLinearMap = LinearMap.ker B.mulVecLin := by
    ext w
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact (hkernel v).mpr hv
    · intro hw
      obtain ⟨v,rfl⟩ := T.surjective w
      exact ⟨v,(hkernel v).mp hw,rfl⟩
  have hmapSpan :
      (Submodule.span ℝ {v | A *ᵥ v = 0 ∧ ternary v}).map T.toLinearMap =
        Submodule.span ℝ {w | B *ᵥ w = 0 ∧ ternary w} := by
    rw [Submodule.map_span]
    congr 1
    ext w
    constructor
    · rintro ⟨v,⟨hv,ht⟩,rfl⟩
      exact ⟨(hkernel v).mpr hv,(hternary v).mpr ht⟩
    · rintro ⟨hw,ht⟩
      obtain ⟨v,rfl⟩ := T.surjective w
      exact ⟨v,⟨(hkernel v).mp hw,(hternary v).mp ht⟩,rfl⟩
  change Submodule.span ℝ {v | A *ᵥ v = 0 ∧ ternary v} = LinearMap.ker A.mulVecLin ↔
      Submodule.span ℝ {w | B *ᵥ w = 0 ∧ ternary w} = LinearMap.ker B.mulVecLin
  rw [← hmapKer, ← hmapSpan]
  exact (Submodule.map_injective_of_injective T.injective).eq_iff.symm

/-- The class-size-bounded kernel of the actual false-twin quotient decides
ternary generation of the adjacency kernel of every finite simple graph. -/
theorem false_twin_criterion :
    Submodule.span ℝ {v | G.adjMatrix ℝ *ᵥ v = 0 ∧ ternary v} =
        LinearMap.ker (G.adjMatrix ℝ).mulVecLin ↔
      Submodule.span ℝ {z | (reducedGraph G).adjMatrix ℝ *ᵥ z = 0 ∧ boxed (classSize G) z} =
        LinearMap.ker ((reducedGraph G).adjMatrix ℝ).mulVecLin :=
  (graph_relabel_kernel G).trans
    (matrix_quotient_criterion (classSize G) (classSize_pos G) ((reducedGraph G).adjMatrix ℝ))


/-- Exact all-graph recognition by the primitive vectors of the reduced
quotient that fit in the class-size box. -/
theorem false_twin_primitive_criterion :
    Submodule.span ℝ {v | G.adjMatrix ℝ *ᵥ v = 0 ∧ ternary v} =
        LinearMap.ker (G.adjMatrix ℝ).mulVecLin ↔
      Submodule.span ℝ (primitiveWitnesses (classSize G)
        (LinearMap.ker ((reducedGraph G).adjMatrix ℝ).mulVecLin)) =
        LinearMap.ker ((reducedGraph G).adjMatrix ℝ).mulVecLin :=
  (graph_relabel_kernel G).trans
    (matrix_primitive_criterion (classSize G) (classSize_pos G) ((reducedGraph G).adjMatrix ℝ))

def preservedVertices (B : ℕ) : Vertices (fun i => min (classSize G i) B) ↪ V where
  toFun p := expandVertices G ⟨p.1, Fin.castLE (min_le_left _ _) p.2⟩
  inj' := by
    intro p q hp
    have he := (expandVertices G).injective hp
    rcases p with ⟨i,a⟩
    rcases q with ⟨j,b⟩
    have hij : i = j := congrArg Sigma.fst he
    subst j
    have hv := (Fin.castLE_injective (min_le_left (classSize G i) B))
      (heq_iff_eq.mp (Sigma.mk.inj he).2)
    exact congrArg (Sigma.mk i) hv

local instance truncatedGraphDecidable (B : ℕ) :
    DecidableRel (G.comap (preservedVertices G B)).Adj :=
  fun i j => inferInstanceAs (Decidable (G.Adj (preservedVertices G B i) (preservedVertices G B j)))

theorem truncated_adjacency_blocks (B : ℕ) :
    (G.comap (preservedVertices G B)).adjMatrix ℝ =
      blockMatrix (fun i => min (classSize G i) B) ((reducedGraph G).adjMatrix ℝ) := by
  ext p q
  have he := reducedGraph_mk G (preservedVertices G B p) (preservedVertices G B q)
  change (reducedGraph G).Adj (classOf G (expandVertices G ⟨p.1, Fin.castLE (min_le_left _ _) p.2⟩))
    (classOf G (expandVertices G ⟨q.1, Fin.castLE (min_le_left _ _) q.2⟩)) ↔ _ at he
  rw [expandVertices_class, expandVertices_class] at he
  simp only [SimpleGraph.adjMatrix_apply, blockMatrix, Matrix.of_apply]
  exact if_congr he.symm rfl rfl

/-- Taking an induced restriction with bounded class sizes preserves the
original graph predicate when the published primitive-coordinate bound applies. -/
theorem false_twin_induced_cap (B : ℕ) (hpos : 0 < B)
    (hB : ∀ z, primitive (LinearMap.ker ((reducedGraph G).adjMatrix ℝ).mulVecLin) z →
      ∀ i, -(B : ℤ) ≤ z i ∧ z i ≤ B) :
    let H := G.comap (preservedVertices G B)
    (Submodule.span ℝ {v | H.adjMatrix ℝ *ᵥ v = 0 ∧ ternary v} =
      LinearMap.ker (H.adjMatrix ℝ).mulVecLin) ↔
    (Submodule.span ℝ {v | G.adjMatrix ℝ *ᵥ v = 0 ∧ ternary v} =
      LinearMap.ker (G.adjMatrix ℝ).mulVecLin) := by
  dsimp
  rw [truncated_adjacency_blocks]
  exact (matrix_cap (classSize G) (classSize_pos G) ((reducedGraph G).adjMatrix ℝ)
    B hpos hB).trans (graph_relabel_kernel G).symm

end ActualGraphs

end TwinQuotient
