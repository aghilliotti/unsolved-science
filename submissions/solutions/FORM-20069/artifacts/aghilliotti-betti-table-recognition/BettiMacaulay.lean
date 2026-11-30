import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Tactic

open scoped BigOperators

namespace BettiMacaulay

open MvPolynomial

variable {σ K ι : Type*} [CommRing K]

/-- Extract the prescribed homogeneous part when one factor is homogeneous. -/
theorem component_mul (a g : MvPolynomial σ K) (d N : ℕ)
    (hg : g.IsHomogeneous d) :
    homogeneousComponent N (a * g) =
      if d ≤ N then homogeneousComponent (N - d) a * g else 0 := by
  induction a using MvPolynomial.induction_on' with
  | monomial e c =>
    rw [homogeneousComponent_of_mem ((isHomogeneous_monomial c rfl).mul hg),
      homogeneousComponent_of_mem (isHomogeneous_monomial c rfl)]
    by_cases h : d ≤ N
    · have heq : N = e.degree + d ↔ N - d = e.degree := by omega
      rw [ite_eq_left h, if_congr heq rfl rfl]
      split <;> simp
    · have hne : N ≠ e.degree + d := by omega
      simp [h, hne]
  | add a b ha hb =>
    by_cases h : d ≤ N
    · simpa [h, add_mul, map_add] using congrArg₂ (· + ·) ha hb
    · simpa [h, add_mul, map_add] using congrArg₂ (· + ·) ha hb

/-- The degree-compatible monomial multiples used as Macaulay matrix columns. -/
def columns (g : ι → MvPolynomial σ K) (d : ι → ℕ) (N : ℕ) :
    Set (MvPolynomial σ K) :=
  {f | ∃ j e : _, e.degree + d j = N ∧ f = monomial e (1 : K) * g j}

/-- The degree component of the ideal is spanned over the coefficient ring
by the degree-compatible monomial multiples of its homogeneous generators. -/
theorem degree_piece [Fintype ι] (g : ι → MvPolynomial σ K) (d : ι → ℕ)
    (hg : ∀ j, (g j).IsHomogeneous (d j)) {N : ℕ} {p : MvPolynomial σ K}
    (hp : p.IsHomogeneous N) :
    p ∈ Ideal.span (Set.range g) ↔ p ∈ Submodule.span K (columns g d N) := by
  classical
  constructor
  · intro h
    obtain ⟨a, ha⟩ := Ideal.mem_span_range_iff_exists_fun.mp h
    rw [← homogeneousComponent_eq_self hp, ← ha, map_sum]
    apply Submodule.sum_mem
    intro j hj
    change homogeneousComponent N (a j * g j) ∈ _
    rw [component_mul _ _ _ _ (hg j)]
    split
    next hd =>
      rw [homogeneousComponent_apply, Finset.sum_mul]
      apply Submodule.sum_mem
      intro e he
      have heq : e.degree + d j = N := by
        have := (Finset.mem_filter.mp he).2
        omega
      have he_smul : monomial e ((a j).coeff e) =
          (a j).coeff e • monomial e (1 : K) := by
        rw [smul_monomial]
        simp
      rw [he_smul, smul_mul_assoc]
      apply Submodule.smul_mem
      apply Submodule.subset_span
      exact ⟨j, e, heq, rfl⟩
    next hd => exact Submodule.zero_mem _
  · intro hp
    change p ∈ ((Ideal.span (Set.range g)).restrictScalars K : Submodule K _)
    apply Submodule.span_le.mpr ?_ hp
    rintro _ ⟨j, e, he, rfl⟩
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)

/-- The whole degree piece of the homogeneous ideal if and only if the
Macaulay columns span the degree target. -/
theorem complete_degree [Fintype ι] (g : ι → MvPolynomial σ K) (d : ι → ℕ)
    (hg : ∀ j, (g j).IsHomogeneous (d j)) (N : ℕ) :
    Submodule.span K (columns g d N) = homogeneousSubmodule σ K N ↔
      ∀ p : MvPolynomial σ K, p.IsHomogeneous N → p ∈ Ideal.span (Set.range g) := by
  constructor
  · intro h p hp
    apply (degree_piece g d hg hp).mpr
    rw [h]
    exact hp
  · intro h
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨j, e, hd, rfl⟩
      rw [← hd]
      exact (isHomogeneous_monomial 1 rfl).mul (hg j)
    · intro p hp
      exact (degree_piece g d hg hp).mp (h p hp)

open Finsupp

/-- Pure powers attain the uniform vanishing threshold exactly. -/
theorem pure_powers_sharp [Nontrivial K] {n D : ℕ} (hD : 0 < D) :
    let g : Fin n → MvPolynomial (Fin n) K := fun j => monomial (single j D) 1
    let p : MvPolynomial (Fin n) K := monomial (∑ j : Fin n, single j (D - 1)) 1
    p.IsHomogeneous (n * (D - 1)) ∧ p ∉ Ideal.span (Set.range g) := by
  classical
  dsimp
  have hcoords (j : Fin n) : (∑ a : Fin n, single a (D - 1)) j = D - 1 := by
    simp only [Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  constructor
  · apply isHomogeneous_monomial
    simp only [Finsupp.degree_eq_sum, hcoords, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
  · rw [show Set.range (fun j : Fin n =>
        (monomial (single j D) (1 : K))) =
        (fun e => monomial e (1 : K)) '' Set.range (fun j : Fin n => single j D) by
          ext q
          simp]
    intro hp
    obtain ⟨e, ⟨j, rfl⟩, hle⟩ :=
      (mem_ideal_span_monomial_image.mp hp) (∑ j : Fin n, single j (D - 1))
        (by simp [MvPolynomial.mem_support_iff])
    have hj := hle j
    rw [Finsupp.single_eq_same, hcoords] at hj
    omega

/-- Every higher homogeneous degree is in the pure-power ideal. -/
theorem pure_powers_complete {n D N : ℕ} (hN : n * (D - 1) < N)
    {p : MvPolynomial (Fin n) K} (hp : p.IsHomogeneous N) :
    p ∈ Ideal.span (Set.range (fun j : Fin n => monomial (single j D) (1 : K))) := by
  classical
  rw [show Set.range (fun j : Fin n => monomial (single j D) (1 : K)) =
      (fun e => monomial e (1 : K)) '' Set.range (fun j : Fin n => single j D) by
        ext q
        simp]
  apply mem_ideal_span_monomial_image.mpr
  intro e he
  have hdegree : e.degree = N := by
    by_contra h
    exact (MvPolynomial.mem_support_iff.mp he) (hp.coeff_eq_zero h)
  have hsome : ∃ j, D ≤ e j := by
    by_contra! h
    have hsum : ∑ j, e j ≤ ∑ _j : Fin n, (D - 1) :=
      Finset.sum_le_sum fun j _ => by have := h j; omega
    rw [Finsupp.degree_eq_sum] at hdegree
    have hconst : (∑ _j : Fin n, (D - 1)) = n * (D - 1) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
    rw [hdegree, hconst] at hsum
    exact (not_le_of_gt hN) hsum
  obtain ⟨j, hj⟩ := hsome
  refine ⟨single j D, ⟨j, rfl⟩, fun a => ?_⟩
  by_cases ha : j = a
  · simpa [ha] using hj
  · simp [ha]

end BettiMacaulay
