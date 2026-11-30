import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace GabrielCounting

abbrev Point := ℝ × ℝ

def dot (x y : Point) : ℝ := x.1*y.1 + x.2*y.2

def distSq (x y : Point) : ℝ := (x.1-y.1)^2 + (x.2-y.2)^2

noncomputable def midpoint (x y : Point) : Point := ((x.1+y.1)/2, (x.2+y.2)/2)

def displacement (x y : Point) : Point := (x.1-y.1, x.2-y.2)

/-- Exact equivalence between the open diameter disk and the linearized predicate. -/
theorem inside_diameter_disk (q y x : Point) :
    distSq x (midpoint q y) < distSq q y / 4 ↔
      0 < dot (displacement x q) (displacement y x) := by
  have h :
      distSq q y / 4 - distSq x (midpoint q y) =
        dot (displacement x q) (displacement y x) := by
    unfold distSq midpoint dot displacement
    dsimp
    ring
  rw [← h]
  exact sub_pos.symm

/-- A vertex that passes both strict exterior tests is the unique nearest
point whenever its supporting cone inequality holds on the polygon. -/
theorem projection_is_unique (q x y : Point)
    (h : dot (displacement q x) (displacement y x) ≤ 0)
    (hne : y ≠ x) : distSq q x < distSq q y := by
  have hp : 0 < distSq y x := by
    rcases x with ⟨a,b⟩
    rcases y with ⟨c,d⟩
    simp only [distSq]
    by_contra! h0
    have h1 : c = a := by nlinarith [sq_nonneg (c-a), sq_nonneg (d-b)]
    have h2 : d = b := by nlinarith [sq_nonneg (c-a), sq_nonneg (d-b)]
    exact hne (Prod.ext h1 h2)
  have he :
      distSq q y - distSq q x =
        distSq y x - 2*dot (displacement q x) (displacement y x) := by
    unfold distSq dot displacement
    dsimp
    ring
  linarith

def bit (p : Prop) [Decidable p] : ℤ := if p then 1 else 0

/-- The complement correction for the two weak tests at a vertex. -/
theorem weak_tests_formula (p q : Prop) [Decidable p] [Decidable q]
    [Decidable (p ∧ q)] [Decidable (¬p ∧ ¬q)] :
    bit (p ∧ q) = bit p + bit q - 1 + bit (¬p ∧ ¬q) := by
  by_cases h₁ : p <;> by_cases h₂ : q <;> simp [bit, h₁, h₂]

/-- The two halfplane tests for one edge give exactly its closed strip. -/
theorem edge_strip_formula (a b : ℝ) (hab : b < a) :
    bit (0 ≤ a ∧ b ≤ 0) = bit (0 ≤ a) + bit (b ≤ 0) - 1 := by
  by_cases h₁ : 0 ≤ a <;> by_cases h₂ : b ≤ 0
  · simp [bit, h₁, h₂]
  · simp [bit, h₁, h₂]
  · simp [bit, h₁, h₂]
  · exfalso
    linarith

/-- Sum the local rules using the cyclic permutation that takes incoming
edges to their corresponding outgoing-edge indices. -/
theorem vertex_to_strip {I : Type*} [Fintype I] (cycle : I ≃ I)
    (a b : I → ℝ) (h : ∀ i, b i < a i) :
    (∑ i, bit (0 ≤ a i ∧ b (cycle i) ≤ 0)) =
      (∑ i, bit (0 ≤ a i ∧ b i ≤ 0)) +
      (∑ i, bit (a i < 0 ∧ 0 < b (cycle i))) := by
  have hlocal (i : I) :
      bit (0 ≤ a i ∧ b (cycle i) ≤ 0) =
        bit (0 ≤ a i) + bit (b (cycle i) ≤ 0) - 1 +
          bit (a i < 0 ∧ 0 < b (cycle i)) := by
    simpa only [not_le] using weak_tests_formula (0 ≤ a i) (b (cycle i) ≤ 0)
  have hshuffle : (∑ i, bit (b (cycle i) ≤ 0)) = ∑ i, bit (b i ≤ 0) :=
    Equiv.sum_comp cycle (fun i => bit (b i ≤ 0))
  simp_rw [hlocal, edge_strip_formula _ _ (h _), Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  simp_rw [Finset.sum_add_distrib]
  rw [hshuffle]

end GabrielCounting
