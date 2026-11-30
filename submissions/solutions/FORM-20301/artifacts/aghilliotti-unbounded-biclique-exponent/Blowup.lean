import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-! The bipartite blowup step. The existence and size of the finite-field graph
family are proved by the Bézout and Lang–Weil arguments in SOLUTION.md. -/

namespace BalancedBiclique

variable {L R : Type*} [DecidableEq L] [DecidableEq R]

/-- Every left vertex in `A` is adjacent to every right vertex in `B`. -/
def biclique (adj : L → R → Prop) (A : Finset L) (B : Finset R) : Prop :=
  ∀ x ∈ A, ∀ y ∈ B, adj x y

private theorem projection_capacity {α : Type*} [DecidableEq α] {w : ℕ}
    (U : Finset (α × Fin w)) : U.card ≤ (U.image Prod.fst).card * w := by
  have incl : U ⊆ (U.image Prod.fst) ×ˢ (Finset.univ : Finset (Fin w)) := by
    intro u hu
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem Prod.fst hu, Finset.mem_univ _⟩
  simpa [Finset.card_product] using Finset.card_le_card incl

private theorem projects_biclique (adj : L → R → Prop) {s t : ℕ}
    (A : Finset (L × Fin t)) (B : Finset (R × Fin s))
    (h : biclique (fun x y => adj x.1 y.1) A B) :
    biclique adj (A.image Prod.fst) (B.image Prod.fst) := by
  intro x hx y hy
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
  exact h a ha b hb

private theorem left_projection_large {s t : ℕ} (t_pos : 0 < t)
    (A : Finset (L × Fin t)) (hlarge : s * t ≤ A.card) :
    s ≤ (A.image Prod.fst).card := by
  by_contra! hsmall
  exact (not_lt_of_ge (hlarge.trans (projection_capacity A)))
    (Nat.mul_lt_mul_of_pos_right hsmall t_pos)

private theorem right_projection_large {s t : ℕ} (s_pos : 0 < s)
    (B : Finset (R × Fin s)) (hlarge : s * t ≤ B.card) :
    t ≤ (B.image Prod.fst).card := by
  apply left_projection_large s_pos B
  rwa [Nat.mul_comm]

/-- Both orientations of a forbidden balanced biclique project to a forbidden
orientation in the base bipartite graph. -/
theorem no_extension (adj : L → R → Prop) {s t : ℕ} (s_pos : 0 < s) (t_pos : 0 < t)
    (left_cap : ∀ A B, biclique adj A B → s ≤ A.card → B.card ≤ t)
    (right_cap : ∀ A B, biclique adj A B → t ≤ B.card → A.card ≤ s)
    (A : Finset (L × Fin t)) (B : Finset (R × Fin s))
    (ha : s * t ≤ A.card) (hb : s * t ≤ B.card)
    (he : biclique (fun x y => adj x.1 y.1) A B) :
    A.card = s * t ∧ B.card = s * t := by
  have base_edges := projects_biclique adj A B he
  have al := left_projection_large t_pos A ha
  have bl := right_projection_large s_pos B hb
  have bc := left_cap _ _ base_edges al
  have ac := right_cap _ _ base_edges bl
  constructor
  · exact le_antisymm ((projection_capacity A).trans (Nat.mul_le_mul_right t ac)) ha
  · rw [Nat.mul_comm s t]
    exact le_antisymm ((projection_capacity B).trans (Nat.mul_le_mul_right s bc))
      (by rwa [Nat.mul_comm])

omit [DecidableEq L] [DecidableEq R] in
/-- All clones of a saturated pair form one balanced biclique. -/
theorem clone_saturated (adj : L → R → Prop) (A : Finset L) (B : Finset R)
    {s t : ℕ} (ha : A.card = s) (hb : B.card = t) (he : biclique adj A B) :
    let A' := A ×ˢ (Finset.univ : Finset (Fin t))
    let B' := B ×ˢ (Finset.univ : Finset (Fin s))
    A'.card = s * t ∧ B'.card = s * t ∧ biclique (fun x y => adj x.1 y.1) A' B' := by
  refine ⟨by simp [Finset.card_product, ha], by simp [Finset.card_product, hb, Nat.mul_comm], ?_⟩
  intro x hx y hy
  exact he x.1 (Finset.mem_product.mp hx).1 y.1 (Finset.mem_product.mp hy).1

end BalancedBiclique
