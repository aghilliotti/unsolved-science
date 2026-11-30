import Mathlib.Data.Set.Basic
import Mathlib.Data.Finset.Card

/-!
  Local lemmas for the free-neighbor matching algorithm.
  The manuscript supplies the Gallai–Edmonds decomposition and the max-flow reduction.
-/

namespace FreeNeighborPairing

variable {V : Type*}

def freeProfile (adj : V → V → Prop) (covered : V → Prop) (mate : V → V)
    (u : V) : Set V :=
  {x | covered x ∧ adj u x ∧ ¬adj u (mate x)}

theorem profile_decomposition
    (adj : V → V → Prop) (covered : V → Prop) (mate : V → V)
    (A H : Set V) (u : V)
    (neighbor_scope : ∀ x, adj u x → x ∈ A ∨ x ∈ H)
    (separator_covered : ∀ x ∈ A, covered x)
    (partner_outside : ∀ x ∈ A, mate x ∉ A ∧ mate x ∉ H) :
    freeProfile adj covered mate u =
      ({x | adj u x} ∩ A) ∪ (freeProfile adj covered mate u ∩ H) := by
  ext x
  constructor
  · intro h
    have hx : covered x ∧ adj u x ∧ ¬adj u (mate x) := h
    rcases neighbor_scope x hx.2.1 with ha | hh
    · exact Or.inl ⟨hx.2.1, ha⟩
    · exact Or.inr ⟨h, hh⟩
  · rintro (⟨hux, hxA⟩ | ⟨hx, _⟩)
    · refine ⟨separator_covered x hxA, hux, ?_⟩
      intro hp
      rcases neighbor_scope (mate x) hp with pA | pH
      · exact (partner_outside x hxA).1 pA
      · exact (partner_outside x hxA).2 pH
    · exact hx

theorem internal_free_neighbor_separates
    (adj : V → V → Prop) (covered : V → Prop) (mate : V → V)
    (u v : V) (H : Set V)
    (private_neighbor : ∃ x ∈ H, x ∈ freeProfile adj covered mate u)
    (other_has_no_neighbor : ∀ x ∈ H, ¬adj v x) :
    freeProfile adj covered mate u ≠ freeProfile adj covered mate v := by
  rintro heq
  obtain ⟨x, hxH, hxu⟩ := private_neighbor
  have hxv : x ∈ freeProfile adj covered mate v := heq ▸ hxu
  have h : covered x ∧ adj v x ∧ ¬adj v (mate x) := hxv
  exact other_has_no_neighbor x hxH h.2.1

variable {I P Label : Type*} [DecidableEq I] [DecidableEq P] [DecidableEq Label]

def classSize (active : Finset I) (profile : I → P) (p : P) : Nat :=
  (active.filter fun i => profile i = p).card

theorem replacement_preserves_cap
    (active : Finset I) (profile : I → P) (i : I) (newProfile : P) (h : Nat)
    (hpos : 0 < h) (fresh : ∀ j ∈ active, j ≠ i → profile j ≠ newProfile)
    (old_cap : ∀ p, classSize active profile p ≤ h) :
    ∀ p, classSize active (fun j => if j = i then newProfile else profile j) p ≤ h := by
  intro p
  by_cases hp : p = newProfile
  · subst p
    have hsubset : active.filter (fun j => (if j = i then newProfile else profile j) =
        newProfile) ⊆ {i} := by
      intro j hj
      rw [Finset.mem_singleton]
      by_contra hji
      obtain ⟨hjA, hjp⟩ := Finset.mem_filter.mp hj
      simp only [ite_eq_right hji] at hjp
      exact fresh j hjA hji hjp
    exact le_trans (Finset.card_le_card hsubset) (by simpa using Nat.succ_le_of_lt hpos)
  · have hsubset : active.filter (fun j => (if j = i then newProfile else profile j) = p) ⊆
        active.filter (fun j => profile j = p) := by
      intro j hj
      obtain ⟨hjA, hjp⟩ := Finset.mem_filter.mp hj
      by_cases hji : j = i
      · simp only [ite_eq_left hji] at hjp
        exact (hp hjp.symm).elim
      · exact Finset.mem_filter.mpr ⟨hjA, by simpa only [ite_eq_right hji] using hjp⟩
    exact le_trans (Finset.card_le_card hsubset) (old_cap p)

omit [DecidableEq I] in
theorem equal_partitions_equal_class_sizes
    (active : Finset I) (profile : I → P) (tag : I → Label) (i : I) (hi : i ∈ active)
    (compare : ∀ a ∈ active, ∀ b ∈ active, profile a = profile b ↔ tag a = tag b) :
    classSize active profile (profile i) = classSize active tag (tag i) := by
  unfold classSize
  congr 1
  ext j
  simp only [Finset.mem_filter]
  exact and_congr_right (fun hj => compare j hj i hi)

theorem all_separator_slots_full
    (numberOfComponents numberOfSeparatorVertices deficiency separatorUsed labelsUsed : Nat)
    (count : numberOfComponents = numberOfSeparatorVertices + deficiency)
    (full : separatorUsed + labelsUsed = numberOfComponents)
    (sep_cap : separatorUsed ≤ numberOfSeparatorVertices)
    (label_cap : labelsUsed ≤ deficiency) :
    separatorUsed = numberOfSeparatorVertices ∧ labelsUsed = deficiency := by
  omega

end FreeNeighborPairing
