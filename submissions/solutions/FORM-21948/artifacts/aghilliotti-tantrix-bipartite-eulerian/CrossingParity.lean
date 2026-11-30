import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.List.Basic
import Mathlib.Tactic

open scoped BigOperators

namespace Tantrix

def alternating : List Bool → Bool
  | [false, true, false, true] => true
  | [true, false, true, false] => true
  | _ => false

/-- After cutting just before the swapped positions, the other two endpoints
have either of the possible relative orders. -/
theorem swapped_chords_toggle {a b : Bool} (hne : a ≠ b) :
    alternating [true, false, a, b] = !(alternating [false, true, a, b]) := by
  cases a <;> cases b <;> simp_all [alternating]

/-- Projecting to a pair that omits one of the swapped labels leaves the word fixed. -/
theorem filtered_swap {α β : Type*} (f : α → Option β) (u v : List α) {a b : α}
    (omitted : f a = none ∨ f b = none) :
    (u ++ a :: b :: v).filterMap f = (u ++ b :: a :: v).filterMap f := by
  rcases omitted with ha | hb
  · cases hb : f b <;> simp [List.filterMap_append, ha, hb]
  · cases ha : f a <;> simp [List.filterMap_append, ha, hb]

def indicator (b : Bool) : ℕ := if b then 1 else 0

theorem one_flip_changes_sum_parity {ι : Type*} [DecidableEq ι]
    (pairs : Finset ι) (before after : ι → Bool) {p : ι}
    (hp : p ∈ pairs) (flip : after p = !before p)
    (same : ∀ i ∈ pairs, i ≠ p → after i = before i) :
    (∑ i ∈ pairs, indicator (before i)) % 2 ≠
      (∑ i ∈ pairs, indicator (after i)) % 2 := by
  have hsum : (∑ i ∈ pairs.erase p, indicator (after i)) =
      ∑ i ∈ pairs.erase p, indicator (before i) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [same i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi)]
  rw [← Finset.sum_erase_add pairs (fun i => indicator (before i)) hp,
    ← Finset.sum_erase_add pairs (fun i => indicator (after i)) hp, hsum, flip]
  cases before p <;> simp only [Bool.not_false, Bool.not_true, indicator, Bool.false_eq_true,
    ite_false, ite_true, Nat.add_zero] <;> omega

end Tantrix

#print axioms Tantrix.swapped_chords_toggle
#print axioms Tantrix.filtered_swap
#print axioms Tantrix.one_flip_changes_sum_parity
