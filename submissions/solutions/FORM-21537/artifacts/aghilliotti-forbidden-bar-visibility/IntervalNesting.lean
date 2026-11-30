import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic

namespace ForbiddenBarVisibility

/-- Seven witnesses are numbered from farthest to nearest the side with
more centers. A left or right sight line permits at most one closer
witness interval extending to that coordinate. -/
theorem two_containing_intervals {X : Type*} [LinearOrder X]
    (a b u v : Fin 7 → X)
    (left_mem : ∀ i, a i ≤ u i) (right_mem : ∀ i, v i ≤ b i)
    (left_bound : ∀ i, ((Finset.univ.filter fun j : Fin 7 =>
      i < j ∧ a j ≤ u i).card ≤ 1))
    (right_bound : ∀ i, ((Finset.univ.filter fun j : Fin 7 =>
      i < j ∧ v i ≤ b j).card ≤ 1)) :
    ∃ j : Fin 7, (1 : Fin 7) < j ∧
      (a 0 ≤ a j ∧ b j ≤ b 0) ∧ (a 1 ≤ a j ∧ b j ≤ b 1) := by
  classical
  let closer (i : Fin 7) := Finset.univ.filter fun j : Fin 7 => i < j
  let good (i : Fin 7) := Finset.univ.filter fun j : Fin 7 =>
    i < j ∧ u i < a j ∧ b j < v i
  have estimate (i : Fin 7) : (closer i).card ≤ (good i).card + 2 := by
    let left := Finset.univ.filter fun j : Fin 7 => i < j ∧ a j ≤ u i
    let right := Finset.univ.filter fun j : Fin 7 => i < j ∧ v i ≤ b j
    have incl : closer i ⊆ good i ∪ left ∪ right := by
      intro j hj
      have hij : i < j := by simpa [closer] using hj
      simp only [Finset.mem_union, good, left, right,
        Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hl : a j ≤ u i
      · exact Or.inl (Or.inr ⟨hij, hl⟩)
      by_cases hr : v i ≤ b j
      · exact Or.inr ⟨hij, hr⟩
      exact Or.inl (Or.inl ⟨hij, lt_of_not_ge hl, lt_of_not_ge hr⟩)
    have h0 := Finset.card_le_card incl
    have h1 := Finset.card_union_le (good i ∪ left) right
    have h2 := Finset.card_union_le (good i) left
    have h3 : left.card ≤ 1 := left_bound i
    have h4 : right.card ≤ 1 := right_bound i
    omega
  have c0 : (closer 0).card = 6 := by
    change (Finset.univ.filter fun j : Fin 7 => (0 : Fin 7) < j).card = _
    decide
  have c1 : (closer 1).card = 5 := by
    change (Finset.univ.filter fun j : Fin 7 => (1 : Fin 7) < j).card = _
    decide
  have hu : good 0 ∪ good 1 ⊆ closer 0 := by
    intro j hj
    rcases Finset.mem_union.mp hj with h | h
    · simpa [good, closer] using (Finset.mem_filter.mp h).2.1
    · have hj' := (Finset.mem_filter.mp h).2.1
      simpa [closer] using (show (0 : Fin 7) < j by omega)
  have h := Finset.card_union_add_card_inter (good 0) (good 1)
  have hub := Finset.card_le_card hu
  have h0 := estimate 0
  have h1 := estimate 1
  have hi : 0 < (good 0 ∩ good 1).card := by omega
  obtain ⟨j, hj⟩ := Finset.card_pos.mp hi
  obtain ⟨hj0, hj1⟩ := Finset.mem_inter.mp hj
  have g0 := (Finset.mem_filter.mp hj0).2
  have g1 := (Finset.mem_filter.mp hj1).2
  exact ⟨j, g1.1,
    ⟨(left_mem 0).trans g0.2.1.le, g0.2.2.le.trans (right_mem 0)⟩,
    ⟨(left_mem 1).trans g1.2.1.le, g1.2.2.le.trans (right_mem 1)⟩⟩

end ForbiddenBarVisibility
