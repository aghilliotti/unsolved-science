import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Logic.Relation

open Relation
open scoped BigOperators

namespace PositiveMargin

variable {E V : Type*}

abbrev Table (E : Type*) := E → ℕ
abbrev Moves (E : Type*) := Set (Table E × Table E)

def Step (M : Moves E) (x y : Table E) : Prop :=
  ∃ u v, (u,v) ∈ M ∧ ∃ p, x = u+p ∧ y = v+p

def Covered (incident : V → E → Prop) (x : Table E) (w : V) : Prop :=
  ∃ e, incident w e ∧ x e > 0

def Positive (incident : V → E → Prop) (x : Table E) : Prop :=
  ∀ w, Covered incident x w

def PositiveStep (incident : V → E → Prop) (M : Moves E) (x y : Table E) : Prop :=
  Positive incident x ∧ Step M x y

def marker [DecidableEq E] (edges : Finset E) : Table E :=
  fun e ↦ if e ∈ edges then 1 else 0

def OutsideCoveredOn (incident : V → E → Prop) (u : Table E) (edges : Finset E) : Prop :=
  ∀ w, ¬ Covered incident u w → ∃ e ∈ edges, incident w e

noncomputable def uncovered [Fintype V] (incident : V → E → Prop) (u : Table E) : Finset V := by
  classical
  exact Finset.univ.filter fun w ↦ ¬ Covered incident u w

theorem step_translate {M : Moves E} {x y : Table E} (ha : Step M x y) (r : Table E) :
    Step M (x+r) (y+r) := by
  obtain ⟨u, v, huv, p, rfl, rfl⟩ := ha
  exact ⟨u, v, huv, p+r, add_assoc _ _ _, add_assoc _ _ _⟩

theorem path_translate {M : Moves E} {x y : Table E}
    (path : ReflTransGen (Step M) x y) (r : Table E) :
    ReflTransGen (Step M) (x+r) (y+r) := by
  induction path with
  | refl => exact .refl
  | tail _ next ih => exact ih.tail (step_translate next r)

theorem marker_sum [DecidableEq E] [Fintype E] (edges : Finset E) :
    (∑ e, marker edges e) = edges.card := by
  classical
  simp [marker]

theorem choose_small_padding [DecidableEq E] [Fintype V]
    (incident : V → E → Prop) (u p : Table E) (positive : Positive incident (u+p)) :
    ∃ edges : Finset E,
      (∀ e, marker edges e ≤ p e) ∧
      OutsideCoveredOn incident u edges ∧
      edges.card ≤ (uncovered incident u).card := by
  classical
  let U := uncovered incident u
  have some_edge (w : ↥U) : ∃ e, incident w.val e ∧ p e > 0 := by
    obtain ⟨e, he, hnonzero⟩ := positive w.val
    have hmissing : ¬ Covered incident u w.val := (Finset.mem_filter.mp w.property).2
    have hz : u e = 0 := by
      by_contra! h
      exact hmissing ⟨e, he, Nat.pos_of_ne_zero h⟩
    exact ⟨e, he, by simpa [hz] using hnonzero⟩
  let select (w : ↥U) : E := Classical.choose (some_edge w)
  have selected (w : ↥U) : incident w.val (select w) ∧ p (select w) > 0 :=
    Classical.choose_spec (some_edge w)
  let edges := U.attach.image select
  refine ⟨edges, ?_, ?_, ?_⟩
  · intro e
    unfold marker
    split
    · rename_i he
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp he
      exact (selected v).2
    · exact Nat.zero_le _
  · intro w h
    have hw : w ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
    let w' : ↥U := ⟨w, hw⟩
    exact ⟨select w', Finset.mem_image_of_mem select (Finset.mem_attach U w'), (selected w').1⟩
  · exact (Finset.card_image_le (s := U.attach) (f := select)).trans_eq Finset.card_attach

theorem replace_step [DecidableEq E] [Fintype V] {base full : Moves E}
    (incident : V → E → Prop)
    (test : ∀ u v, (u,v) ∈ full → ∀ edges : Finset E,
      OutsideCoveredOn incident u edges →
      edges.card ≤ (uncovered incident u).card →
      ReflTransGen (Step base) (u + marker edges) (v + marker edges))
    {x y : Table E} (h : PositiveStep incident full x y) :
    ReflTransGen (Step base) x y := by
  classical
  obtain ⟨positive, u, v, huv, p, rfl, rfl⟩ := h
  obtain ⟨edges, below, covers, size⟩ := choose_small_padding incident u p positive
  have hsum : marker edges + (p - marker edges) = p := by
    funext e
    change marker edges e + (p e - marker edges e) = p e
    have := below e
    omega
  simpa only [add_assoc, hsum] using
    path_translate (test u v huv edges covers size) (p - marker edges)

/-- Finite padded probes suffice to replace every positive path using full moves. -/
theorem replace_path [DecidableEq E] [Fintype V] {base full : Moves E}
    (incident : V → E → Prop)
    (test : ∀ u v, (u,v) ∈ full → ∀ edges : Finset E,
      OutsideCoveredOn incident u edges →
      edges.card ≤ (uncovered incident u).card →
      ReflTransGen (Step base) (u + marker edges) (v + marker edges))
    {x y : Table E} (h : ReflTransGen (PositiveStep incident full) x y) :
    ReflTransGen (Step base) x y := by
  classical
  induction h with
  | refl => exact .refl
  | tail _ next ih => exact ih.trans (replace_step incident test next)

end PositiveMargin
