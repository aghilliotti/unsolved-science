import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic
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

namespace PositiveMargin

section FiniteSupportGraph

variable {R C : Type*} [DecidableEq R] [DecidableEq C] [Fintype R] [Fintype C]
variable (allowed : R → C → Bool)

abbrev Cell := {p : R × C // allowed p.1 p.2 = true}

def incident : R ⊕ C → Cell allowed → Prop
  | .inl r, e => e.val.1 = r
  | .inr c, e => e.val.2 = c

instance decidableIncident (v : R ⊕ C) (e : Cell allowed) :
    Decidable (incident allowed v e) := by
  cases v <;> unfold incident <;> infer_instance

def margin (x : Table (Cell allowed)) (v : R ⊕ C) : ℕ :=
  ∑ e, if incident allowed v e then x e else 0

theorem margin_add (x y : Table (Cell allowed)) (v : R ⊕ C) :
    margin allowed (x+y) v = margin allowed x v + margin allowed y v := by
  unfold margin
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  by_cases he : incident allowed v e <;> simp [he]

theorem margin_pos_iff (x : Table (Cell allowed)) (v : R ⊕ C) :
    0 < margin allowed x v ↔ Covered (incident allowed) x v := by
  classical
  unfold margin
  rw [← Finset.sum_filter]
  constructor
  · intro h
    by_contra hn
    have hzero : ∑ e with incident allowed v e, x e = 0 := by
      apply Finset.sum_eq_zero
      intro e he
      by_contra he0
      exact hn ⟨e, (Finset.mem_filter.mp he).2, Nat.pos_of_ne_zero he0⟩
    omega
  · rintro ⟨e,he,hx⟩
    exact hx.trans_le (Finset.single_le_sum (f := x) (fun j _ => Nat.zero_le (x j))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩))

abbrev Idx (n : ℕ) := ZMod (n+2)

def shiftCycle (n : ℕ) (b : Bool) : Equiv.Perm (Idx n) :=
  if b then Equiv.addLeft 1 else Equiv.refl _

theorem shiftCycle_false (n : ℕ) (i : Idx n) : shiftCycle n false i = i := rfl

theorem shiftCycle_true (n : ℕ) (i : Idx n) : shiftCycle n true i = i+1 := by
  change 1+i = i+1
  ring

/-- The two alternating matchings of a simple cycle of length 2(n+2). -/
structure Cycle (n : ℕ) where
  rows : Idx n ↪ R
  cols : Idx n ↪ C
  legal : ∀ b : Bool, ∀ i, allowed (rows i) (cols (shiftCycle n b i)) = true

variable {allowed}

def Cycle.Induced {n : ℕ} (D : Cycle allowed n) : Prop :=
  ∀ i j, allowed (D.rows i) (D.cols j) = true → j = i ∨ j = i+1

def Cycle.edge {n : ℕ} (D : Cycle allowed n) (b : Bool) (i : Idx n) : Cell allowed :=
  ⟨(D.rows i, D.cols (shiftCycle n b i)), D.legal b i⟩

omit [DecidableEq R] [DecidableEq C] [Fintype R] [Fintype C] in
theorem Cycle.edge_injective {n : ℕ} (D : Cycle allowed n) (b : Bool) :
    Function.Injective (D.edge b) := by
  intro i j he
  exact D.rows.injective (congrArg (fun e : Cell allowed => e.val.1) he)

def Cycle.edges {n : ℕ} (D : Cycle allowed n) (b : Bool) : Finset (Cell allowed) :=
  Finset.univ.image (D.edge b)

def Cycle.unitTable {n : ℕ} (D : Cycle allowed n) (b : Bool) : Table (Cell allowed) :=
  marker (D.edges b)

theorem Cycle.unitTable_sum {n : ℕ} (D : Cycle allowed n) (b : Bool) :
    ∑ e, D.unitTable b e = n+2 := by
  rw [Cycle.unitTable, marker_sum, Cycle.edges,
    Finset.card_image_of_injective _ (D.edge_injective b), Finset.card_univ, ZMod.card]

theorem Cycle.sum_over_indicator {n : ℕ} (D : Cycle allowed n) (b : Bool)
    (f : Cell allowed → ℕ) :
    ∑ e, (if e ∈ D.edges b then f e else 0) = ∑ i, f (D.edge b i) := by
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Cycle.edges]
  exact Finset.sum_image (fun x _ y _ h => D.edge_injective b h)

theorem Cycle.margin_formula {n : ℕ} (D : Cycle allowed n) (b : Bool) (v : R ⊕ C) :
    margin allowed (D.unitTable b) v = ∑ i, if incident allowed v (D.edge b i) then 1 else 0 := by
  unfold margin
  rw [← D.sum_over_indicator b (fun e => if incident allowed v e then 1 else 0)]
  apply Finset.sum_congr rfl
  intro e _
  by_cases he : incident allowed v e <;> simp [he, Cycle.unitTable, marker]

theorem Cycle.balanced {n : ℕ} (D : Cycle allowed n) (b b' : Bool) (v : R ⊕ C) :
    margin allowed (D.unitTable b) v = margin allowed (D.unitTable b') v := by
  rw [D.margin_formula, D.margin_formula]
  cases v with
  | inl r => rfl
  | inr c =>
    change (∑ i, if D.cols (shiftCycle n b i) = c then 1 else 0) =
      ∑ i, if D.cols (shiftCycle n b' i) = c then 1 else 0
    rw [Equiv.sum_comp (shiftCycle n b) (fun i => if D.cols i = c then 1 else 0),
      Equiv.sum_comp (shiftCycle n b') (fun i => if D.cols i = c then 1 else 0)]

def Cycle.vertices {n : ℕ} (D : Cycle allowed n) : Idx n ⊕ Idx n ↪ R ⊕ C where
  toFun := Sum.map D.rows D.cols
  inj' := Sum.map_injective.mpr ⟨D.rows.injective, D.cols.injective⟩

omit [Fintype R] [Fintype C] in
theorem Cycle.covered_iff {n : ℕ} (D : Cycle allowed n) (b : Bool) (v : R ⊕ C) :
    Covered (incident allowed) (D.unitTable b) v ↔ v ∈ Set.range D.vertices := by
  constructor
  · rintro ⟨e,he,hp⟩
    have hm : e ∈ D.edges b := by
      by_contra h
      simp [Cycle.unitTable, marker, h] at hp
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hm
    cases v with
    | inl r =>
      exact ⟨.inl i, congrArg Sum.inl he⟩
    | inr c =>
      exact ⟨.inr (shiftCycle n b i), congrArg Sum.inr he⟩
  · rintro ⟨i,rfl⟩
    cases i with
    | inl i =>
      exact ⟨D.edge b i, rfl, by simp [Cycle.unitTable, marker, Cycle.edges]⟩
    | inr i =>
      let j := (shiftCycle n b).symm i
      refine ⟨D.edge b j, ?_, by simp [Cycle.unitTable, marker, Cycle.edges]⟩
      change D.cols (shiftCycle n b j) = D.cols i
      simp [j]

theorem Cycle.covered_card {n : ℕ} (D : Cycle allowed n) (b : Bool) :
    (uncovered (incident allowed) (D.unitTable b)).card + 2*(n+2) =
      Fintype.card (R ⊕ C) := by
  classical
  let vs := (Finset.univ : Finset (Idx n ⊕ Idx n)).image D.vertices
  have hva (v : R ⊕ C) : v ∈ vs ↔ Covered (incident allowed) (D.unitTable b) v := by
    rw [D.covered_iff]
    simp [vs]
  have hcomplement :
      uncovered (incident allowed) (D.unitTable b) = Finset.univ \ vs := by
    ext v
    simp [uncovered, hva]
  have hvcard : vs.card = 2*(n+2) := by
    simp [vs, Finset.card_image_of_injective _ D.vertices.injective, Fintype.card_sum,
      ZMod.card, two_mul]
  rw [hcomplement, ← hvcard, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _),
    Finset.card_univ]

variable (allowed)

/-- Ordered pairs of opposite matchings on an allowed rectangle. -/
def BasicMoves : Moves (Cell allowed) :=
  {p | ∃ D : Cycle allowed 0, ∃ b : Bool,
    p = (D.unitTable b, D.unitTable (!b))}

/-- Ordered pairs of opposite matchings on an induced even cycle. -/
def InducedMoves : Moves (Cell allowed) :=
  {p | ∃ n : ℕ, ∃ D : Cycle allowed n, D.Induced ∧ ∃ b : Bool,
    p = (D.unitTable b, D.unitTable (!b))}

theorem induced_balanced {x y : Table (Cell allowed)}
    (h : (x,y) ∈ InducedMoves allowed) :
    ∀ w, margin allowed x w = margin allowed y w := by
  rcases h with ⟨n,D,_,b,h⟩
  have hx : x = D.unitTable b := congrArg Prod.fst h
  have hy : y = D.unitTable (!b) := congrArg Prod.snd h
  rw [hx, hy]
  exact D.balanced b (!b)

theorem step_induced_balanced {x y : Table (Cell allowed)}
    (h : Step (InducedMoves allowed) x y) :
    ∀ w, margin allowed x w = margin allowed y w := by
  obtain ⟨u,v,h,p,rfl,rfl⟩ := h
  intro w
  rw [margin_add, margin_add, induced_balanced allowed h w]

theorem step_induced_positive {x y : Table (Cell allowed)}
    (hx : Positive (incident allowed) x) (h : Step (InducedMoves allowed) x y) :
    Positive (incident allowed) y := by
  intro w
  apply (margin_pos_iff allowed y w).mp
  rw [← step_induced_balanced allowed h w]
  exact (margin_pos_iff allowed x w).mpr (hx w)

theorem make_path_positive {x y : Table (Cell allowed)}
    (hx : Positive (incident allowed) x)
    (h : ReflTransGen (Step (InducedMoves allowed)) x y) :
    ReflTransGen (PositiveStep (incident allowed) (InducedMoves allowed)) x y :=
  (show Positive (incident allowed) y ∧
    ReflTransGen (PositiveStep (incident allowed) (InducedMoves allowed)) x y from by
    induction h with
    | refl => exact ⟨hx,.refl⟩
    | tail _ step ih =>
      exact ⟨step_induced_positive allowed ih.1 step, ih.2.tail ⟨ih.1,step⟩⟩).2

omit [Fintype R] [Fintype C] in
theorem positive_padded {u : Table (Cell allowed)} {edges : Finset (Cell allowed)}
    (hcover : OutsideCoveredOn (incident allowed) u edges) :
    Positive (incident allowed) (u+marker edges) := by
  intro w
  by_cases h : Covered (incident allowed) u w
  · obtain ⟨e, he, hn⟩ := h
    exact ⟨e,he,by change 0 < u e + marker edges e; omega⟩
  · obtain ⟨e, hmem, he⟩ := hcover w h
    exact ⟨e,he,by simp [marker,hmem]⟩

def SameMargins (x y : Table (Cell allowed)) : Prop :=
  ∀ w, margin allowed x w = margin allowed y w

def BasicConnectsPositiveWithin (sizeAllowed : ℕ → Prop) : Prop :=
  ∀ x y : Table (Cell allowed), SameMargins allowed x y →
    Positive (incident allowed) x → sizeAllowed (∑ e, x e) →
    ReflTransGen (Step (BasicMoves allowed)) x y

def PaddedCycleProbes : Prop :=
  ∀ n : ℕ, ∀ D : Cycle allowed (n+1), D.Induced →
  ∀ b : Bool, ∀ edges : Finset (Cell allowed),
    OutsideCoveredOn (incident allowed) (D.unitTable b) edges →
    edges.card ≤ (uncovered (incident allowed) (D.unitTable b)).card →
    ReflTransGen (Step (BasicMoves allowed))
      (D.unitTable b + marker edges) (D.unitTable (!b) + marker edges)

theorem probes_of_small (h : BasicConnectsPositiveWithin allowed
      (fun N => N ≤ Fintype.card R + Fintype.card C - 3)) :
    PaddedCycleProbes allowed := by
  intro n D _ b edges hcover hsize
  apply h
  · intro w
    rw [margin_add, margin_add, D.balanced b (!b)]
  · exact positive_padded allowed hcover
  · have hc := D.covered_card b
    rw [Fintype.card_sum] at hc
    simp only [Pi.add_apply, Finset.sum_add_distrib, D.unitTable_sum, marker_sum]
    omega

theorem all_of_probes
    (markov : ∀ x y : Table (Cell allowed), SameMargins allowed x y →
      ReflTransGen (Step (InducedMoves allowed)) x y)
    (hp : PaddedCycleProbes allowed) :
    BasicConnectsPositiveWithin allowed (fun _ => True) := by
  intro x y hxy hpos _
  apply replace_path (incident allowed) ?_ (make_path_positive allowed hpos (markov x y hxy))
  intro u v huv edges hcover hsize
  obtain ⟨n,D,hD,b,heq⟩ := huv
  have hu : u = D.unitTable b := congrArg Prod.fst heq
  have hv : v = D.unitTable (!b) := congrArg Prod.snd heq
  rw [hu,hv]
  cases n with
  | zero =>
    exact ReflTransGen.single ⟨_,_,⟨D,b,rfl⟩,marker edges,rfl,rfl⟩
  | succ n =>
    exact hp n D hD b edges (hu ▸ hcover) (hu ▸ hsize)

/-- The finite characterization of the unbounded positive-margin fibres.
The input is the classical induced-cycle Markov-basis identity. -/
theorem yoshida_unbounded_cutoff
    (markov : ∀ x y : Table (Cell allowed), SameMargins allowed x y →
      ReflTransGen (Step (InducedMoves allowed)) x y) :
    (BasicConnectsPositiveWithin allowed (fun _ => True) ↔ PaddedCycleProbes allowed) ∧
    (BasicConnectsPositiveWithin allowed (fun _ => True) ↔
      BasicConnectsPositiveWithin allowed (fun N => N ≤ Fintype.card R + Fintype.card C - 3)) := by
  have hsmall : BasicConnectsPositiveWithin allowed (fun _ => True) →
      BasicConnectsPositiveWithin allowed (fun N => N ≤ Fintype.card R + Fintype.card C - 3) :=
    fun h x y hxy hp _ => h x y hxy hp True.intro
  exact ⟨⟨fun h => probes_of_small allowed (hsmall h), all_of_probes allowed markov⟩,
    ⟨hsmall, fun h => all_of_probes allowed markov (probes_of_small allowed h)⟩⟩

#print axioms yoshida_unbounded_cutoff

end FiniteSupportGraph
end PositiveMargin

namespace ChordCapacity

abbrev Table (E : Type*) := E → ℕ

variable {E : Type*} [DecidableEq E]

def singleton (e : E) : Table E := fun f => if f = e then 1 else 0
def Under (U x : Table E) : Prop := ∀ e, x e ≤ U e

def Move (u v x y : Table E) : Prop :=
  ∃ p, x = u+p ∧ y = v+p

structure Split (u v : Table E) where
  chord : E
  leftBefore : Table E
  leftAfter : Table E
  rightBefore : Table E
  rightAfter : Table E
  before : leftBefore+rightBefore = u+singleton chord
  after : leftAfter+rightAfter = v+singleton chord
  absentCorner : u chord = 0
  beforeLeft : leftBefore chord = 0
  afterLeft : leftAfter chord = 1
  beforeRight : rightBefore chord = 1
  afterRight : rightAfter chord = 0
  disjoint : ∀ e, u e = 0 ∨ v e = 0

theorem split_with_capacity {U u v x y : Table E} (s : Split u v)
    (hU : ∀ e, 0 < U e) (hx : Under U x) (hy : Under U y)
    (step : Move u v x y) :
    ∃ z, Under U z ∧ ((Move s.leftBefore s.leftAfter x z ∧
      Move s.rightBefore s.rightAfter z y) ∨
      (Move s.rightBefore s.rightAfter x z ∧ Move s.leftBefore s.leftAfter z y)) := by
  obtain ⟨p,rfl,rfl⟩ := step
  let d := singleton s.chord
  have hb (e : E) : s.leftBefore e + s.rightBefore e = u e + d e :=
    congrArg (fun t : Table E => t e) s.before
  have ha (e : E) : s.leftAfter e + s.rightAfter e = v e + d e :=
    congrArg (fun t : Table E => t e) s.after
  have hu (e : E) : u e + p e ≤ U e := hx e
  have hv (e : E) : v e + p e ≤ U e := hy e
  by_cases hr : p s.chord < U s.chord
  · let z := s.leftAfter + (s.rightBefore - d) + p
    refine ⟨z, ?_, Or.inl ⟨?_, ?_⟩⟩
    · intro e
      change s.leftAfter e + (s.rightBefore e - d e) + p e ≤ U e
      by_cases he : e = s.chord
      · subst e
        simp [s.afterLeft,s.beforeRight,d,singleton]
        omega
      · have hd : d e = 0 := by simp [d,singleton,he]
        have hbe := hb e
        have hae := ha e
        have hue := hu e
        have hve := hv e
        simp only [hd, Nat.add_zero, Nat.sub_zero] at hbe hae ⊢
        rcases s.disjoint e with hh | hh <;> omega
    · refine ⟨(s.rightBefore-d)+p, ?_, ?_⟩
      · funext e
        change u e + p e = s.leftBefore e + (s.rightBefore e - d e + p e)
        have hbe := hb e
        by_cases he : e = s.chord
        · subst e
          simp [s.absentCorner,s.beforeLeft,s.beforeRight,d,singleton]
        · simp [d,singleton,he] at hbe ⊢
          omega
      · exact add_assoc _ _ _
    · refine ⟨(s.leftAfter-d)+p, ?_, ?_⟩
      · funext e
        change s.leftAfter e + (s.rightBefore e - d e) + p e =
          s.rightBefore e + (s.leftAfter e - d e + p e)
        by_cases he : e = s.chord
        · subst e
          simp [s.afterLeft,s.beforeRight,d,singleton]
        · simp [d,singleton,he]
          omega
      · funext e
        change v e + p e = s.rightAfter e + (s.leftAfter e - d e + p e)
        have hae := ha e
        by_cases he : e = s.chord
        · subst e
          simp [d,singleton,s.afterLeft,s.afterRight] at hae ⊢
          omega
        · simp [d,singleton,he] at hae ⊢
          omega
  · let z := s.rightAfter+s.leftBefore+(p-d)
    have hp : 0 < p s.chord := (hU _).trans_le (Nat.le_of_not_lt hr)
    refine ⟨z, ?_, Or.inr ⟨?_, ?_⟩⟩
    · intro e
      change s.rightAfter e + s.leftBefore e + (p e - d e) ≤ U e
      by_cases he : e = s.chord
      · subst e
        simp [s.afterRight,s.beforeLeft,d,singleton]
        have hs := hu s.chord
        omega
      · have hd : d e = 0 := by simp [d,singleton,he]
        have hbe := hb e
        have hae := ha e
        have hue := hu e
        have hve := hv e
        simp only [hd, Nat.add_zero, Nat.sub_zero] at hbe hae ⊢
        rcases s.disjoint e with hh | hh <;> omega
    · refine ⟨s.leftBefore+(p-d), ?_, ?_⟩
      · funext e
        change u e + p e = s.rightBefore e + (s.leftBefore e + (p e-d e))
        have hbe := hb e
        by_cases he : e = s.chord
        · subst e
          simp [s.absentCorner,s.beforeLeft,s.beforeRight,d,singleton]
          omega
        · simp [d,singleton,he] at hbe ⊢
          omega
      · exact add_assoc _ _ _
    · refine ⟨s.rightAfter+(p-d), ?_, ?_⟩
      · funext e
        change s.rightAfter e + s.leftBefore e + (p e - d e) =
          s.leftBefore e + (s.rightAfter e + (p e - d e))
        omega
      · funext e
        change v e + p e = s.leftAfter e + (s.rightAfter e + (p e-d e))
        have hae := ha e
        by_cases he : e = s.chord
        · subst e
          simp [s.afterLeft,s.afterRight,d,singleton] at hae ⊢
          omega
        · simp [d,singleton,he] at hae ⊢
          omega

#print axioms split_with_capacity

end ChordCapacity

namespace PositiveMargin

variable {R C : Type*} [DecidableEq R] [DecidableEq C] [Fintype R] [Fintype C]
variable {allowed : R → C → Bool}

def Under (U x : Table (Cell allowed)) : Prop := ∀ e, x e ≤ U e

def BoundedStep (allowed : R → C → Bool) (U : Table (Cell allowed))
    (x y : Table (Cell allowed)) : Prop :=
  Step (BasicMoves allowed) x y ∧ Under U y

def BoundedPositiveConnects (allowed : R → C → Bool) (U : Table (Cell allowed)) : Prop :=
  ∀ x y, Under U x → Under U y → SameMargins allowed x y →
    Positive (incident allowed) x → ReflTransGen (BoundedStep allowed U) x y

def Cycle.Interior {n : ℕ} (D : Cycle allowed n) (e : Cell allowed) : Prop :=
  e.val.1 ∈ Set.range D.rows ∧ e.val.2 ∈ Set.range D.cols

omit [DecidableEq R] [DecidableEq C] [Fintype R] [Fintype C] in
theorem Cycle.edge_interior {n : ℕ} (D : Cycle allowed n) (b : Bool) (i : Idx n) :
    D.Interior (D.edge b i) :=
  ⟨⟨i,rfl⟩, ⟨shiftCycle n b i,rfl⟩⟩

omit [Fintype R] [Fintype C] in
theorem Cycle.unit_zero_outside {n : ℕ} (D : Cycle allowed n) (b : Bool) (e : Cell allowed)
    (h : ¬ D.Interior e) : D.unitTable b e = 0 := by
  have he : e ∉ D.edges b := by
    rintro hm
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hm
    exact h (D.edge_interior b i)
  simp [Cycle.unitTable, marker, he]

omit [Fintype R] [Fintype C] in
theorem Cycle.unit_at_edge {n : ℕ} (D : Cycle allowed n) (b : Bool) (i : Idx n) :
    D.unitTable b (D.edge b i) = 1 := by
  simp [Cycle.unitTable, marker, Cycle.edges]

private theorem idx_one_ne_zero (n : ℕ) : (1 : Idx n) ≠ 0 := by
  intro h
  have hd := (ZMod.natCast_eq_zero_iff 1 (n+2)).mp (by simpa using h)
  have hn := Nat.le_of_dvd (by decide : 0 < 1) hd
  omega

omit [Fintype R] [Fintype C] in
theorem Cycle.unit_zero_opposite {n : ℕ} (D : Cycle allowed n) (b : Bool) (i : Idx n) :
    D.unitTable (!b) (D.edge b i) = 0 := by
  have he : D.edge b i ∉ D.edges (!b) := by
    intro hm
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hm
    have hij : j = i :=
      D.rows.injective (congrArg (fun e : Cell allowed => e.val.1) hj)
    subst j
    have hshift : shiftCycle n (!b) i = shiftCycle n b i :=
      D.cols.injective (congrArg (fun e : Cell allowed => e.val.2) hj)
    have hn : (1 : Idx n) ≠ 0 := idx_one_ne_zero n
    cases b <;> simp [shiftCycle_false, shiftCycle_true] at hshift <;> exact hn (by
      linear_combination (norm := ring_nf) hshift)
  simp [Cycle.unitTable, marker, he]

omit [DecidableEq R] [DecidableEq C] [Fintype R] [Fintype C] in
theorem Cycle.no_interior_rectangle {n : ℕ} (D : Cycle allowed (n+1)) (hD : D.Induced)
    (S : Cycle allowed 0) (h : ∀ i, D.Interior (S.edge false i)) : False := by
  have h01 : (0 : Idx 0) ≠ 1 := (idx_one_ne_zero 0).symm
  obtain ⟨⟨r0, hr0⟩, c0, hc0⟩ := h 0
  obtain ⟨⟨r1, hr1⟩, c1, hc1⟩ := h 1
  change D.rows r0 = S.rows 0 at hr0
  change D.rows r1 = S.rows 1 at hr1
  change D.cols c0 = S.cols 0 at hc0
  change D.cols c1 = S.cols 1 at hc1
  have hr : r0 ≠ r1 := by
    intro e
    exact h01 (S.rows.injective (hr0.symm.trans (e ▸ hr1)))
  have hc : c0 ≠ c1 := by
    intro e
    exact h01 (S.cols.injective (hc0.symm.trans (e ▸ hc1)))
  have h00 := hD r0 c0 (by simpa only [hr0,hc0,shiftCycle_false] using S.legal false 0)
  have h11 := hD r1 c1 (by simpa only [hr1,hc1,shiftCycle_false] using S.legal false 1)
  have h01' := hD r0 c1 (by simpa only [hr0,hc1,shiftCycle_true,zero_add] using S.legal true 0)
  have h10 := hD r1 c0 (by simpa only [hr1,hc0,shiftCycle_true,show (1 : Idx 0) + 1 = 0 by decide] using S.legal true 1)
  have htwo : (2 : Idx (n+1)) ≠ 0 := by
    rw [show (2 : Idx (n+1)) = ((2 : ℕ) : Idx (n+1)) by norm_num]
    intro hz
    have hd := (ZMod.natCast_eq_zero_iff 2 (n+1+2)).mp hz
    have hn := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega
  have orientation (r : Idx (n+1)) (h0 : c0 = r ∨ c0 = r+1)
      (h1 : c1 = r ∨ c1 = r+1) :
      (c0 = r ∧ c1 = r+1) ∨ (c0 = r+1 ∧ c1 = r) := by
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
    · exact (hc (h0.trans h1.symm)).elim
    · exact Or.inl ⟨h0,h1⟩
    · exact Or.inr ⟨h0,h1⟩
    · exact (hc (h0.trans h1.symm)).elim
  rcases orientation r0 h00 h01' with ⟨hh00,hh01⟩ | ⟨hh00,hh01⟩
  · rcases orientation r1 h10 h11 with ⟨hh10,hh11⟩ | ⟨hh10,hh11⟩
    · exact hr (hh00.symm.trans hh10)
    · apply htwo
      linear_combination (norm := ring_nf) hh00 - hh01 - hh10 + hh11
  · rcases orientation r1 h10 h11 with ⟨hh10,hh11⟩ | ⟨hh10,hh11⟩
    · apply htwo
      linear_combination (norm := ring_nf) -hh00 + hh01 + hh10 - hh11
    · exact hr (hh01.symm.trans hh11)

noncomputable def Cycle.padding {n : ℕ} (D : Cycle allowed n) (U : Table (Cell allowed)) :
    Table (Cell allowed) := by
  classical
  exact fun e => if D.Interior e then 0 else U e

omit [Fintype R] [Fintype C] in
theorem Cycle.padded_under {n : ℕ} (D : Cycle allowed n) {U : Table (Cell allowed)}
    (hU : ∀ e, 0 < U e) (b : Bool) : Under U (D.unitTable b + D.padding U) := by
  classical
  intro e
  by_cases he : D.Interior e
  · change D.unitTable b e + D.padding U e ≤ U e
    simp [Cycle.padding, he, Cycle.unitTable, marker]
    split <;> have hh := hU e <;> omega
  · simp [Pi.add_apply, D.unit_zero_outside b e he, Cycle.padding, he]

omit [Fintype R] [Fintype C] in
theorem Cycle.padded_positive {n : ℕ} (D : Cycle allowed n) {U : Table (Cell allowed)}
    (hU : ∀ e, 0 < U e) (hcover : ∀ w, ∃ e, incident allowed w e) (b : Bool) :
    Positive (incident allowed) (D.unitTable b + D.padding U) := by
  classical
  intro w
  by_cases h : Covered (incident allowed) (D.unitTable b) w
  · obtain ⟨e,he,hp⟩ := h
    refine ⟨e,he,?_⟩
    change 0 < D.unitTable b e + D.padding U e
    omega
  · obtain ⟨e,he⟩ := hcover w
    have hOut : ¬ D.Interior e := by
      intro hin
      apply h
      apply (D.covered_iff b w).mpr
      cases w with
      | inl r =>
        obtain ⟨i,hi⟩ := hin.1
        exact ⟨.inl i, congrArg Sum.inl (hi.trans he)⟩
      | inr c =>
        obtain ⟨i,hi⟩ := hin.2
        exact ⟨.inr i, congrArg Sum.inr (hi.trans he)⟩
    exact ⟨e,he,by simp [D.unit_zero_outside b e hOut, Cycle.padding, hOut, hU e]⟩

omit [Fintype R] [Fintype C] in
theorem Cycle.padded_distinct {n : ℕ} (D : Cycle allowed n) (U : Table (Cell allowed)) :
    D.unitTable false + D.padding U ≠ D.unitTable true + D.padding U := by
  intro h
  have he := congrArg (fun t : Table (Cell allowed) => t (D.edge false 0)) h
  have hz := D.unit_zero_opposite false 0
  change D.unitTable true (D.edge false 0) = 0 at hz
  simp [D.unit_at_edge, hz] at he

omit [DecidableEq R] [DecidableEq C] [Fintype R] [Fintype C] in
theorem Cycle.outside_iff {n : ℕ} (D : Cycle allowed n) (e : Cell allowed) :
    ¬ D.Interior e ↔ ∃ v, incident allowed v e ∧ v ∉ Set.range D.vertices := by
  have hr (r : R) : Sum.inl r ∈ Set.range D.vertices ↔ r ∈ Set.range D.rows := by
    constructor
    · rintro ⟨i,hi⟩
      cases i with
      | inl i => exact ⟨i, Sum.inl.inj hi⟩
      | inr i => cases hi
    · rintro ⟨i,rfl⟩
      exact ⟨.inl i,rfl⟩
  have hc (c : C) : Sum.inr c ∈ Set.range D.vertices ↔ c ∈ Set.range D.cols := by
    constructor
    · rintro ⟨i,hi⟩
      cases i with
      | inl i => cases hi
      | inr i => exact ⟨i, Sum.inr.inj hi⟩
    · rintro ⟨i,rfl⟩
      exact ⟨.inr i,rfl⟩
  rw [Cycle.Interior, not_and_or]
  constructor
  · rintro (h | h)
    · exact ⟨.inl e.val.1,rfl,fun hv => h ((hr _).mp hv)⟩
    · exact ⟨.inr e.val.2,rfl,fun hv => h ((hc _).mp hv)⟩
  · rintro ⟨v,hv,hn⟩
    cases v with
    | inl r =>
      exact Or.inl (fun hp => hn ((hr _).mpr (show r ∈ Set.range D.rows from hv ▸ hp)))
    | inr c =>
      exact Or.inr (fun hp => hn ((hc _).mpr (show c ∈ Set.range D.cols from hv ▸ hp)))

theorem Cycle.outside_saturated {n : ℕ} (D : Cycle allowed n) (b : Bool)
    {U z : Table (Cell allowed)} (hz : Under U z)
    (hm : SameMargins allowed z (D.unitTable b + D.padding U))
    (e : Cell allowed) (he : ¬D.Interior e) : z e = U e := by
  classical
  obtain ⟨v,hve,hv⟩ := (D.outside_iff e).mp he
  have hmargin : margin allowed (D.unitTable b + D.padding U) v = margin allowed U v := by
    unfold margin
    apply Finset.sum_congr rfl
    intro f _
    by_cases hf : incident allowed v f
    · have ho := (D.outside_iff f).mpr ⟨v,hf,hv⟩
      simp [hf, D.unit_zero_outside b f ho, Cycle.padding, ho]
    · simp [hf]
  by_contra hn
  have he' : z e < U e := lt_of_le_of_ne (hz e) hn
  have hlt : margin allowed z v < margin allowed U v := by
    unfold margin
    exact Finset.sum_lt_sum
      (fun f _ => by by_cases hf : incident allowed v f <;> simp [hf, hz f])
      ⟨e,Finset.mem_univ _,by simpa [hve] using he'⟩
  exact hlt.ne ((hm v).trans hmargin)

theorem step_basic_balanced {x y : Table (Cell allowed)} (h : Step (BasicMoves allowed) x y) :
    SameMargins allowed x y := by
  obtain ⟨u,v,⟨D,b,h⟩,p,rfl,rfl⟩ := h
  have hu : u = D.unitTable b := congrArg Prod.fst h
  have hv : v = D.unitTable (!b) := congrArg Prod.snd h
  rw [hu,hv]
  intro w
  rw [margin_add, margin_add, D.balanced b (!b)]

/-- Every prefix of a bounded basic-move path ends within the bounds and has
the starting margins. In particular, positive starting margins stay positive. -/
theorem bounded_path_in_fiber {U x y : Table (Cell allowed)}
    (hx : Under U x) (hp : Positive (incident allowed) x)
    (h : ReflTransGen (BoundedStep allowed U) x y) :
    Under U y ∧ SameMargins allowed x y ∧ Positive (incident allowed) y := by
  induction h with
  | refl => exact ⟨hx, fun _ => rfl, hp⟩
  | tail _ move ih =>
    have margins := fun w => (ih.2.1 w).trans (step_basic_balanced move.1 w)
    refine ⟨move.2, margins, fun w => (margin_pos_iff allowed _ w).mp ?_⟩
    rw [← margins w]
    exact (margin_pos_iff allowed x w).mpr (hp w)

theorem Cycle.no_padded_basic_step {n : ℕ} (D : Cycle allowed (n+1)) (hD : D.Induced)
    (U z : Table (Cell allowed)) (b : Bool) :
    ¬ BoundedStep allowed U (D.unitTable b + D.padding U) z := by
  classical
  rintro ⟨hstep,hz⟩
  have hm := fun w => (step_basic_balanced hstep w).symm
  obtain ⟨u,v,⟨S,bS,hs⟩,p,hx,hy⟩ := hstep
  have hu : u = S.unitTable bS := congrArg Prod.fst hs
  have hv : v = S.unitTable (!bS) := congrArg Prod.snd hs
  apply D.no_interior_rectangle hD S
  intro i
  by_contra hn
  let e := S.edge false i
  change ¬D.Interior e at hn
  have hxU : (D.unitTable b + D.padding U) e = U e := by
    simp [D.unit_zero_outside b e hn, Cycle.padding, hn]
  have hyU := D.outside_saturated b hz hm e hn
  have hsame : S.unitTable bS e + p e = S.unitTable (!bS) e + p e := by
    rw [hu] at hx
    rw [hv] at hy
    change (S.unitTable bS + p) e = (S.unitTable (!bS) + p) e
    rw [← hx, ← hy, hxU, hyU]
  have hunit : S.unitTable false e = S.unitTable true e := by
    cases bS with
    | false => exact Nat.add_right_cancel hsame
    | true => exact (Nat.add_right_cancel hsame).symm
  have h1 : S.unitTable false e = 1 := S.unit_at_edge false i
  have h0 : S.unitTable true e = 0 := S.unit_zero_opposite false i
  omega

theorem bounded_chordal_necessary {U : Table (Cell allowed)}
    (hU : ∀ e, 0 < U e) (hcover : ∀ w, ∃ e, incident allowed w e)
    (hconn : BoundedPositiveConnects allowed U) :
    ∀ n (D : Cycle allowed (n+1)), ¬ D.Induced := by
  intro n D hD
  have hpath := hconn
    (D.unitTable false + D.padding U) (D.unitTable true + D.padding U)
    (D.padded_under hU false) (D.padded_under hU true)
    (fun v => by rw [margin_add, margin_add, D.balanced false true])
    (D.padded_positive hU hcover false)
  rcases hpath.cases_head with heq | ⟨z,hstep,_⟩
  · exact D.padded_distinct U heq
  · exact D.no_padded_basic_step hD U z false hstep

#print axioms bounded_chordal_necessary
end PositiveMargin

namespace PositiveMargin

variable {R C : Type*} [DecidableEq R] [DecidableEq C] [Fintype R] [Fintype C]
variable {allowed : R → C → Bool}

/-- A chord decomposition records the two smaller alternating cycles and the
identity of their unit tables at the chord and on the original cycle. -/
structure Cycle.ChordSplit {n : ℕ} (D : Cycle allowed n) (b : Bool) where
  leftIndex : ℕ
  rightIndex : ℕ
  leftShorter : leftIndex < n
  rightShorter : rightIndex < n
  left : Cycle allowed leftIndex
  right : Cycle allowed rightIndex
  leftOrientation : Bool
  rightOrientation : Bool
  pivot : ChordCapacity.Split (D.unitTable b) (D.unitTable (!b))
  leftInput : pivot.leftBefore = left.unitTable leftOrientation
  leftOutput : pivot.leftAfter = left.unitTable (!leftOrientation)
  rightInput : pivot.rightBefore = right.unitTable rightOrientation
  rightOutput : pivot.rightAfter = right.unitTable (!rightOrientation)

omit [Fintype R] [Fintype C] in
/-- Connectivity by induced moves follows from connectivity by simple cycle moves
and the combinatorial existence of the indicated chord splits. -/
theorem bounded_basic_of_cycles
    (hchordal : ∀ n (D : Cycle allowed (n+1)), ¬ D.Induced)
    (split : ∀ n (D : Cycle allowed n) b, ¬ D.Induced → Nonempty (D.ChordSplit b))
    {U : Table (Cell allowed)} (hU : ∀ e, 0 < U e) :
    ∀ n (D : Cycle allowed n) b x y,
      Under U x → Under U y →
      ChordCapacity.Move (D.unitTable b) (D.unitTable (!b)) x y →
      ReflTransGen (BoundedStep allowed U) x y := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro D b x y hx hy hstep
    cases n with
    | zero =>
      obtain ⟨p,hx',hy'⟩ := hstep
      exact .single ⟨⟨_,_,⟨D,b,rfl⟩,p,hx',hy'⟩,hy⟩
    | succ n =>
      obtain ⟨s⟩ := split (n+1) D b (hchordal n D)
      obtain ⟨z,hz,hpair⟩ := ChordCapacity.split_with_capacity s.pivot hU hx hy hstep
      rcases hpair with ⟨hl,hr⟩ | ⟨hr,hl⟩
      · rw [s.leftInput,s.leftOutput] at hl
        rw [s.rightInput,s.rightOutput] at hr
        exact (ih s.leftIndex s.leftShorter s.left s.leftOrientation x z hx hz hl).trans
          (ih s.rightIndex s.rightShorter s.right s.rightOrientation z y hz hy hr)
      · rw [s.leftInput,s.leftOutput] at hl
        rw [s.rightInput,s.rightOutput] at hr
        exact (ih s.rightIndex s.rightShorter s.right s.rightOrientation x z hx hz hr).trans
          (ih s.leftIndex s.leftShorter s.left s.leftOrientation z y hz hy hl)

def BoundedCycleStep (allowed : R → C → Bool) (U : Table (Cell allowed))
    (x y : Table (Cell allowed)) : Prop :=
  Under U y ∧ ∃ (n : ℕ) (D : Cycle allowed n) (b : Bool),
    ChordCapacity.Move (D.unitTable b) (D.unitTable (!b)) x y

/-- The bounded classification, given simple-cycle reachability and the
combinatorial chord decomposition for the chosen representation of cycles. -/
theorem bounded_classification
    (split : ∀ n (D : Cycle allowed n) b, ¬ D.Induced → Nonempty (D.ChordSplit b))
    {U : Table (Cell allowed)} (hU : ∀ e, 0 < U e)
    (simpleReach : ∀ x y, Under U x → Under U y → SameMargins allowed x y →
      ReflTransGen (BoundedCycleStep allowed U) x y) :
    BoundedPositiveConnects allowed U ↔
      (∃ w, ∀ e, ¬ incident allowed w e) ∨
      ∀ n (D : Cycle allowed (n+1)), ¬ D.Induced := by
  classical
  constructor
  · intro h
    by_cases hcover : ∀ w, ∃ e, incident allowed w e
    · exact Or.inr (bounded_chordal_necessary hU hcover h)
    · push Not at hcover
      exact Or.inl hcover
  · intro h x y hx hy hm hp
    rcases h with ⟨w,hw⟩ | hchordal
    · obtain ⟨e,he,_⟩ := hp w
      exact False.elim (hw e he)
    · have hpath := simpleReach x y hx hy hm
      clear hy hm
      exact (show Under U y ∧ ReflTransGen (BoundedStep allowed U) x y from by
        induction hpath with
        | refl => exact ⟨hx,.refl⟩
        | tail _ next ih =>
          obtain ⟨hn,n,D,b,hm⟩ := next
          exact ⟨hn, ih.2.trans (bounded_basic_of_cycles hchordal split hU n D b _ _ ih.1 hn hm)⟩).2

#print axioms bounded_basic_of_cycles
#print axioms bounded_classification

/-- Quantifying over every assignment of positive finite capacities gives the
same criterion as the fixed-capacity theorem. The two combinatorial inputs
are proved in the accompanying written proof. -/
theorem yoshida_universal_bounded_classification
    (split : ∀ n (D : Cycle allowed n) b, ¬ D.Induced → Nonempty (D.ChordSplit b))
    (simpleReach : ∀ (U x y : Table (Cell allowed)), Under U x → Under U y →
      SameMargins allowed x y → ReflTransGen (BoundedCycleStep allowed U) x y) :
    (∀ U : Table (Cell allowed), (∀ e, 0 < U e) → BoundedPositiveConnects allowed U) ↔
      (∃ w, ∀ e, ¬ incident allowed w e) ∨
      ∀ n (D : Cycle allowed (n+1)), ¬ D.Induced := by
  constructor
  · intro connect
    let U : Table (Cell allowed) := fun _ => 1
    have hU : ∀ e, 0 < U e := fun _ => Nat.zero_lt_succ 0
    exact (bounded_classification split hU (simpleReach U)).mp (connect U hU)
  · intro pattern U hU
    exact (bounded_classification split hU (simpleReach U)).mpr pattern

#print axioms bounded_path_in_fiber
#print axioms yoshida_universal_bounded_classification

end PositiveMargin

namespace PositiveMargin

def MinimalPadding {E V : Type*} (incident : V → E → Prop)
    (u : Table E) (d : Finset E) : Prop :=
  OutsideCoveredOn incident u d ∧
  ∀ d' : Finset E, d' ⊆ d → OutsideCoveredOn incident u d' → d' = d

theorem exists_minimal_subpadding {E V : Type*} [DecidableEq E]
    {incident : V → E → Prop} {u : Table E} {edges : Finset E}
    (h : OutsideCoveredOn incident u edges) :
    ∃ d ⊆ edges, MinimalPadding incident u d := by
  classical
  let candidates := edges.powerset.filter (OutsideCoveredOn incident u)
  have hedge : edges ∈ candidates :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.Subset.rfl, h⟩
  obtain ⟨d, hd, hmin⟩ := candidates.exists_min_image Finset.card ⟨edges, hedge⟩
  have hd' := Finset.mem_filter.mp hd
  have hsub := Finset.mem_powerset.mp hd'.1
  refine ⟨d,hsub,hd'.2,?_⟩
  intro d' hs ho
  have hmem : d' ∈ candidates :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hs.trans hsub),ho⟩
  exact Finset.eq_of_subset_of_card_le hs (hmin d' hmem)

variable {R C : Type*} [DecidableEq R] [DecidableEq C] [Fintype R] [Fintype C]
variable (allowed : R → C → Bool)

def MinimalPaddedCycleProbes : Prop :=
  ∀ n : ℕ, ∀ D : Cycle allowed (n+1), D.Induced →
    ∀ b : Bool, ∀ d : Finset (Cell allowed), MinimalPadding (incident allowed) (D.unitTable b) d →
      ReflTransGen (Step (BasicMoves allowed))
        (D.unitTable b + marker d) (D.unitTable (!b) + marker d)

/-- The original padded-cycle test uses only inclusion-minimal covers of
the vertices outside the cycle. -/
theorem yoshida_minimal_probes
    (markov : ∀ x y : Table (Cell allowed), SameMargins allowed x y →
      ReflTransGen (Step (InducedMoves allowed)) x y) :
    BasicConnectsPositiveWithin allowed (fun _ => True) ↔ MinimalPaddedCycleProbes allowed := by
  constructor
  · intro h n D _ b d hd
    apply h
    · intro v
      rw [margin_add, margin_add, D.balanced b (!b)]
    · exact positive_padded allowed hd.1
    · exact True.intro
  · intro h
    apply all_of_probes allowed markov
    intro n D hD b edges hcover _
    obtain ⟨d,hsub,hd⟩ := exists_minimal_subpadding hcover
    have hsum : marker d + marker (edges \ d) = marker edges := by
      funext e
      change marker d e + marker (edges \ d) e = marker edges e
      by_cases he : e ∈ d
      · simp [marker, he, hsub he]
      · simp [marker, he]
    simpa only [add_assoc, hsum] using
      path_translate (h n D hD b d hd) (marker (edges \ d))

#print axioms yoshida_minimal_probes
end PositiveMargin
