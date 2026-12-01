import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/- GraphGrammar -/
namespace EulerSomborGrammar

open scoped Finset
open SimpleGraph

/-- A connected finite graph consists of a spanning tree and exactly its excess edges. -/
theorem spanning_excess {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (connected : G.Connected) (r : ℕ)
    (excess : #G.edgeFinset + 1 = Fintype.card V + r) :
    ∃ (T : SimpleGraph V) (F : Finset (Sym2 V)),
      T.IsTree ∧ #F = r ∧ Disjoint T.edgeSet (F : Set (Sym2 V)) ∧
      (∀ e ∈ F, ¬e.IsDiag) ∧ G = T ⊔ SimpleGraph.fromEdgeSet F := by
  classical
  obtain ⟨T, hsub, htree⟩ := connected.exists_isTree_le
  let F := G.edgeFinset \ T.edgeFinset
  have hsub' : T.edgeFinset ⊆ G.edgeFinset := edgeFinset_mono hsub
  have hcount := Finset.card_sdiff_of_subset hsub'
  have htcount := htree.card_edgeFinset
  refine ⟨T, F, htree, ?_, ?_, ?_, ?_⟩
  · change #(G.edgeFinset \ T.edgeFinset) = r
    omega
  · rw [Set.disjoint_left]
    intro e hT hF
    have hem : e ∈ T.edgeFinset := mem_edgeFinset.mpr hT
    exact (Finset.mem_sdiff.mp hF).2 hem
  · intro e he
    exact G.not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp (Finset.mem_sdiff.mp he).1)
  · ext v w
    simp only [sup_adj, fromEdgeSet_adj]
    constructor
    · intro hadj
      by_cases ht : T.Adj v w
      · exact Or.inl ht
      · exact Or.inr ⟨Finset.mem_sdiff.mpr ⟨by simpa using hadj, by simpa using ht⟩, hadj.ne⟩
    · rintro (ht | ⟨hf, _⟩)
      · exact hsub ht
      · simpa using (Finset.mem_sdiff.mp hf).1

/-- The final degrees are used on both the tree edges and the extra edges. -/
theorem sum_spanning_excess {V : Type*} [Fintype V] [DecidableEq V] (G T : SimpleGraph V)
    [Fintype G.edgeSet] [Fintype T.edgeSet] (hT : T ≤ G) (cost : Sym2 V → ℝ) :
    (∑ e ∈ G.edgeFinset, cost e) =
      (∑ e ∈ T.edgeFinset, cost e) + ∑ e ∈ (G.edgeFinset \ T.edgeFinset), cost e := by
  rw [add_comm, Finset.sum_sdiff (edgeFinset_mono hT)]

/-- Every non-root vertex has a unique tree neighbor one step closer to the root. -/
theorem uniqueStep {V : Type*} (T : SimpleGraph V) (hT : T.IsTree)
    (root v : V) (hv : v ≠ root) :
    ∃! w, T.Adj v w ∧ T.dist w root + 1 = T.dist v root := by
  obtain ⟨p, hp, hlen⟩ := (hT.connected v root).exists_path_of_dist
  have hn : ¬ p.Nil := fun h => hv h.eq
  have ht := T.dist_le p.tail
  have hnext := hT.dist_eq_dist_add_one_of_adj root (p.adj_snd hn)
  rw [SimpleGraph.dist_comm (u := root) (v := v),
      SimpleGraph.dist_comm (u := root) (v := p.snd)] at hnext
  have hlen' := p.length_tail_add_one hn
  have hnear : T.dist p.snd root + 1 = T.dist v root := by omega
  refine ⟨p.snd, ⟨p.adj_snd hn, hnear⟩, ?_⟩
  rintro w ⟨hw, hdw⟩
  obtain ⟨q, _, hqlen⟩ := (hT.connected w root).exists_path_of_dist
  have qpath : (q.cons hw).IsPath := (q.cons hw).isPath_of_length_eq_dist (by
    rw [Walk.length_cons, hqlen, hdw])
  obtain ⟨canonical, _hc, uniq⟩ := hT.existsUnique_path v root
  have hq : q.cons hw = p := (uniq _ qpath).trans (uniq _ hp).symm
  simpa using congrArg Walk.snd hq

/-- Orient the tree edges towards an arbitrary root. -/
noncomputable def parent {V : Type*} (T : SimpleGraph V) (hT : T.IsTree)
    (root v : V) : Option V := by
  classical
  exact if hv : v = root then none else some (Classical.choose (uniqueStep T hT root v hv))

theorem parent_iff {V : Type*} (T : SimpleGraph V) (hT : T.IsTree) (root v w : V) :
    parent T hT root v = some w ↔ T.Adj v w ∧ T.dist w root + 1 = T.dist v root := by
  classical
  by_cases hv : v = root
  · subst v
    simp [parent, SimpleGraph.dist_self]
  · unfold parent
    simp only [dite_eq_right hv, Option.some.injEq]
    let step := uniqueStep T hT root v hv
    exact ⟨fun he => he ▸ (Classical.choose_spec step).1,
      fun hw => ((Classical.choose_spec step).2 _ hw).symm⟩

/-- The parent relation determines the actual simple graph adjacency. -/
theorem tree_adj_iff {V : Type*} (T : SimpleGraph V) (hT : T.IsTree) (root v w : V) :
    T.Adj v w ↔ parent T hT root v = some w ∨ parent T hT root w = some v := by
  rw [parent_iff, parent_iff]
  constructor
  · intro h
    rcases hT.dist_eq_dist_add_one_of_adj root h with H | H
    · exact Or.inl ⟨h, by
        rw [SimpleGraph.dist_comm (u := w) (v := root), SimpleGraph.dist_comm (u := v) (v := root)]
        exact H.symm⟩
    · exact Or.inr ⟨h.symm, by
        rw [SimpleGraph.dist_comm (u := v) (v := root), SimpleGraph.dist_comm (u := w) (v := root)]
        exact H.symm⟩
  · rintro (⟨h, _⟩ | ⟨h, _⟩)
    · exact h
    · exact h.symm

/-- Domination by a chosen set is a local predicate on the actual rooted graph.
    The external neighbors are exactly the endpoints of incident extra edges. -/
theorem local_domination {V : Type*} (T : SimpleGraph V) (hT : T.IsTree) (root : V)
    (F : Set (Sym2 V)) (chosen : Set V) :
    (∀ v, v ∈ chosen ∨ ∃ w ∈ chosen, (T ⊔ SimpleGraph.fromEdgeSet F).Adj v w) ↔
    (∀ v, v ∈ chosen ∨
      (∃ w ∈ chosen, parent T hT root v = some w) ∨
      (∃ w ∈ chosen, parent T hT root w = some v) ∨
      (∃ w ∈ chosen, s(v, w) ∈ F ∧ v ≠ w)) := by
  simp only [sup_adj, fromEdgeSet_adj, tree_adj_iff T hT root]
  constructor
  · intro H v
    rcases H v with hv | ⟨w, hw, ((hp | hc) | he)⟩
    · exact Or.inl hv
    · exact Or.inr (Or.inl ⟨w, hw, hp⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨w, hw, hc⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨w, hw, he⟩))
  · intro H v
    rcases H v with hv | ⟨w, hw, hp⟩ | ⟨w, hw, hc⟩ | ⟨w, hw, he⟩
    · exact Or.inl hv
    · exact Or.inr ⟨w, hw, Or.inl (Or.inl hp)⟩
    · exact Or.inr ⟨w, hw, Or.inl (Or.inr hc)⟩
    · exact Or.inr ⟨w, hw, Or.inr he⟩

/-- The summand charged at an original vertex uses the children, its unique
    parent when present and the distinct extra-edge neighbors. -/
theorem degree_partition {V : Type*} [Fintype V] [DecidableEq V] (T : SimpleGraph V) (hT : T.IsTree)
    (root v : V) (F : Set (Sym2 V)) (hF : Disjoint T.edgeSet F) :
    let G := T ⊔ SimpleGraph.fromEdgeSet F
    Nat.card (G.neighborSet v) =
      Nat.card {w // parent T hT root w = some v} +
      (if v = root then 0 else 1) + Nat.card ((SimpleGraph.fromEdgeSet F).neighborSet v) := by
  classical
  let P : Finset V := Finset.univ.filter fun w => parent T hT root v = some w
  let C : Finset V := Finset.univ.filter fun w => parent T hT root w = some v
  let E : Finset V := Finset.univ.filter fun w => (SimpleGraph.fromEdgeSet F).Adj v w
  let N : Finset V := Finset.univ.filter fun w => (T ⊔ SimpleGraph.fromEdgeSet F).Adj v w
  have hP : ∀ w, w ∈ P ↔ parent T hT root v = some w := by simp [P]
  have hC : ∀ w, w ∈ C ↔ parent T hT root w = some v := by simp [C]
  have hE : ∀ w, w ∈ E ↔ (SimpleGraph.fromEdgeSet F).Adj v w := by simp [E]
  have hN : N = C ∪ P ∪ E := by
    ext w
    simpa only [N, Finset.mem_filter, Finset.mem_univ, true_and, sup_adj,
      Finset.mem_union, hC, hP, hE, tree_adj_iff T hT root] using
      (show ((parent T hT root v = some w ∨ parent T hT root w = some v) ∨
        (SimpleGraph.fromEdgeSet F).Adj v w) ↔
        ((parent T hT root w = some v ∨ parent T hT root v = some w) ∨
        (SimpleGraph.fromEdgeSet F).Adj v w) by tauto)
  have hCP : Disjoint C P := by
    rw [Finset.disjoint_left]
    intro w hc hp
    have a := ((parent_iff T hT root w v).mp ((hC w).mp hc)).2
    have b := ((parent_iff T hT root v w).mp ((hP w).mp hp)).2
    omega
  have hCE : Disjoint (C ∪ P) E := by
    rw [Finset.disjoint_left]
    intro w hc he
    have ht : T.Adj v w := (tree_adj_iff T hT root v w).2 (by
      simpa only [Finset.mem_union, hC, hP, or_comm] using hc)
    have hmem : s(v,w) ∈ T.edgeSet := by simpa using ht
    exact (Set.disjoint_left.mp hF) hmem ((fromEdgeSet_adj F).mp ((hE w).mp he)).1
  have countP : #P = (if v = root then 0 else 1) := by
    by_cases hv : v = root
    · subst v
      have : P = ∅ := by ext w; simp [hP, parent]
      simp [this]
    · obtain ⟨w, hw, -⟩ := uniqueStep T hT root v hv
      have eq := (parent_iff T hT root v w).mpr hw
      have : P = {w} := by ext x; simp [hP, eq, eq_comm]
      simp [this, hv]
  -- Finite subtype cardinalities agree with the filtered vertex counts.
  have countN : Nat.card ((T ⊔ SimpleGraph.fromEdgeSet F).neighborSet v) = #N := by
    classical
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_ofFinset N (by simp [N, SimpleGraph.neighborSet])
  have countC : Nat.card {w // parent T hT root w = some v} = #C := by
    classical
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_of_subtype C hC
  have countE : Nat.card ((SimpleGraph.fromEdgeSet F).neighborSet v) = #E := by
    classical
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_ofFinset E (by simp [E, SimpleGraph.neighborSet])
  dsimp only
  rw [countN, countC, countE, hN, Finset.card_union_of_disjoint hCE,
    Finset.card_union_of_disjoint hCP, countP]

/-- A single extra edge uses exactly two distinct marks. -/
theorem one_chord_pattern {V : Type*} [DecidableEq V] (F : Finset (Sym2 V))
    (hcard : #F = 1) (hloop : ∀ e ∈ F, ¬e.IsDiag) :
    ∃ a b : V, a ≠ b ∧ F = {s(a,b)} := by
  obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp hcard
  have repr : ∃ a b : V, e = s(a,b) := Sym2.ind (fun a b => ⟨a,b,rfl⟩) e
  obtain ⟨a, b, rfl⟩ := repr
  exact ⟨a, b, fun h => hloop _ (Finset.mem_singleton_self _) (Sym2.mk_isDiag_iff.mpr h), rfl⟩

/-- The two exact chord patterns at excess two are incident edges and
    disjoint edges. Each displayed vertex denotes one distinct marked vertex. -/
theorem two_chord_patterns {V : Type*} [DecidableEq V] (F : Finset (Sym2 V))
    (hcard : #F = 2) (hloop : ∀ e ∈ F, ¬ e.IsDiag) :
    (∃ a b c : V, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ F = {s(a,b), s(a,c)}) ∨
    (∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      F = {s(a,b), s(c,d)}) := by
  have repr (e : Sym2 V) : ∃ a b : V, e = s(a,b) := Sym2.ind (fun a b => ⟨a,b,rfl⟩) e
  obtain ⟨e, f, hef, rfl⟩ := Finset.card_eq_two.mp hcard
  obtain ⟨a, b, rfl⟩ := repr e
  obtain ⟨c, d, rfl⟩ := repr f
  have hab : a ≠ b := by simpa only [Sym2.mk_isDiag_iff] using hloop _ (by simp : s(a,b) ∈ _)
  have hcd : c ≠ d := by simpa only [Sym2.mk_isDiag_iff] using hloop _ (by simp : s(c,d) ∈ _)
  by_cases hac : a = c
  · subst c
    left
    refine ⟨a, b, d, hab, hcd, fun eq => hef ?_, rfl⟩
    simp [eq]
  by_cases had : a = d
  · subst d
    left
    refine ⟨a, b, c, hab, hcd.symm, fun eq => hef ?_, ?_⟩
    · subst c
      exact Sym2.eq_swap
    · rw [show s(c,a) = s(a,c) from Sym2.eq_swap]
  by_cases hbc : b = c
  · subst c
    left
    refine ⟨b, a, d, hab.symm, hcd, fun eq => hef ?_, ?_⟩
    · subst d
      exact Sym2.eq_swap
    · rw [show s(a,b) = s(b,a) from Sym2.eq_swap]
  by_cases hbd : b = d
  · subst d
    left
    refine ⟨b, a, c, hab.symm, hcd.symm, hac, ?_⟩
    rw [show s(a,b) = s(b,a) from Sym2.eq_swap, show s(c,b) = s(b,c) from Sym2.eq_swap]
  exact Or.inr ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, rfl⟩

noncomputable def edgeWeight {V : Type*} [Finite V] (G : SimpleGraph V) (e : Sym2 V) : ℝ :=
  let d (v : V) : ℝ := Nat.card (G.neighborSet v)
  Sym2.lift ⟨fun x y => Real.sqrt (d x ^ 2 + d x * d y + d y ^ 2), by
    intro x y
    apply congrArg Real.sqrt
    ring⟩ e

/-- The Euler–Sombor objective on an actual finite simple graph. -/
noncomputable def index {V : Type*} [Finite V] (G : SimpleGraph V)
    [Fintype G.edgeSet] : ℝ := ∑ e ∈ G.edgeFinset, edgeWeight G e

theorem index_split {V : Type*} [Fintype V] [DecidableEq V] (G T : SimpleGraph V)
    [Fintype G.edgeSet] [Fintype T.edgeSet] (hT : T ≤ G) :
    index G = (∑ e ∈ T.edgeFinset, edgeWeight G e) +
      ∑ e ∈ (G.edgeFinset \ T.edgeFinset), edgeWeight G e :=
  sum_spanning_excess G T hT (edgeWeight G)

end EulerSomborGrammar

/- RootedParts -/
open scoped Finset BigOperators

namespace EulerSomborGrammar

/-- Following a parent map a prescribed number of edges. -/
def parentSteps {V : Type*} (p : V → Option V) : ℕ → V → Option V
  | 0, v => some v
  | n + 1, v => (p v).bind (parentSteps p n)

theorem parentSteps_add {V : Type*} (p : V → Option V) (a b : ℕ) (v : V) :
    parentSteps p (a + b) v = (parentSteps p a v).bind (parentSteps p b) := by
  induction a generalizing v with
  | zero => simp [parentSteps]
  | succ a ih =>
    rw [Nat.succ_add]
    cases h : p v with
    | none => simp [parentSteps, h]
    | some w => simpa [parentSteps, h] using ih w

abbrev Below {V : Type*} (p : V → Option V) (root v : V) : Prop :=
  ∃ k, parentSteps p k v = some root

theorem below_parent {V : Type*} (p : V → Option V) {root child v : V}
    (h : p child = some root) (hc : Below p child v) : Below p root v := by
  obtain ⟨k, hk⟩ := hc
  refine ⟨k + 1, ?_⟩
  rw [parentSteps_add, hk]
  simpa [parentSteps] using h

theorem steps_depth {V : Type*} (p : V → Option V) (depth : V → ℕ)
    (parentDepth : ∀ {v w}, p v = some w → depth v = depth w + 1)
    {v w : V} {k : ℕ} (h : parentSteps p k v = some w) : depth v = depth w + k := by
  induction k generalizing v with
  | zero =>
    have e : v = w := Option.some.inj h
    simp [e]
  | succ k ih =>
    cases e : p v with
    | none => simp [parentSteps, e] at h
    | some a =>
      have ha : parentSteps p k a = some w := by simpa [parentSteps, e] using h
      have hd := parentDepth e
      have he := ih ha
      omega

/-- Every proper descendant belongs to exactly one child subtree.
    This is the disjointness and coverage required by the forest recurrence. -/
theorem unique_child_subtree {V : Type*} (p : V → Option V) (depth : V → ℕ)
    (parentDepth : ∀ {v w}, p v = some w → depth v = depth w + 1)
    {t v : V} (hn : v ≠ t) (hv : Below p t v) :
    ∃! c : V, p c = some t ∧ Below p c v := by
  obtain ⟨k, hk⟩ := hv
  cases k with
  | zero => exact (hn (Option.some.inj hk)).elim
  | succ k =>
    rw [parentSteps_add] at hk
    cases e : parentSteps p k v with
    | none => simp [e] at hk
    | some c =>
      have hc : p c = some t := by simpa [e, parentSteps] using hk
      refine ⟨c, ⟨hc, k, e⟩, ?_⟩
      rintro b ⟨hb, j, hj⟩
      have hc_depth := parentDepth hc
      have hb_depth := parentDepth hb
      have hd := steps_depth p depth parentDepth e
      have hd' := steps_depth p depth parentDepth hj
      have eq : j = k := by omega
      subst j
      exact Option.some.inj (hj.symm.trans e)

/-- A graph edge cannot join the descendant sets of two distinct children. -/
theorem no_cross_child_edge {V : Type*} (p : V → Option V) (depth : V → ℕ)
    (parentDepth : ∀ {v w}, p v = some w → depth v = depth w + 1)
    {t c d u v : V} (hc : p c = some t) (hd : p d = some t) (ne : c ≠ d)
    (hu : Below p c u) (hv : Below p d v) :
    p u ≠ some v ∧ p v ≠ some u := by
  have nonroot {x y : V} (hx : p x = some t) (hy : Below p x y) : y ≠ t := by
    obtain ⟨k, h⟩ := hy
    have a := parentDepth hx
    have b := steps_depth p depth parentDepth h
    intro e
    rw [e] at b
    omega
  have isBelow {x y z : V} (h : p x = some y) (hz : Below p z y) : Below p z x := by
    obtain ⟨k, hk⟩ := hz
    exact ⟨k + 1, by simpa [parentSteps, h] using hk⟩
  constructor
  · intro h
    obtain ⟨_, _, uniq⟩ := unique_child_subtree p depth parentDepth (nonroot hc hu)
      (below_parent p hc hu)
    exact ne ((uniq c ⟨hc, hu⟩).trans (uniq d ⟨hd, isBelow h hv⟩).symm)
  · intro h
    obtain ⟨_, _, uniq⟩ := unique_child_subtree p depth parentDepth (nonroot hd hv)
      (below_parent p hd hv)
    exact ne ((uniq c ⟨hc, isBelow h hu⟩).trans (uniq d ⟨hd, hv⟩).symm)

theorem desc_of_desc_parent {V : Type*} (p : V → Option V) {root v w : V}
    (hv : Below p root v) (hw : p w = some v) : Below p root w := by
  obtain ⟨k, hk⟩ := hv
  exact ⟨k + 1, by simpa [parentSteps, hw] using hk⟩

/-- The only edge to the parent outside a rooted subtree is at its root. -/
theorem boundary_parent {V : Type*} (p : V → Option V) {t v w : V}
    (h : Below p t v) (hp : p v = some w) : v = t ∨ Below p t w := by
  obtain ⟨k, hk⟩ := h
  cases k with
  | zero => exact Or.inl (Option.some.inj hk)
  | succ k => exact Or.inr ⟨k, by simpa [parentSteps, hp] using hk⟩

def coveredBy {V : Type*} (p : V → Option V) (external : V → Prop)
    (chosen : Set V) (v : V) : Prop :=
  v ∈ chosen ∨ external v ∨
    (∃ w ∈ chosen, p v = some w) ∨
    (∃ w ∈ chosen, p w = some v)

/-- Restricting the chosen set to a child subtree preserves all domination
    witnesses there, with the precise exception of the child's parent. -/
theorem child_coverage {V : Type*} (p : V → Option V) (external : V → Prop)
    (chosen : Set V) {t c v : V} (hc : p c = some t) (hv : Below p c v) :
    coveredBy p external chosen v ↔
      coveredBy p external (chosen ∩ {x | Below p c x}) v ∨ (v = c ∧ t ∈ chosen) := by
  unfold coveredBy
  constructor
  · rintro (h | h | ⟨w, hw, he⟩ | ⟨w, hw, he⟩)
    · exact Or.inl (Or.inl ⟨h, hv⟩)
    · exact Or.inl (Or.inr (Or.inl h))
    · rcases boundary_parent p hv he with eq | hw'
      · subst v
        have e : t = w := Option.some.inj (hc.symm.trans he)
        exact Or.inr ⟨rfl, e ▸ hw⟩
      · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨w, ⟨hw, hw'⟩, he⟩)))
    · exact Or.inl (Or.inr (Or.inr (Or.inr ⟨w, ⟨hw, desc_of_desc_parent p hv he⟩, he⟩)))
  · rintro ((h | h | ⟨w, hw, he⟩ | ⟨w, hw, he⟩) | ⟨rfl, ht⟩)
    · exact Or.inl h.1
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl ⟨w, hw.1, he⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨w, hw.1, he⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨t, ht, hc⟩))

/-- At the root of a subtree, a choice confined to the subtree can reach
    the root through its children or through already-decided extra edges. -/
theorem root_coverage {V : Type*} (p : V → Option V) (depth : V → ℕ)
    (parentDepth : ∀ {v w}, p v = some w → depth v = depth w + 1)
    (external : V → Prop) (chosen : Set V) (t : V)
    (inside : ∀ v ∈ chosen, Below p t v) :
    coveredBy p external chosen t ↔
      t ∈ chosen ∨ external t ∨ (∃ w ∈ chosen, p w = some t) := by
  unfold coveredBy
  constructor
  · rintro (h | h | ⟨w, hw, h⟩ | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · have hd := parentDepth h
      obtain ⟨k, hk⟩ := inside w hw
      have hd' := steps_depth p depth parentDepth hk
      omega
    · exact Or.inr (Or.inr h)
  · rintro (h | h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr h))

/-- All selected vertices other than the root belong to one child,
    so sizes of independent child selections add exactly. -/
theorem selected_card_partition {V : Type*} [Fintype V] [DecidableEq V] (p : V → Option V)
    (depth : V → ℕ) (parentDepth : ∀ {v w}, p v = some w → depth v = depth w + 1)
    (t : V) (S : Finset V) (inside : ∀ v ∈ S, Below p t v) :
    (by
      classical
      exact #S = (if t ∈ S then 1 else 0) +
        ∑ c ∈ Finset.univ.filter (fun c => p c = some t), #(S.filter fun v => Below p c v)) := by
  classical
  let C : Finset V := Finset.univ.filter fun c => p c = some t
  let part (c : V) : Finset V := S.filter fun v => Below p c v
  have child (c : V) : c ∈ C ↔ p c = some t := by simp [C]
  have member (c v : V) : v ∈ part c ↔ v ∈ S ∧ Below p c v := by simp [part]
  have cover : S.erase t = C.biUnion part := by
    ext v
    rw [Finset.mem_erase, Finset.mem_biUnion]
    constructor
    · rintro ⟨hne, hS⟩
      obtain ⟨c, ⟨hc, hv⟩, _⟩ := unique_child_subtree p depth parentDepth hne (inside v hS)
      exact ⟨c, (child c).mpr hc, (member c v).mpr ⟨hS, hv⟩⟩
    · rintro ⟨c, hc, hv⟩
      obtain ⟨hS, k, hk⟩ := (member c v).mp hv
      refine ⟨?_, hS⟩
      intro eq
      have h₁ := steps_depth p depth parentDepth hk
      have h₂ := parentDepth ((child c).mp hc)
      rw [eq] at h₁
      omega
  have disjoint : (C : Set V).PairwiseDisjoint part := by
    intro a ha b hb ne
    change Disjoint (part a) (part b)
    rw [Finset.disjoint_left]
    intro v hva hvb
    obtain ⟨hS, pa⟩ := (member a v).mp hva
    have pb := ((member b v).mp hvb).2
    have hne : v ≠ t := by
      have hmem : v ∈ C.biUnion part := Finset.mem_biUnion.mpr ⟨a, ha, hva⟩
      rw [← cover] at hmem
      exact (Finset.mem_erase.mp hmem).1
    obtain ⟨_, _, uniq⟩ := unique_child_subtree p depth parentDepth hne (inside v hS)
    exact ne ((uniq a ⟨(child a).mp ha, pa⟩).trans (uniq b ⟨(child b).mp hb, pb⟩).symm)
  have count : #(S.erase t) = ∑ c ∈ C, #(part c) := by
    rw [cover, Finset.card_biUnion disjoint]
  change #S = (if t ∈ S then 1 else 0) + ∑ c ∈ C, #(part c)
  rw [← count]
  by_cases haveRoot : t ∈ S
  · have positive : 0 < #S := Finset.card_pos.mpr ⟨_, haveRoot⟩
    rw [if_pos haveRoot, Finset.card_erase_of_mem haveRoot]
    omega
  · rw [if_neg haveRoot, Finset.erase_eq_of_notMem haveRoot, Nat.zero_add]

end EulerSomborGrammar

/- DominationGlue -/
namespace EulerSomborGrammar

/-- The status of a subtree root relative to its children and its extra edges. -/
inductive RootStatus
  | selected
  | covered
  | needsParent
  deriving DecidableEq

open RootStatus

abbrev Options := RootStatus → Set ℕ

/-- Realizable lists of statuses and total costs, with independent subtree choices. -/
inductive ForestWitness (allow : RootStatus → Prop) :
    List Options → List RootStatus → ℕ → Prop
  | nil : ForestWitness allow [] [] 0
  | cons {o os s ss a b} (h : allow s) (ha : a ∈ o s)
      (hb : ForestWitness allow os ss b) :
      ForestWitness allow (o :: os) (s :: ss) (a + b)

def totals (allow : RootStatus → Prop) (os : List Options) : Set ℕ :=
  {n | ∃ ss, ForestWitness allow os ss n}

def someSelected (os : List Options) : Set ℕ :=
  {n | ∃ ss, selected ∈ ss ∧ ForestWitness (· ≠ needsParent) os ss n}

def chooseCost (allow : RootStatus → Prop) (o : Options) : Set ℕ :=
  {a | ∃ s, allow s ∧ a ∈ o s}

def joinCosts (a b : Set ℕ) : Set ℕ :=
  {n | ∃ x ∈ a, ∃ y ∈ b, n = x + y}

theorem totals_nil (allow : RootStatus → Prop) :
    totals allow [] = {0} := by
  ext n
  constructor
  · rintro ⟨ss, hw⟩
    cases hw
    exact rfl
  · intro hn
    have : n = 0 := hn
    subst n
    exact ⟨[], .nil⟩

theorem totals_cons (allow : RootStatus → Prop) (o : Options) (os : List Options) :
    totals allow (o :: os) = joinCosts (chooseCost allow o) (totals allow os) := by
  ext n
  constructor
  · rintro ⟨ss, hw⟩
    cases hw with
    | @cons _ _ s ss a b hs ha hb =>
      exact ⟨a, ⟨s, hs, ha⟩, b, ⟨ss, hb⟩, rfl⟩
  · rintro ⟨a, ⟨s, hs, ha⟩, b, ⟨ss, hb⟩, rfl⟩
    exact ⟨s :: ss, .cons hs ha hb⟩

theorem someSelected_nil : someSelected [] = ∅ := by
  ext n
  constructor
  · rintro ⟨ss, h, hw⟩
    cases hw
    cases h
  · exact False.elim

theorem someSelected_cons (o : Options) (os : List Options) :
    someSelected (o :: os) =
      joinCosts (chooseCost (· ≠ needsParent) o) (someSelected os) ∪
      joinCosts (o selected) (totals (· ≠ needsParent) os) := by
  ext n
  constructor
  · rintro ⟨rs, hm, hw⟩
    cases hw with
    | @cons _ _ s ss a b hs ha hb =>
      rcases List.mem_cons.mp hm with h | h
      · subst s
        exact Or.inr ⟨a, ha, b, ⟨ss, hb⟩, rfl⟩
      · exact Or.inl ⟨a, ⟨s, hs, ha⟩, b, ⟨ss, h, hb⟩, rfl⟩
  · rintro (⟨a, ⟨s, hs, ha⟩, b, ⟨ss, h, hb⟩, rfl⟩ |
      ⟨a, ha, b, ⟨ss, hb⟩, rfl⟩)
    · exact ⟨s :: ss, List.mem_cons_of_mem s h, .cons hs ha hb⟩
    · exact ⟨selected :: ss, List.mem_cons_self, .cons (by decide) ha hb⟩

/-- Possible selector sizes for the three root states when external domination
    and any obligation to select the current mark have already been decided. -/
def rootTotals (allowedChosen allowedAbsent coveredExternally : Bool)
    (children : List Options) : Options
  | selected => if allowedChosen then joinCosts {1} (totals (fun _ => True) children)
      else ∅
  | covered =>
      if allowedAbsent then
        if coveredExternally then totals (· ≠ needsParent) children else someSelected children
      else ∅
  | needsParent => if allowedAbsent && !coveredExternally then totals (· = covered) children
      else ∅

/-- Gluing independent selections adds their least attainable sizes. -/
theorem least_joinCosts {A B : Set ℕ} {a b : ℕ}
    (ha : IsLeast A a) (hb : IsLeast B b) :
    IsLeast (joinCosts A B) (a + b) := by
  refine ⟨⟨a, ha.1, b, hb.1, rfl⟩, ?_⟩
  rintro z ⟨x, hx, y, hy, rfl⟩
  exact Nat.add_le_add (ha.2 hx) (hb.2 hy)

/-- Taking alternatives takes the smaller of their exact least sizes. -/
theorem least_unionCosts {A B : Set ℕ} {a b : ℕ}
    (ha : IsLeast A a) (hb : IsLeast B b) :
    IsLeast (A ∪ B) (min a b) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h]
    refine ⟨Or.inl ha.1, ?_⟩
    rintro z (hz | hz)
    · exact ha.2 hz
    · exact h.trans (hb.2 hz)
  · rw [min_eq_right h]
    refine ⟨Or.inr hb.1, ?_⟩
    rintro z (hz | hz)
    · exact h.trans (ha.2 hz)
    · exact hb.2 hz

def IsMinimum {α : Type*} (s : Set α) (cost : α → ℝ) (x : α) : Prop :=
  x ∈ s ∧ ∀ y ∈ s, cost x ≤ cost y

def IsMaximum {α : Type*} (s : Set α) (cost : α → ℝ) (x : α) : Prop :=
  x ∈ s ∧ ∀ y ∈ s, cost y ≤ cost x

/-- Product states need only their optima. Equality retains all tied pairs. -/
theorem product_minimum_iff {α β : Type*} (A : Set α) (B : Set β)
    (a : α → ℝ) (b : β → ℝ) (offset : ℝ) (x : α) (y : β) :
    IsMinimum (A ×ˢ B) (fun z => a z.1 + b z.2 + offset) (x, y) ↔
      IsMinimum A a x ∧ IsMinimum B b y := by
  constructor
  · rintro ⟨⟨hx, hy⟩, hopt⟩
    refine ⟨⟨hx, ?_⟩, ⟨hy, ?_⟩⟩
    · intro z hz
      have h := hopt (z, y) ⟨hz, hy⟩
      change a x + b y + offset ≤ a z + b y + offset at h
      linarith
    · intro z hz
      have h := hopt (x, z) ⟨hx, hz⟩
      change a x + b y + offset ≤ a x + b z + offset at h
      linarith
  · rintro ⟨⟨hx, ha⟩, ⟨hy, hb⟩⟩
    refine ⟨⟨hx, hy⟩, ?_⟩
    rintro ⟨u, v⟩ ⟨hu, hv⟩
    change a x + b y + offset ≤ a u + b v + offset
    linarith [ha u hu, hb v hv]

/-- Maximization has the same decomposition, with all tied witnesses. -/
theorem product_maximum_iff {α β : Type*} (A : Set α) (B : Set β)
    (a : α → ℝ) (b : β → ℝ) (offset : ℝ) (x : α) (y : β) :
    IsMaximum (A ×ˢ B) (fun z => a z.1 + b z.2 + offset) (x, y) ↔
      IsMaximum A a x ∧ IsMaximum B b y := by
  constructor
  · rintro ⟨⟨hx, hy⟩, hopt⟩
    refine ⟨⟨hx, ?_⟩, ⟨hy, ?_⟩⟩
    · intro z hz
      have h := hopt (z, y) ⟨hz, hy⟩
      change a z + b y + offset ≤ a x + b y + offset at h
      linarith
    · intro z hz
      have h := hopt (x, z) ⟨hx, hz⟩
      change a x + b z + offset ≤ a x + b y + offset at h
      linarith
  · rintro ⟨⟨hx, ha⟩, ⟨hy, hb⟩⟩
    refine ⟨⟨hx, hy⟩, ?_⟩
    rintro ⟨u, v⟩ ⟨hu, hv⟩
    change a u + b v + offset ≤ a x + b y + offset
    linarith [ha u hu, hb v hv]

end EulerSomborGrammar

/- ExactDomination -/
open SimpleGraph
open scoped Finset

namespace EulerSomborGrammar

/-- Every vertex of a finite rooted tree lies in the global root subtree. -/
theorem reachable_global_root {V : Type*} (T : SimpleGraph V) (hT : T.IsTree) (root v : V) :
    Below (parent T hT root) root v := by
  suffices h : ∀ n (w : V), T.dist w root = n → Below (parent T hT root) root w by
    exact h _ v rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro w hw
    by_cases eq : w = root
    · exact ⟨0, by simp [parentSteps, eq]⟩
    · obtain ⟨u, hu, _⟩ := uniqueStep T hT root w eq
      have hparent := (parent_iff T hT root w u).2 hu
      exact desc_of_desc_parent _ (ih (T.dist u root) (by omega) u rfl) hparent

/-- External domination is fixed precisely by the selected marked vertices. -/
def extraCoverage {V : Type*} (F : Set (Sym2 V)) (selectedMarks : Set V) (v : V) : Prop :=
  ∃ w ∈ selectedMarks, (SimpleGraph.fromEdgeSet F).Adj v w

/-- Freezing the marks determines the contribution of all non-tree edges. -/
theorem frozen_domination_iff {V : Type*} (T : SimpleGraph V) (hT : T.IsTree) (root : V)
    (F : Set (Sym2 V)) (marks selectedMarks chosen : Set V)
    (ends : ∀ v w, (SimpleGraph.fromEdgeSet F).Adj v w → w ∈ marks)
    (frozen : chosen ∩ marks = selectedMarks) :
    (∀ v, v ∈ chosen ∨ ∃ w ∈ chosen, (T ⊔ SimpleGraph.fromEdgeSet F).Adj v w) ↔
      ∀ v, Below (parent T hT root) root v →
        coveredBy (parent T hT root) (extraCoverage F selectedMarks) chosen v := by
  have extra v : extraCoverage F selectedMarks v ↔
      ∃ w ∈ chosen, (SimpleGraph.fromEdgeSet F).Adj v w := by
    rw [← frozen]
    constructor
    · rintro ⟨w, hw, h⟩
      exact ⟨w, hw.1, h⟩
    · rintro ⟨w, hw, h⟩
      exact ⟨w, ⟨hw, ends v w h⟩, h⟩
  rw [local_domination T hT root F chosen]
  constructor
  · intro h v _
    rcases h v with hv | hp | hc | he
    · exact Or.inl hv
    · exact Or.inr (Or.inr (Or.inl hp))
    · exact Or.inr (Or.inr (Or.inr hc))
    · exact Or.inr (Or.inl ((extra v).2 (by simpa only [SimpleGraph.fromEdgeSet_adj] using he)))
  · intro h v
    rcases h v (reachable_global_root T hT root v) with hv | he | hp | hc
    · exact Or.inl hv
    · exact Or.inr (Or.inr (Or.inr (by simpa only [SimpleGraph.fromEdgeSet_adj] using (extra v).1 he)))
    · exact Or.inr (Or.inl hp)
    · exact Or.inr (Or.inr (Or.inl hc))


/-- Internal domination is checked independently in each child subtree. The
    only missing witness from the child restriction is the selected root. -/
theorem proper_subtree_domination_iff {V : Type*} (p : V → Option V) (depth : V → ℕ)
    (parentDepth : ∀ {v w}, p v = some w → depth v = depth w + 1)
    (external : V → Prop) (chosen : Set V) (t : V) :
    (∀ v, Below p t v → v ≠ t → coveredBy p external chosen v) ↔
    (∀ c, p c = some t → ∀ v, Below p c v →
      coveredBy p external (chosen ∩ {x | Below p c x}) v ∨ (v = c ∧ t ∈ chosen)) := by
  constructor
  · intro h c hc v hv
    have hne : v ≠ t := by
      obtain ⟨k, hk⟩ := hv
      have hcDepth := parentDepth hc
      have hvDepth := steps_depth p depth parentDepth hk
      intro eq
      rw [eq] at hvDepth
      omega
    exact (child_coverage p external chosen hc hv).1 (h v (below_parent p hc hv) hne)
  · intro h v hv hne
    obtain ⟨c, ⟨hc, hvc⟩, _⟩ := unique_child_subtree p depth parentDepth hne hv
    exact (child_coverage p external chosen hc hvc).2 (h c hc v hvc)

/-- At the boundary of a child subtree, the only legal transfer of a
    domination witness is from the parent to the child root. -/
theorem child_subtree_transition {V : Type*} (p : V → Option V) (depth : V → ℕ)
    (parentDepth : ∀ {v w}, p v = some w → depth v = depth w + 1)
    (external : V → Prop) (chosen : Set V) (t : V) :
    (∀ v, Below p t v → v ≠ t → coveredBy p external chosen v) ↔
    ∀ c, p c = some t →
      (∀ v, Below p c v → v ≠ c → coveredBy p external (chosen ∩ {x | Below p c x}) v) ∧
      (coveredBy p external (chosen ∩ {x | Below p c x}) c ∨ t ∈ chosen) := by
  rw [proper_subtree_domination_iff p depth parentDepth external chosen t]
  constructor
  · intro h c hc
    refine ⟨?_, ?_⟩
    · intro v hv hne
      exact (h c hc v hv).resolve_right (fun bad => hne bad.1)
    · rcases h c hc c ⟨0, rfl⟩ with h | ⟨_, h⟩
      · exact Or.inl h
      · exact Or.inr h
  · intro h c hc v hv
    obtain ⟨inner, boundary⟩ := h c hc
    by_cases eq : v = c
    · subst v
      exact boundary.imp_right (fun h => ⟨rfl, h⟩)
    · exact Or.inl (inner v hv eq)


/-- Joining child selections and optionally adding the root preserves each
    selection exactly when restricted back to its child. -/
def gluedSelection {V : Type*} (p : V → Option V) (t : V) (chooseRoot : Prop)
    (child : V → Set V) : Set V :=
  {v | (v = t ∧ chooseRoot) ∨ ∃ c, p c = some t ∧ v ∈ child c}

theorem gluedSelection_spec {V : Type*} (p : V → Option V) (depth : V → ℕ)
    (parentDepth : ∀ {v w}, p v = some w → depth v = depth w + 1)
    (t : V) (chooseRoot : Prop) (child : V → Set V)
    (inside : ∀ c, p c = some t → ∀ v ∈ child c, Below p c v) :
    (∀ v ∈ gluedSelection p t chooseRoot child, Below p t v) ∧
    (t ∈ gluedSelection p t chooseRoot child ↔ chooseRoot) ∧
    (∀ c, p c = some t → gluedSelection p t chooseRoot child ∩ {v | Below p c v} = child c) := by
  have outside {c v : V} (hc : p c = some t) (hv : Below p c v) : v ≠ t := by
    obtain ⟨k, hk⟩ := hv
    have a := parentDepth hc
    have b := steps_depth p depth parentDepth hk
    intro eq
    rw [eq] at b
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro v hv
    rcases hv with ⟨rfl, _⟩ | ⟨c, hc, hv⟩
    · exact ⟨0, rfl⟩
    · exact below_parent p hc (inside c hc v hv)
  · constructor
    · intro hs
      rcases hs with ⟨_, h⟩ | ⟨c, hc, hi⟩
      · exact h
      · exact (outside hc (inside c hc t hi) rfl).elim
    · exact fun h => Or.inl ⟨rfl, h⟩
  · intro c hc
    ext v
    constructor
    · rintro ⟨hs, hv⟩
      rcases hs with ⟨eq, _⟩ | ⟨d, hd, hi⟩
      · exact (outside hc hv eq).elim
      · obtain ⟨_, _, unique⟩ := unique_child_subtree p depth parentDepth
          (outside hc hv) (below_parent p hc hv)
        have eq := (unique d ⟨hd, inside d hd v hi⟩).trans (unique c ⟨hc, hv⟩).symm
        simpa [eq] using hi
    · intro h
      exact ⟨Or.inr ⟨c,hc,h⟩, inside c hc v h⟩

/-- Every independently realizable collection of child choices glues to an
    actual selector. The condition on uncovered child roots is exact. -/
theorem glue_internal_domination {V : Type*} (p : V → Option V) (depth : V → ℕ)
    (parentDepth : ∀ {v w}, p v = some w → depth v = depth w + 1)
    (external : V → Prop) (t : V) (chooseRoot : Prop) (child : V → Set V)
    (inside : ∀ c, p c = some t → ∀ v ∈ child c, Below p c v) :
    (∀ v, Below p t v → v ≠ t → coveredBy p external (gluedSelection p t chooseRoot child) v) ↔
    ∀ c, p c = some t →
      (∀ v, Below p c v → v ≠ c → coveredBy p external (child c) v) ∧
      (coveredBy p external (child c) c ∨ chooseRoot) := by
  obtain ⟨_, root, restrictions⟩ := gluedSelection_spec p depth parentDepth t chooseRoot child inside
  rw [child_subtree_transition p depth parentDepth external]
  apply forall_congr'
  intro c
  constructor <;> intro h hc <;> simpa only [root, restrictions c hc] using h hc


/-- At the glued root the state is decided by the root choice, external
    domination, and whether any child root is selected. -/
theorem glue_root_domination {V : Type*} (p : V → Option V) (depth : V → ℕ)
    (parentDepth : ∀ {v w}, p v = some w → depth v = depth w + 1)
    (external : V → Prop) (t : V) (chooseRoot : Prop) (child : V → Set V)
    (inside : ∀ c, p c = some t → ∀ v ∈ child c, Below p c v) :
    coveredBy p external (gluedSelection p t chooseRoot child) t ↔
    chooseRoot ∨ external t ∨ (∃ c, p c = some t ∧ c ∈ child c) := by
  obtain ⟨localOnly, root, restrictions⟩ := gluedSelection_spec p depth parentDepth t chooseRoot child inside
  rw [root_coverage p depth parentDepth external _ t localOnly, root]
  have mem {c : V} (hc : p c = some t) :
      c ∈ gluedSelection p t chooseRoot child ↔ c ∈ child c := by
    have hcBelow : Below p c c := ⟨0, rfl⟩
    rw [← restrictions c hc]
    exact ⟨fun h => ⟨h,hcBelow⟩, fun h => h.1⟩
  have h : (∃ c ∈ gluedSelection p t chooseRoot child, p c = some t) ↔
      (∃ c, p c = some t ∧ c ∈ child c) := by
    constructor
    · rintro ⟨c, h, hc⟩
      exact ⟨c, hc, (mem hc).1 h⟩
    · rintro ⟨c, hc, h⟩
      exact ⟨c, (mem hc).2 h, hc⟩
  rw [h]


/-- The selector objective is an exact sum over the independent children. -/
theorem glue_cardinality {V : Type*} [Fintype V] [DecidableEq V]
    (p : V → Option V) (depth : V → ℕ)
    (parentDepth : ∀ {v w}, p v = some w → depth v = depth w + 1)
    (t : V) (chooseRoot : Prop) [Decidable chooseRoot] (child : V → Finset V)
    (inside : ∀ c, p c = some t → ∀ v ∈ child c, Below p c v) :
    (by
      classical
      exact #(Finset.univ.filter (· ∈ gluedSelection p t chooseRoot (fun c => ↑(child c)))) =
        (if chooseRoot then 1 else 0) + ∑ c ∈ Finset.univ.filter (fun c => p c = some t), #(child c)) := by
  classical
  let S : Finset V := Finset.univ.filter (· ∈ gluedSelection p t chooseRoot (fun c => ↑(child c)))
  have hm (v : V) : v ∈ S ↔ v ∈ gluedSelection p t chooseRoot (fun c => ↑(child c)) := by simp [S]
  obtain ⟨localOnly, root, restrictions⟩ := gluedSelection_spec p depth parentDepth t chooseRoot
    (fun c => ↑(child c)) inside
  have root' : t ∈ S ↔ chooseRoot := (hm t).trans root
  have part (c : V) (hc : c ∈ Finset.univ.filter (fun c => p c = some t)) :
      S.filter (fun v => Below p c v) = child c := by
    have eq : p c = some t := (Finset.mem_filter.mp hc).2
    ext v
    rw [Finset.mem_filter, hm]
    exact Iff.of_eq (congrArg (v ∈ ·) (restrictions c eq))
  change #S = _
  rw [selected_card_partition p depth parentDepth t S (fun v hv => localOnly v ((hm v).1 hv)), if_congr root' rfl rfl]
  congr 1
  exact Finset.sum_congr rfl (fun c hc => congrArg Finset.card (part c hc))

end EulerSomborGrammar

/- DPAssembly -/
open SimpleGraph
open scoped Finset

namespace EulerSomborGrammar

open RootStatus

/-- The mark choices fixed for the whole graph, restricted to local vertices. -/
def honorsMarks {V : Type*} (marks selectedMarks : Set V) (chosen : Finset V) (v : V) : Prop :=
  v ∈ marks → (v ∈ chosen ↔ v ∈ selectedMarks)

/-- The root statuses used by the domination recurrence. -/
def hasStatus {V : Type*} (p : V → Option V) (external : V → Prop)
    (t : V) (chosen : Finset V) : RootStatus → Prop
  | selected => t ∈ chosen
  | covered => t ∉ chosen ∧ coveredBy p external (chosen : Set V) t
  | needsParent => t ∉ chosen ∧ ¬coveredBy p external (chosen : Set V) t

/-- Attainable selector sizes for a subtree, with all proper descendants dominated. -/
def subtreeOptions {V : Type*} (p : V → Option V) (external : V → Prop)
    (marks selectedMarks : Set V) (t : V) : Options := fun status =>
  {n | ∃ chosen : Finset V, #chosen = n ∧
    (∀ v ∈ chosen, Below p t v) ∧
    (∀ v, Below p t v → honorsMarks marks selectedMarks chosen v) ∧
    (∀ v, Below p t v → v ≠ t → coveredBy p external (chosen : Set V) v) ∧
    hasStatus p external t chosen status}

private theorem status_exists {V : Type*} (p : V → Option V) (external : V → Prop)
    (t : V) (chosen : Finset V) : ∃ s, hasStatus p external t chosen s := by
  classical
  by_cases h : t ∈ chosen
  · exact ⟨selected,h⟩
  by_cases hc : coveredBy p external (chosen : Set V) t
  · exact ⟨covered,h,hc⟩
  · exact ⟨needsParent,h,hc⟩

private theorem status_selected {V : Type*} (p : V → Option V) (external : V → Prop)
    (t : V) (chosen : Finset V) (s : RootStatus) (h : hasStatus p external t chosen s) :
    s = selected ↔ t ∈ chosen := by
  cases s <;> simp_all [hasStatus]

private theorem status_dominated {V : Type*} (p : V → Option V) (external : V → Prop)
    (t : V) (chosen : Finset V) (s : RootStatus) (h : hasStatus p external t chosen s) :
    s ≠ needsParent ↔ coveredBy p external (chosen : Set V) t := by
  cases s with
  | selected => exact ⟨fun _ => Or.inl h, fun _ => by decide⟩
  | covered => simp [hasStatus] at h; simp [h.2]
  | needsParent => simp [hasStatus] at h; simp [h.2]

/-- A forest chooses independently from each child option and can record a selected root. -/
private theorem forestWitness_iff {V : Type*} [DecidableEq V] (o : V → Options)
    (allow : RootStatus → Prop) (xs : List V) (hn : xs.Nodup) (ss : List RootStatus) (n : ℕ) :
    ForestWitness allow (xs.map o) ss n ↔
    ∃ (status : V → RootStatus) (cost : V → ℕ), ss = xs.map status ∧
      n = (xs.map cost).sum ∧ ∀ c ∈ xs, allow (status c) ∧ cost c ∈ o c (status c) := by
  induction xs generalizing ss n with
  | nil =>
    constructor
    · intro hw
      cases hw
      exact ⟨fun _ => selected, fun _ => 0, rfl, rfl, by simp⟩
    · rintro ⟨_, _, rfl, rfl, _⟩
      exact .nil
  | cons x xs ih =>
    obtain ⟨hx,hxs⟩ := List.nodup_cons.mp hn
    constructor
    · intro hw
      cases hw with
      | @cons _ _ s ss a b hs ha hw =>
        obtain ⟨status,cost,rfl,rfl,h⟩ := (ih hxs _ _).mp hw
        have hm : ∀ c ∈ xs, c ≠ x := fun c hc hcx => hx (hcx ▸ hc)
        refine ⟨Function.update status x s, Function.update cost x a, ?_, ?_, ?_⟩
        · simp only [List.map_cons, Function.update_self]
          congr 1
          exact List.map_congr_left fun c hc => (Function.update_of_ne (hm c hc) s status).symm
        · simp only [List.map_cons, Function.update_self, List.sum_cons]
          congr 2
          exact List.map_congr_left fun c hc => (Function.update_of_ne (hm c hc) a cost).symm
        · intro c hc
          rcases List.mem_cons.mp hc with rfl | hc
          · simpa using And.intro hs ha
          · simpa [Function.update_of_ne (hm c hc)] using h c hc
    · rintro ⟨status,cost,rfl,rfl,h⟩
      exact .cons (h x (by simp)).1 (h x (by simp)).2
        ((ih hxs _ _).2 ⟨status,cost,rfl,rfl,fun c hc => h c (by simp [hc])⟩)

private theorem forest_costs_iff {V : Type*} [DecidableEq V] (o : V → Options)
    (allow : RootStatus → Prop) (flag : Prop) (xs : Finset V) (n : ℕ) :
    (∃ ss, (flag → selected ∈ ss) ∧ ForestWitness allow (xs.toList.map o) ss n) ↔
      ∃ (status : V → RootStatus) (cost : V → ℕ),
        n = ∑ c ∈ xs, cost c ∧
        (flag → ∃ c ∈ xs, status c = selected) ∧
        (∀ c ∈ xs, allow (status c) ∧ cost c ∈ o c (status c)) := by
  have h := forestWitness_iff o allow xs.toList (Finset.nodup_toList xs)
  have he (cost : V → ℕ) : (xs.toList.map cost).sum = ∑ c ∈ xs, cost c := by
    simp
  constructor
  · rintro ⟨ss,hm,hw⟩
    obtain ⟨status,cost,rfl,hcost,ha⟩ := (h ss n).1 hw
    exact ⟨status,cost,hcost.trans (he cost),by simpa using hm,by simpa using ha⟩
  · rintro ⟨status,cost,hcost,hm,ha⟩
    exact ⟨_,by simpa using hm,(h _ n).2 ⟨status,cost,rfl,hcost.trans (he cost).symm,by simpa using ha⟩⟩

private def validChild : RootStatus → RootStatus → Prop
  | selected, _ => True
  | covered, s => s ≠ needsParent
  | needsParent, s => s = covered

private theorem validChild_iff (s c : RootStatus) :
    validChild s c ↔ (c ≠ needsParent ∨ s = selected) ∧ (s = needsParent → c ≠ selected) := by
  cases s <;> cases c <;> simp [validChild]

/-- Joining the locally realizable options gives precisely the feasible root options. -/
private theorem subtreeOptions_iff {V : Type*} [Fintype V] [DecidableEq V]
    (p : V → Option V) (depth : V → ℕ)
    (parentDepth : ∀ {v w}, p v = some w → depth v = depth w + 1)
    (external : V → Prop) (marks selectedMarks : Set V) (t : V) (s : RootStatus) (n : ℕ) :
    n ∈ subtreeOptions p external marks selectedMarks t s ↔
    (t ∈ marks → (s = selected ↔ t ∈ selectedMarks)) ∧
    (s = needsParent → ¬external t) ∧
    ∃ (status : V → RootStatus) (cost : V → ℕ),
      n = (if s = selected then 1 else 0) + ∑ c ∈ Finset.univ.filter (fun c => p c = some t), cost c ∧
      (s = covered → ¬external t → ∃ c, p c = some t ∧ status c = selected) ∧
      (∀ c, p c = some t → validChild s (status c) ∧
        cost c ∈ subtreeOptions p external marks selectedMarks c (status c)) := by
  classical
  constructor
  · rintro ⟨chosen,rfl,inside,marksOK,internal,rootStatus⟩
    let child := fun c => chosen.filter (fun v => Below p c v)
    have restrict c : (child c : Set V) = (chosen : Set V) ∩ {x | Below p c x} := by
      ext v
      simp [child]
    choose status validStatus using fun c => status_exists p external c (child c)
    have rootSelected := status_selected p external t chosen s rootStatus
    have childSelected c := status_selected p external c (child c) (status c) (validStatus c)
    have childDom c := status_dominated p external c (child c) (status c) (validStatus c)
    have internal' := (child_subtree_transition p depth parentDepth external (chosen : Set V) t).mp internal
    have atRoot := root_coverage p depth parentDepth external (chosen : Set V) t inside
    refine ⟨fun ht => rootSelected.trans (marksOK t ⟨0,rfl⟩ ht), ?_, status, fun c => #(child c), ?_, ?_, ?_⟩
    · rintro rfl ht
      exact rootStatus.2 (atRoot.2 (Or.inr (Or.inl ht)))
    · rw [if_congr rootSelected rfl rfl]
      exact selected_card_partition p depth parentDepth t chosen inside
    · rintro rfl ht
      rcases atRoot.1 rootStatus.2 with hs | he | ⟨c,hc,hparent⟩
      · exact (rootStatus.1 hs).elim
      · exact (ht he).elim
      · exact ⟨c,hparent,(childSelected c).2 (Finset.mem_filter.mpr ⟨hc,⟨0,rfl⟩⟩)⟩
    · intro c hc
      obtain ⟨inner,boundary⟩ := internal' c hc
      rw [← restrict c] at inner boundary
      refine ⟨(validChild_iff s (status c)).2 ⟨boundary.imp (childDom c).2 rootSelected.2, ?_⟩,
        child c,rfl,?_,?_,inner,validStatus c⟩
      · rintro rfl hselected
        have hmem := (childSelected c).mp hselected
        exact rootStatus.2 (atRoot.2 (Or.inr (Or.inr ⟨c,(Finset.mem_filter.mp hmem).1,hc⟩)))
      · exact fun v hv => (Finset.mem_filter.mp hv).2
      · intro v hv hm
        simpa [child, hv] using marksOK v (below_parent p hc hv) hm
  · rintro ⟨rootMarks,notExternal,status,cost,rfl,hasChosen,childOpt⟩
    choose chooseChild hChoose using fun c hc => (childOpt c hc).2
    let child := fun c => if hc : p c = some t then chooseChild c hc else ∅
    have childSpec c (hc : p c = some t) := hChoose c hc
    have childInside c (hc : p c = some t) : ∀ v ∈ child c, Below p c v := by
      simpa only [child, dite_eq_left hc] using (childSpec c hc).2.1
    let chosen : Finset V := Finset.univ.filter (· ∈ gluedSelection p t (s = selected) (fun c => ↑(child c)))
    have coeChosen : (chosen : Set V) = gluedSelection p t (s = selected) (fun c => ↑(child c)) := by
      ext v
      simp [chosen]
    obtain ⟨inside,atRoot,restrict⟩ := gluedSelection_spec p depth parentDepth
      t (s = selected) (fun c => ↑(child c)) childInside
    rw [← coeChosen] at inside atRoot restrict
    have childStatus (c) (hc : p c = some t) : hasStatus p external c (child c) (status c) := by
      simpa only [child, dite_eq_left hc] using (childSpec c hc).2.2.2.2
    have childD c hc := status_dominated p external c (child c) (status c) (childStatus c hc)
    have childS c hc := status_selected p external c (child c) (status c) (childStatus c hc)
    have rootDom := glue_root_domination p depth parentDepth external t (s = selected)
      (fun c => ↑(child c)) childInside
    rw [← coeChosen] at rootDom
    refine ⟨chosen, ?_,inside,?_,?_,?_⟩
    · change #(Finset.univ.filter (· ∈ gluedSelection p t (s = selected) (fun c => ↑(child c)))) = _
      rw [glue_cardinality p depth parentDepth t _ child childInside]
      congr 1
      exact Finset.sum_congr rfl fun c hc => by
        have hp := (Finset.mem_filter.mp hc).2
        simpa only [child, dite_eq_left hp] using (childSpec c hp).1
    · intro v hv hm
      by_cases he : v = t
      · subst v
        exact atRoot.trans (rootMarks hm)
      · obtain ⟨c,⟨hc,hv⟩,_⟩ := unique_child_subtree p depth parentDepth he hv
        have heq : v ∈ chosen ↔ v ∈ child c := by
          change v ∈ (chosen : Set V) ↔ v ∈ (child c : Set V)
          rw [← restrict c hc]
          exact ⟨fun h => ⟨h,hv⟩,fun h => h.1⟩
        have h := (childSpec c hc).2.2.1 v hv hm
        exact heq.trans (by simpa only [child, dite_eq_left hc] using h)
    · rw [coeChosen, glue_internal_domination p depth parentDepth external t _ _ childInside]
      intro c hc
      have inner := (childSpec c hc).2.2.2.1
      refine ⟨?_, ((validChild_iff s (status c)).1 (childOpt c hc).1).1.imp (childD c hc).1 id⟩
      simpa only [child, dite_eq_left hc] using inner
    · cases s with
      | selected => exact atRoot.2 rfl
      | covered =>
        refine ⟨?_, rootDom.2 ?_⟩
        · intro ht
          cases atRoot.1 ht
        · by_cases he : external t
          · exact Or.inr (Or.inl he)
          · obtain ⟨c,hc,hs⟩ := hasChosen rfl he
            exact Or.inr (Or.inr ⟨c,hc,(childS c hc).1 hs⟩)
      | needsParent =>
        refine ⟨?_, ?_⟩
        · intro ht
          cases atRoot.1 ht
        · intro ht
          rcases rootDom.1 ht with h | h | ⟨c,hc,hsel⟩
          · cases h
          · exact notExternal rfl h
          · exact ((validChild_iff needsParent (status c)).1 (childOpt c hc).1).2 rfl ((childS c hc).2 hsel)

/-- The exact domination transition in the list-based formulation of the recurrence. -/
theorem subtreeOptions_eq_rootTotals {V : Type*} [Fintype V] [DecidableEq V]
    (p : V → Option V) (depth : V → ℕ)
    (parentDepth : ∀ {v w}, p v = some w → depth v = depth w + 1)
    (external : V → Prop) (marks selectedMarks : Set V) (t : V)
    [Decidable (t ∈ marks)] [Decidable (t ∈ selectedMarks)] [Decidable (external t)] :
    subtreeOptions p external marks selectedMarks t =
      rootTotals (decide (t ∈ marks → t ∈ selectedMarks))
        (decide (t ∈ marks → t ∉ selectedMarks)) (decide (external t))
        ((Finset.univ.filter (fun c => p c = some t)).toList.map
           (subtreeOptions p external marks selectedMarks)) := by
  let xs : Finset V := Finset.univ.filter (fun c => p c = some t)
  let o := subtreeOptions p external marks selectedMarks
  have memChild (c : V) : c ∈ xs ↔ p c = some t := by simp [xs]
  have basic (allow : RootStatus → Prop) (n : ℕ) :
      n ∈ totals allow (xs.toList.map o) ↔
        ∃ (status : V → RootStatus) (cost : V → ℕ),
          n = ∑ c ∈ xs, cost c ∧ ∀ c, p c = some t → allow (status c) ∧ cost c ∈ o c (status c) := by
    simpa [totals, memChild] using forest_costs_iff o allow False xs n
  have someChild (n : ℕ) :
      n ∈ someSelected (xs.toList.map o) ↔
        ∃ (status : V → RootStatus) (cost : V → ℕ),
          n = ∑ c ∈ xs, cost c ∧ (∃ c, p c = some t ∧ status c = selected) ∧
            ∀ c, p c = some t → status c ≠ needsParent ∧ cost c ∈ o c (status c) := by
    simp only [someSelected, Set.mem_ofPred_eq]
    simpa [memChild] using forest_costs_iff o (· ≠ needsParent) True xs n
  funext s
  ext n
  rw [subtreeOptions_iff p depth parentDepth external marks selectedMarks]
  change _ ↔ n ∈ rootTotals _ _ _ (xs.toList.map o) s
  have selectBridge : n ∈ joinCosts {1} (totals (fun _ => True) (xs.toList.map o)) ↔
      ∃ (status : V → RootStatus) (cost : V → ℕ),
        n = 1 + ∑ c ∈ xs, cost c ∧ ∀ c, p c = some t → cost c ∈ o c (status c) := by
    constructor
    · rintro ⟨_, hr, n', hn', he⟩
      obtain rfl : _ = 1 := hr
      obtain ⟨status,cost,rfl,hchild⟩ := (basic _ _).1 hn'
      exact ⟨status,cost,he,by simpa using hchild⟩
    · rintro ⟨status,cost,he,hchild⟩
      exact ⟨1, rfl, _, (basic _ _).2 ⟨status,cost,rfl,by simpa using hchild⟩, he⟩
  cases s with
  | selected =>
    by_cases hm : t ∈ marks <;> by_cases hs : t ∈ selectedMarks <;>
      simp [rootTotals, hm, hs, validChild, selectBridge] <;> rfl
  | covered =>
    by_cases he : external t <;> by_cases hm : t ∈ marks <;> by_cases hs : t ∈ selectedMarks <;>
      simp [rootTotals, hm, hs, he, validChild, basic, someChild] <;> rfl
  | needsParent =>
    by_cases he : external t <;> by_cases hm : t ∈ marks <;> by_cases hs : t ∈ selectedMarks <;>
      simp [rootTotals, hm, hs, he, validChild, basic] <;> rfl

/-- A depth-bounded bottom-up evaluation of the exact selector-size recurrence. -/
noncomputable def dpOptions {V : Type*} [Fintype V] [DecidableEq V]
    (p : V → Option V) (external : V → Prop) (marks selectedMarks : Set V) : ℕ → V → Options
  | 0, _ => fun _ => ∅
  | fuel + 1, t => by
    classical
    exact rootTotals (decide (t ∈ marks → t ∈ selectedMarks))
      (decide (t ∈ marks → t ∉ selectedMarks)) (decide (external t))
      ((Finset.univ.filter (fun c => p c = some t)).toList.map
        (dpOptions p external marks selectedMarks fuel))

/-- The bottom-up recurrence computes exactly the feasible selector sizes in each state. -/
theorem dpOptions_exact {V : Type*} [Fintype V] [DecidableEq V]
    (p : V → Option V) (depth : V → ℕ)
    (parentDepth : ∀ {v w}, p v = some w → depth v = depth w + 1)
    (external : V → Prop) (marks selectedMarks : Set V) (fuel : ℕ) (t : V)
    (enough : ∀ v, Below p t v → depth v < fuel + depth t) :
    dpOptions p external marks selectedMarks fuel t = subtreeOptions p external marks selectedMarks t := by
  classical
  induction fuel generalizing t with
  | zero => have h := enough t ⟨0,rfl⟩; omega
  | succ fuel ih =>
    rw [dpOptions, subtreeOptions_eq_rootTotals p depth parentDepth external marks selectedMarks t]
    congr 1
    apply List.map_congr_left
    intro c hc
    have hp := (Finset.mem_filter.mp (Finset.mem_toList.mp hc)).2
    apply ih c
    intro v hv
    have h := enough v (below_parent p hp hv)
    have hd := parentDepth hp
    omega

/-- The sizes attained by dominating sets of the given simple graph. -/
def dominatingSizes {V : Type*} (G : SimpleGraph V) : Set ℕ :=
  {n | ∃ chosen : Finset V, #chosen = n ∧ ∀ v, v ∈ chosen ∨ ∃ w ∈ chosen, G.Adj v w}

/-- The top-level evaluation enumerates all mark patterns and discards the
    unsupported root state. -/
noncomputable def dpDominatingSizes {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (hT : T.IsTree) (root : V) (F : Set (Sym2 V))
    (marks : Set V) (fuel : ℕ) : Set ℕ :=
  {n | ∃ selectedMarks ⊆ marks, ∃ s ≠ needsParent,
    n ∈ dpOptions (parent T hT root) (extraCoverage F selectedMarks) marks selectedMarks fuel root s}

/-- The least size computed at the root is the graph's domination number. -/
theorem dpDominatingSizes_exact {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (hT : T.IsTree) (root : V) (F : Set (Sym2 V)) (marks : Set V)
    (ends : ∀ v w, (SimpleGraph.fromEdgeSet F).Adj v w → w ∈ marks)
    (fuel : ℕ) (enough : ∀ v, T.dist v root < fuel) :
    dpDominatingSizes T hT root F marks fuel = dominatingSizes (T ⊔ SimpleGraph.fromEdgeSet F) := by
  let p := parent T hT root
  let depth : V → ℕ := fun v => T.dist v root
  have parentDepth : ∀ {v w}, p v = some w → depth v = depth w + 1 :=
    fun {v w} h => ((parent_iff T hT root v w).1 h).2.symm
  have exactRoot (selectedMarks : Set V) :
      dpOptions p (extraCoverage F selectedMarks) marks selectedMarks fuel root =
      subtreeOptions p (extraCoverage F selectedMarks) marks selectedMarks root :=
    dpOptions_exact p depth parentDepth _ _ _ fuel root (fun v _ => by simpa [depth] using enough v)
  have reached v := reachable_global_root T hT root v
  ext n
  constructor
  · rintro ⟨selectedMarks,hsubset,s,hs,h⟩
    change n ∈ dpOptions p _ marks _ fuel root s at h
    rw [exactRoot] at h
    obtain ⟨chosen,rfl,_,fixed,inside,status⟩ := h
    have frozen : (chosen : Set V) ∩ marks = selectedMarks := by
      ext v
      exact ⟨fun hv => (fixed v (reached v) hv.2).1 hv.1, fun hv =>
        ⟨(fixed v (reached v) (hsubset hv)).2 hv,hsubset hv⟩⟩
    refine ⟨chosen,rfl,(frozen_domination_iff T hT root F marks selectedMarks _ ends frozen).2 ?_⟩
    intro v hv
    by_cases he : v = root
    · subst v
      exact (status_dominated p (extraCoverage F selectedMarks) root chosen s status).1 hs
    · exact inside v hv he
  · rintro ⟨chosen,rfl,h⟩
    let selectedMarks := (chosen : Set V) ∩ marks
    have all := (frozen_domination_iff T hT root F marks selectedMarks _ ends rfl).1 h
    obtain ⟨s,status⟩ := status_exists p (extraCoverage F selectedMarks) root chosen
    have hs := (status_dominated p (extraCoverage F selectedMarks) root chosen s status).2 (all root (reached root))
    refine ⟨selectedMarks,Set.inter_subset_right,s,hs,?_⟩
    change _ ∈ dpOptions p _ marks _ fuel root s
    rw [exactRoot]
    exact ⟨chosen,rfl,fun v _ => reached v,fun v _ hv => ⟨fun h => ⟨h,hv⟩,fun h => h.1⟩,
      fun v hv _ => all v hv,status⟩

end EulerSomborGrammar

/- GraphAssembly -/
open SimpleGraph
open scoped Finset

namespace EulerSomborGrammar

/-- The three possible marked chord arrangements for the source problem. -/
inductive ChordPattern {V : Type*} [DecidableEq V] : ℕ → Finset (Sym2 V) → Prop
  | single (a b : V) (ab : a ≠ b) : ChordPattern 1 {s(a,b)}
  | incident (a b c : V) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
      ChordPattern 2 {s(a,b), s(a,c)}
  | disjoint (a b c d : V) (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
      (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) : ChordPattern 2 {s(a,b), s(c,d)}

theorem ChordPattern.sound {V : Type*} [DecidableEq V] {r} {F : Finset (Sym2 V)}
    (h : ChordPattern r F) : #F = r ∧ ∀ e ∈ F, ¬e.IsDiag := by
  cases h with
  | single a b hab => simp [hab]
  | incident a b c hab hac hbc => simp [hab, hac, hbc]
  | disjoint a b c d hab hac had hbc hbd hcd => simp [hab, hac, had, hbc, hbd, hcd]

/-- A marked spanning-tree representation. Chords are distinct from tree edges. -/
structure GraphCode (V : Type*) [DecidableEq V] (r : ℕ) where
  tree : SimpleGraph V
  tree_ok : tree.IsTree
  root : V
  chords : Finset (Sym2 V)
  pattern : ChordPattern r chords
  fresh : Disjoint tree.edgeSet (chords : Set (Sym2 V))

abbrev GraphCode.graph {V : Type*} [DecidableEq V] {r : ℕ} (c : GraphCode V r) : SimpleGraph V :=
  c.tree ⊔ SimpleGraph.fromEdgeSet c.chords

private theorem GraphCode.chordEdges {V : Type*} [DecidableEq V] {r : ℕ} (c : GraphCode V r) :
    (SimpleGraph.fromEdgeSet (c.chords : Set (Sym2 V))).edgeSet = c.chords := by
  rw [edgeSet_fromEdgeSet]
  ext e
  exact ⟨fun h => h.1, fun he => ⟨he, c.pattern.sound.2 e he⟩⟩

/-- Every graph generated by a code lies in the connected graph domain of excess `r`. -/
theorem GraphCode.domain {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ} (c : GraphCode V r) :
    c.graph.Connected ∧ Nat.card c.graph.edgeSet + 1 = Fintype.card V + r := by
  classical
  let E := SimpleGraph.fromEdgeSet (c.chords : Set (Sym2 V))
  have edgeEq : E.edgeFinset = c.chords := by
    rw [← Finset.coe_inj, coe_edgeFinset, c.chordEdges]
  have hdisj : Disjoint c.tree.edgeFinset c.chords := by
    simpa only [← Finset.disjoint_coe, coe_edgeFinset] using c.fresh
  refine ⟨c.tree_ok.connected.mono le_sup_left, ?_⟩
  have htree := c.tree_ok.card_edgeFinset
  rw [Nat.card_eq_fintype_card, ← Set.toFinset_card, ← edgeFinset, edgeFinset_sup, edgeEq, Finset.card_union_of_disjoint hdisj,
    c.pattern.sound.1]
  omega

/-- Every connected graph of excess one or two is generated by a code. -/
theorem graphCode_complete {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (r : ℕ) (hr : r = 1 ∨ r = 2) (hG : G.Connected)
    (excess : Nat.card G.edgeSet + 1 = Fintype.card V + r) :
    ∃ c : GraphCode V r, c.graph = G := by
  classical
  obtain ⟨root⟩ := hG.nonempty
  have excess' : #G.edgeFinset + 1 = Fintype.card V + r := by
    simpa [Nat.card_eq_fintype_card, edgeFinset] using excess
  obtain ⟨T, F, ht, hcard, hf, hloop, rfl⟩ := spanning_excess G hG r excess'
  have hp : ChordPattern r F := by
    rcases hr with rfl | rfl
    · obtain ⟨a,b,hab,rfl⟩ := one_chord_pattern F hcard hloop
      exact .single a b hab
    · rcases two_chord_patterns F hcard hloop with ⟨a,b,c,hab,hac,hbc,rfl⟩ |
        ⟨a,b,c,d,hab,hac,had,hbc,hbd,hcd,rfl⟩
      · exact .incident a b c hab hac hbc
      · exact .disjoint a b c d hab hac had hbc hbd hcd
  exact ⟨⟨T,ht,root,F,hp,hf⟩,rfl⟩

/-- The marked vertices are exactly the endpoints of chords. -/
def GraphCode.marks {V : Type*} [DecidableEq V] {r : ℕ} (c : GraphCode V r) : Set V :=
  {v | ∃ e ∈ c.chords, v ∈ e}

/-- For a graph code the order supplies enough fuel for the domination recurrence. -/
noncomputable def GraphCode.domSizes {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    (c : GraphCode V r) : Set ℕ :=
  dpDominatingSizes c.tree c.tree_ok c.root c.chords c.marks (Fintype.card V)

theorem GraphCode.domSizes_exact {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    (c : GraphCode V r) : c.domSizes = dominatingSizes c.graph := by
  classical
  apply dpDominatingSizes_exact
  · intro v w h
    exact ⟨s(v,w), h.1, Sym2.mem_mk_right _ _⟩
  · intro v
    obtain ⟨p,hpath,hp⟩ := (c.tree_ok.connected v c.root).exists_path_of_dist
    rw [← hp]
    exact hpath.length_lt

/-- Score computed by the tree-edge charges and the final chord charges. -/
noncomputable def GraphCode.score {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    (c : GraphCode V r) : ℝ :=
  letI : Fintype c.tree.edgeSet := Fintype.ofFinite _
  (∑ e ∈ c.tree.edgeFinset, edgeWeight c.graph e) + ∑ e ∈ c.chords, edgeWeight c.graph e

/-- The ordinary graph objective with canonical classical finiteness. -/
noncomputable def graphScore {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ :=
  letI : Fintype G.edgeSet := Fintype.ofFinite _
  index G

theorem GraphCode.score_exact {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    (c : GraphCode V r) : c.score = graphScore c.graph := by
  let _ : Fintype c.tree.edgeSet := Fintype.ofFinite _
  let _ : Fintype c.graph.edgeSet := Fintype.ofFinite _
  let E := SimpleGraph.fromEdgeSet (c.chords : Set (Sym2 V))
  let _ : Fintype E.edgeSet := Fintype.ofFinite _
  have edgeEq : E.edgeFinset = c.chords := by
    rw [← Finset.coe_inj, coe_edgeFinset, c.chordEdges]
  have hdisj : Disjoint c.tree.edgeFinset c.chords := by
    simpa only [← Finset.disjoint_coe, coe_edgeFinset] using c.fresh
  change (∑ e ∈ c.tree.edgeFinset, edgeWeight c.graph e) + ∑ e ∈ c.chords, edgeWeight c.graph e =
    ∑ e ∈ c.graph.edgeFinset, edgeWeight c.graph e
  rw [show c.graph.edgeFinset = c.tree.edgeFinset ∪ c.chords by rw [edgeFinset_sup, edgeEq],
      Finset.sum_union hdisj]

/-- The source problem's graph slice at a fixed vertex type, excess and domination number. -/
def graphSlice {V : Type*} [Fintype V] (r gamma : ℕ) : Set (SimpleGraph V) :=
  {G | G.Connected ∧ Nat.card G.edgeSet + 1 = Fintype.card V + r ∧ IsLeast (dominatingSizes G) gamma}

/-- The matching code slice, selected using the top domination recurrence. -/
noncomputable def codeSlice (V : Type*) [Fintype V] [DecidableEq V] (r gamma : ℕ) : Set (GraphCode V r) :=
  {c | IsLeast c.domSizes gamma}

/-- Feasible graph instances are exactly the images of feasible codes. -/
theorem graphSlice_eq {V : Type*} [Fintype V] [DecidableEq V] (r gamma : ℕ)
    (hr : r = 1 ∨ r = 2) :
    GraphCode.graph '' codeSlice V r gamma = graphSlice r gamma := by
  ext G
  constructor
  · rintro ⟨c,hc,rfl⟩
    exact ⟨c.domain.1,c.domain.2,c.domSizes_exact ▸ hc⟩
  · rintro ⟨hG,he,hγ⟩
    obtain ⟨c,rfl⟩ := graphCode_complete G r hr hG he
    refine ⟨c,?_,rfl⟩
    change IsLeast c.domSizes gamma
    simpa only [c.domSizes_exact] using hγ

/-- Minimizers on the graph slice are exactly the images of minimum-score codes. -/
theorem graph_minimum_iff {V : Type*} [Fintype V] [DecidableEq V] (r gamma : ℕ)
    (hr : r = 1 ∨ r = 2) (G : SimpleGraph V) :
    IsMinimum (graphSlice r gamma) graphScore G ↔
      ∃ c : GraphCode V r, c.graph = G ∧ IsMinimum (codeSlice V r gamma) GraphCode.score c := by
  rw [← graphSlice_eq r gamma hr]
  constructor
  · rintro ⟨⟨c,hc,rfl⟩,hmin⟩
    refine ⟨c,rfl,hc,fun d hd => ?_⟩
    rw [c.score_exact, d.score_exact]
    exact hmin _ ⟨d,hd,rfl⟩
  · rintro ⟨c,rfl,hc,hmin⟩
    refine ⟨⟨c,hc,rfl⟩,?_⟩
    rintro _ ⟨d,hd,rfl⟩
    rw [← c.score_exact, ← d.score_exact]
    exact hmin d hd

/-- Maximizers on the graph slice are exactly the images of maximum-score codes. -/
theorem graph_maximum_iff {V : Type*} [Fintype V] [DecidableEq V] (r gamma : ℕ)
    (hr : r = 1 ∨ r = 2) (G : SimpleGraph V) :
    IsMaximum (graphSlice r gamma) graphScore G ↔
      ∃ c : GraphCode V r, c.graph = G ∧ IsMaximum (codeSlice V r gamma) GraphCode.score c := by
  rw [← graphSlice_eq r gamma hr]
  constructor
  · rintro ⟨⟨c,hc,rfl⟩,hmax⟩
    refine ⟨c,rfl,hc,fun d hd => ?_⟩
    rw [c.score_exact, d.score_exact]
    exact hmax _ ⟨d,hd,rfl⟩
  · rintro ⟨c,rfl,hc,hmax⟩
    refine ⟨⟨c,hc,rfl⟩,?_⟩
    rintro _ ⟨d,hd,rfl⟩
    rw [← c.score_exact, ← d.score_exact]
    exact hmax d hd

end EulerSomborGrammar

/- LeastDP -/
open SimpleGraph
open scoped Finset

namespace EulerSomborGrammar

open RootStatus

/-- `none` denotes an impossible state. A finite entry is its least feasible size. -/
def EncodesLeast : Option ℕ → Set ℕ → Prop
  | none, A => A = ∅
  | some a, A => IsLeast A a

private def plusCost : Option ℕ → Option ℕ → Option ℕ
  | some a, some b => some (a + b)
  | _, _ => none

private def minCost : Option ℕ → Option ℕ → Option ℕ
  | none, b => b
  | a, none => a
  | some a, some b => some (min a b)

private theorem EncodesLeast.plus {a b : Option ℕ} {A B : Set ℕ}
    (ha : EncodesLeast a A) (hb : EncodesLeast b B) : EncodesLeast (plusCost a b) (joinCosts A B) := by
  cases a <;> cases b <;> simp only [EncodesLeast, plusCost] at *
  · subst A; ext n; simp [joinCosts]
  · subst A; ext n; simp [joinCosts]
  · subst B; ext n; simp [joinCosts]
  · exact least_joinCosts ha hb

private theorem EncodesLeast.union {a b : Option ℕ} {A B : Set ℕ}
    (ha : EncodesLeast a A) (hb : EncodesLeast b B) : EncodesLeast (minCost a b) (A ∪ B) := by
  cases a <;> cases b <;> simp only [EncodesLeast, minCost] at *
  · simpa [ha] using hb
  · simpa [ha] using hb
  · simpa [hb] using ha
  · exact least_unionCosts ha hb

private theorem unit_cost : EncodesLeast (some 1) {1} := by
  simp [EncodesLeast, isLeast_singleton]

abbrev LeastOptions := RootStatus → Option ℕ

private theorem chooseCost_all (o : Options) :
    chooseCost (fun _ => True) o = (o selected ∪ o covered) ∪ o needsParent := by
  ext a
  constructor
  · rintro ⟨s,_,ha⟩
    cases s with
    | selected => exact Or.inl (Or.inl ha)
    | covered => exact Or.inl (Or.inr ha)
    | needsParent => exact Or.inr ha
  · rintro ((ha | ha) | ha)
    · exact ⟨selected,trivial,ha⟩
    · exact ⟨covered,trivial,ha⟩
    · exact ⟨needsParent,trivial,ha⟩

private theorem chooseCost_ready (o : Options) :
    chooseCost (· ≠ needsParent) o = o selected ∪ o covered := by
  ext a
  constructor
  · rintro ⟨s,hs,ha⟩
    cases s with
    | selected => exact Or.inl ha
    | covered => exact Or.inr ha
    | needsParent => exact (hs rfl).elim
  · rintro (ha | ha)
    · exact ⟨selected,by decide,ha⟩
    · exact ⟨covered,by decide,ha⟩

private theorem chooseCost_covered (o : Options) : chooseCost (· = covered) o = o covered := by
  ext a
  constructor
  · rintro ⟨_,rfl,ha⟩
    exact ha
  · intro ha
    exact ⟨covered,rfl,ha⟩

/-- The four running least costs when consuming a list of children. -/
structure ForestCosts where
  forSelectedParent : Option ℕ
  fullyDominated : Option ℕ
  someRootSelected : Option ℕ
  noRootSelected : Option ℕ

def ForestCosts.empty : ForestCosts := ⟨some 0, some 0, none, some 0⟩

/-- A first child is added to the existing four-cost summary of its siblings. -/
def ForestCosts.prepend (tail : ForestCosts) (o : LeastOptions) : ForestCosts :=
  let ready := minCost (o selected) (o covered)
  { forSelectedParent := plusCost tail.forSelectedParent (minCost ready (o needsParent))
    fullyDominated := plusCost tail.fullyDominated ready
    someRootSelected := minCost (plusCost tail.someRootSelected ready)
      (plusCost tail.fullyDominated (o selected))
    noRootSelected := plusCost tail.noRootSelected (o covered) }

def foldCosts : List LeastOptions → ForestCosts
  | [] => ForestCosts.empty
  | o :: os => (foldCosts os).prepend o

private theorem joinCosts_comm (A B : Set ℕ) : joinCosts A B = joinCosts B A := by
  ext n
  constructor <;> rintro ⟨a,ha,b,hb,rfl⟩ <;> exact ⟨b,hb,a,ha,Nat.add_comm a b⟩

inductive Paired : List LeastOptions → List Options → Prop
  | nil : Paired [] []
  | cons {a : LeastOptions} {o : Options} {as os} (h : ∀ s, EncodesLeast (a s) (o s))
      (tail : Paired as os) : Paired (a :: as) (o :: os)

theorem foldCosts_exact {as : List LeastOptions} {os : List Options} (h : Paired as os) :
    EncodesLeast (foldCosts as).forSelectedParent (totals (fun _ => True) os) ∧
    EncodesLeast (foldCosts as).fullyDominated (totals (· ≠ needsParent) os) ∧
    EncodesLeast (foldCosts as).someRootSelected (someSelected os) ∧
    EncodesLeast (foldCosts as).noRootSelected (totals (· = covered) os) := by
  induction h with
  | nil => simp [foldCosts, ForestCosts.empty, totals_nil, someSelected_nil, EncodesLeast, isLeast_singleton]
  | @cons a o as os h _ ih =>
    obtain ⟨hany, hready, hsome, hnone⟩ := ih
    have hr := (h selected).union (h covered)
    simp only [foldCosts, ForestCosts.prepend, totals_cons, someSelected_cons, chooseCost_all, chooseCost_ready, chooseCost_covered]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [joinCosts_comm]
      exact hany.plus (hr.union (h needsParent))
    · rw [joinCosts_comm]
      exact hready.plus hr
    · rw [joinCosts_comm (o selected ∪ o covered), joinCosts_comm (o selected)]
      exact (hsome.plus hr).union (hready.plus (h selected))
    · rw [joinCosts_comm]
      exact hnone.plus (h covered)

/-- Turn the forest summary into the three costs for a fixed prospective root. -/
def ForestCosts.attachRoot (f : ForestCosts) (allowSelected allowAbsent external : Bool) : LeastOptions
  | selected => if allowSelected then plusCost (some 1) f.forSelectedParent else none
  | covered => if allowAbsent then
        if external then f.fullyDominated else f.someRootSelected
      else none
  | needsParent => if allowAbsent && !external then f.noRootSelected else none

def rootLeast (allowSelected allowAbsent external : Bool) (children : List LeastOptions) : LeastOptions :=
  (foldCosts children).attachRoot allowSelected allowAbsent external

theorem rootLeast_exact (allowSelected allowAbsent external : Bool)
    {as : List LeastOptions} {os : List Options} (h : Paired as os) (s : RootStatus) :
    EncodesLeast (rootLeast allowSelected allowAbsent external as s)
      (rootTotals allowSelected allowAbsent external os s) := by
  obtain ⟨hany, hready, hsome, hnone⟩ := foldCosts_exact h
  have hfirst := unit_cost.plus hany
  cases s <;> cases allowSelected <;> cases allowAbsent <;> cases external <;>
    first | exact hfirst | exact hready | exact hsome | exact hnone | rfl

private theorem paired_maps {V : Type*} (xs : List V) (a : V → LeastOptions) (o : V → Options)
    (h : ∀ v ∈ xs, ∀ s, EncodesLeast (a v s) (o v s)) : Paired (xs.map a) (xs.map o) := by
  induction xs with
  | nil => exact .nil
  | cons v xs ih =>
    exact .cons (h v (by simp)) (ih (fun w hw => h w (by simp [hw])))

/-- The bottom-up domination recurrence records one minimum or impossibility per state. -/
noncomputable def dpLeast {V : Type*} [Fintype V] [DecidableEq V]
    (p : V → Option V) (external : V → Prop) (marks selectedMarks : Set V) : ℕ → V → LeastOptions
  | 0, _ => fun _ => none
  | fuel + 1, t => by
    classical
    exact rootLeast (decide (t ∈ marks → t ∈ selectedMarks))
      (decide (t ∈ marks → t ∉ selectedMarks)) (decide (external t))
      ((Finset.univ.filter (fun c => p c = some t)).toList.map
        (dpLeast p external marks selectedMarks fuel))

/-- Every four-cost update computes the minimum of exactly the feasible sizes. -/
theorem dpLeast_exact {V : Type*} [Fintype V] [DecidableEq V]
    (p : V → Option V) (external : V → Prop) (marks selectedMarks : Set V) (fuel : ℕ) (t : V)
    (s : RootStatus) : EncodesLeast (dpLeast p external marks selectedMarks fuel t s)
      (dpOptions p external marks selectedMarks fuel t s) := by
  induction fuel generalizing t s with
  | zero => rfl
  | succ fuel ih =>
    rw [dpLeast, dpOptions]
    exact rootLeast_exact _ _ _ (paired_maps _ _ _ (fun v _ s => ih v s)) s

def leastAlternatives : List (Option ℕ) → Option ℕ
  | [] => none
  | a :: as => minCost a (leastAlternatives as)

theorem leastAlternatives_exact {A : Type*} (xs : List A) (m : A → Option ℕ) (o : A → Set ℕ)
    (h : ∀ x ∈ xs, EncodesLeast (m x) (o x)) :
    EncodesLeast (leastAlternatives (xs.map m)) {n | ∃ x ∈ xs, n ∈ o x} := by
  induction xs with
  | nil => simp [leastAlternatives, EncodesLeast]
  | cons x xs ih =>
    have hsets : {n | ∃ y ∈ x :: xs, n ∈ o y} = o x ∪ {n | ∃ y ∈ xs, n ∈ o y} := by
      ext n
      simp [List.mem_cons, or_and_right, exists_or]
    rw [hsets]
    exact (h x (by simp)).union (ih (fun y hy => h y (List.mem_cons_of_mem x hy)))

private noncomputable def GraphCode.markChoices {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    (c : GraphCode V r) : List (Finset V) := by
  classical
  exact c.marks.toFinset.powerset.toList

private noncomputable def GraphCode.rootOption {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    (c : GraphCode V r) (S : Finset V) : LeastOptions :=
  dpLeast (parent c.tree c.tree_ok c.root) (extraCoverage c.chords S) c.marks S (Fintype.card V) c.root

/-- The domination number comes from the minima of the two legal root states. -/
noncomputable def GraphCode.domNumber {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    (c : GraphCode V r) : Option ℕ :=
  leastAlternatives (c.markChoices.map fun S => minCost (c.rootOption S selected) (c.rootOption S covered))

theorem GraphCode.domNumber_exact {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ} (c : GraphCode V r) :
    EncodesLeast c.domNumber (dominatingSizes c.graph) := by
  classical
  let o (S : Set V) := dpOptions (parent c.tree c.tree_ok c.root)
    (extraCoverage c.chords S) c.marks S (Fintype.card V) c.root
  have hlocal (S : Finset V) (s : RootStatus) : EncodesLeast (c.rootOption S s) (o S s) :=
    dpLeast_exact _ _ _ _ _ _ _
  have hsets : c.domSizes = {n | ∃ S ∈ c.markChoices, n ∈ o S selected ∪ o S covered} := by
    ext n
    constructor
    · rintro ⟨S,hsub,s,hs,hn⟩
      have hmem : S.toFinset ∈ c.markChoices := by
        simpa [GraphCode.markChoices] using hsub
      have heq : (S.toFinset : Set V) = S := Set.coe_toFinset _
      refine ⟨S.toFinset,hmem,?_⟩
      change n ∈ o S s at hn
      rw [heq]
      cases s with
      | selected => exact Or.inl hn
      | covered => exact Or.inr hn
      | needsParent => exact (hs rfl).elim
    · rintro ⟨S,hsub,hn⟩
      have hsub' : (S : Set V) ⊆ c.marks := by simpa [GraphCode.markChoices] using hsub
      rcases hn with h | h
      · exact ⟨S,hsub',selected,by decide,h⟩
      · exact ⟨S,hsub',covered,by decide,h⟩
  rw [← c.domSizes_exact, hsets]
  exact leastAlternatives_exact _ _ _ fun S _ => (hlocal S selected).union (hlocal S covered)

/-- The reduced-state recurrence tests exactly the desired domination slice. -/
theorem GraphCode.domNumber_eq_iff {V : Type*} [Fintype V] [DecidableEq V] {r gamma : ℕ}
    (c : GraphCode V r) : c.domNumber = some gamma ↔ IsLeast (dominatingSizes c.graph) gamma := by
  have h := c.domNumber_exact
  cases he : c.domNumber with
  | none =>
    rw [he] at h
    simp only [EncodesLeast] at h
    constructor
    · intro bad; cases bad
    · intro bad; exact (show gamma ∈ (∅ : Set ℕ) from h ▸ bad.1).elim
  | some d =>
    rw [he] at h
    change IsLeast (dominatingSizes c.graph) d at h
    exact ⟨fun hg => (Option.some.inj hg) ▸ h, fun hg => congrArg some (h.unique hg)⟩

end EulerSomborGrammar

/- PrunedRecurrence -/
namespace EulerSomborGrammar

/-- A local construction has zero, one, or two independent lower-state inputs. -/
inductive MergeRule (S : Type*) where
  | empty (offset : ℝ)
  | single (offset : ℝ) (child : S)
  | pair (offset : ℝ) (first rest : S)

namespace MergeRule

variable {S : Type*}

def Lower (rank : S → ℕ) (t : S) : MergeRule S → Prop
  | .empty _ => True
  | .single _ s => rank s < rank t
  | .pair _ s u => rank s < rank t ∧ rank u < rank t

/-- A backtracking trace witnesses each chosen rule and its child traces. -/
inductive Trace (rules : S → List (MergeRule S)) : S → Type _
  | empty (t : S) (fee : ℝ) (h : .empty fee ∈ rules t) : Trace rules t
  | single (t s : S) (fee : ℝ) (h : .single fee s ∈ rules t) (a : Trace rules s) : Trace rules t
  | pair (t s u : S) (fee : ℝ) (h : .pair fee s u ∈ rules t)
      (a : Trace rules s) (b : Trace rules u) : Trace rules t

variable {rules : S → List (MergeRule S)}

def Trace.cost {t : S} : Trace rules t → ℝ
  | .empty _ fee _ => fee
  | .single _ _ fee _ a => fee + a.cost
  | .pair _ _ _ fee _ a b => fee + a.cost + b.cost

def costChoices (values : S → Set ℝ) : MergeRule S → Set ℝ
  | .empty fee => {fee}
  | .single fee s => {z | ∃ x ∈ values s, z = fee + x}
  | .pair fee s u => {z | ∃ x ∈ values s, ∃ y ∈ values u, z = fee + x + y}

private theorem traceCosts (t : S) :
    Set.range (Trace.cost (rules := rules) (t := t)) =
      {cost | ∃ rule ∈ rules t, cost ∈ costChoices (fun s => Set.range (Trace.cost (rules := rules) (t := s))) rule} := by
  ext cost
  constructor
  · rintro ⟨a, rfl⟩
    cases a with
    | empty t fee h => exact ⟨.empty fee, h, rfl⟩
    | single t s fee h a => exact ⟨.single fee s, h, _, ⟨a,rfl⟩, rfl⟩
    | pair t s u fee h a b => exact ⟨.pair fee s u, h, _, ⟨a,rfl⟩, _, ⟨b,rfl⟩, rfl⟩
  · rintro ⟨rule,h,hr⟩
    cases rule with
    | empty fee =>
      have he : cost = fee := hr
      exact ⟨.empty t fee h, he.symm⟩
    | single fee s =>
      obtain ⟨_,⟨a,rfl⟩,rfl⟩ := hr
      exact ⟨.single t s fee h a, rfl⟩
    | pair fee s u =>
      obtain ⟨_,⟨a,rfl⟩,_,⟨b,rfl⟩,rfl⟩ := hr
      exact ⟨.pair t s u fee h a b, rfl⟩

/-- `none` means that the state admits no construction. -/
def ExactLeast : Option ℝ → Set ℝ → Prop
  | none, A => A = ∅
  | some a, A => IsLeast A a

private noncomputable def pick (x y : Option ℝ) : Option ℝ :=
  match x, y with
  | none, y => y
  | x, none => x
  | some a, some b => some (min a b)

private theorem exact_pick {x y : Option ℝ} {X Y : Set ℝ}
    (hx : ExactLeast x X) (hy : ExactLeast y Y) : ExactLeast (pick x y) (X ∪ Y) := by
  cases x <;> cases y <;> simp only [ExactLeast, pick] at *
  · simpa [hx] using hy
  · simpa [hx] using hy
  · simpa [hy] using hx
  · rename_i a b
    rcases le_total a b with h | h
    · rw [min_eq_left h]
      exact ⟨Or.inl hx.1, fun z hz => hz.elim (fun hzx => hx.2 hzx) (fun hzy => h.trans (hy.2 hzy))⟩
    · rw [min_eq_right h]
      exact ⟨Or.inr hy.1, fun z hz => hz.elim (fun hzx => h.trans (hx.2 hzx)) (fun hzy => hy.2 hzy)⟩

private def oneValue (cost : S → Option ℝ) : MergeRule S → Option ℝ
  | .empty fee => some fee
  | .single fee s => (cost s).map (fee + ·)
  | .pair fee s u => (cost s).bind fun x => (cost u).map fun y => fee + x + y

private theorem exact_one {v : S → Option ℝ} {A : S → Set ℝ} {rank : S → ℕ} {t : S}
    (h : ∀ s, rank s < rank t → ExactLeast (v s) (A s)) (rule : MergeRule S) (hr : Lower rank t rule) :
    ExactLeast (oneValue v rule) (costChoices A rule) := by
  cases rule with
  | empty fee => simp [oneValue, costChoices, ExactLeast, isLeast_singleton]
  | single fee s =>
    have he := h s hr
    cases hs : v s with
    | none =>
      rw [hs] at he
      simp [oneValue, hs, costChoices, ExactLeast, show A s = ∅ from he]
    | some x =>
      rw [hs] at he
      change IsLeast (A s) x at he
      simp only [oneValue, hs, Option.map_some, ExactLeast]
      refine ⟨⟨x, he.1, rfl⟩, ?_⟩
      intro z hz
      obtain ⟨y,hy,hzy⟩ := hz
      rw [hzy]
      exact add_le_add_right (he.2 hy) fee
  | pair fee s u =>
    change rank s < rank t ∧ rank u < rank t at hr
    have hs := h s hr.1
    have hu := h u hr.2
    cases hvs : v s with
    | none =>
      rw [hvs] at hs
      simp [oneValue, hvs, costChoices, ExactLeast, show A s = ∅ from hs]
    | some x =>
      rw [hvs] at hs
      cases hvu : v u with
      | none =>
        rw [hvu] at hu
        simp [oneValue, hvs, hvu, costChoices, ExactLeast, show A u = ∅ from hu]
      | some y =>
        rw [hvu] at hu
        change IsLeast (A s) x at hs
        change IsLeast (A u) y at hu
        rw [oneValue, hvs, hvu]
        change IsLeast (costChoices A (.pair fee s u)) (fee + x + y)
        refine ⟨⟨x, hs.1, y, hu.1, rfl⟩, ?_⟩
        intro z hz
        obtain ⟨a,ha,b,hb,hz⟩ := hz
        rw [hz]
        exact add_le_add (add_le_add_right (hs.2 ha) fee) (hu.2 hb)

noncomputable def chooseRules (v : S → Option ℝ) : List (MergeRule S) → Option ℝ
  | [] => none
  | rule :: rs => pick (oneValue v rule) (chooseRules v rs)

theorem chooseRules_exact {v : S → Option ℝ} {A : S → Set ℝ} {rank : S → ℕ} {t : S}
    (h : ∀ s, rank s < rank t → ExactLeast (v s) (A s)) (rs : List (MergeRule S))
    (valid : ∀ rule ∈ rs, Lower rank t rule) :
    ExactLeast (chooseRules v rs) {z | ∃ rule ∈ rs, z ∈ costChoices A rule} := by
  induction rs with
  | nil => simp [chooseRules, ExactLeast]
  | cons rule rs ih =>
    have he : {z | ∃ t ∈ rule :: rs, z ∈ costChoices A t} =
        costChoices A rule ∪ {z | ∃ t ∈ rs, z ∈ costChoices A t} := by
      ext z
      simp [List.mem_cons, or_and_right, exists_or]
    rw [he]
    exact exact_pick (exact_one h rule (valid rule (by simp)))
      (ih fun a ha => valid a (List.mem_cons_of_mem rule ha))

/-- The bottom-up optimizer keeps only one value per state regardless of its number of traces. -/
noncomputable def best (rules : S → List (MergeRule S)) : ℕ → S → Option ℝ
  | 0, _ => none
  | fuel + 1, t => chooseRules (best rules fuel) (rules t)

/-- With adequate depth, the pruned recurrence computes the exact optimum over all traces. -/
theorem best_exact (rank : S → ℕ) (valid : ∀ t rule, rule ∈ rules t → Lower rank t rule)
    (fuel : ℕ) (t : S) (enough : rank t < fuel) :
    ExactLeast (best rules fuel t) (Set.range (Trace.cost (t := t) (rules := rules))) := by
  induction fuel generalizing t with
  | zero => omega
  | succ fuel ih =>
    rw [best, traceCosts]
    exact chooseRules_exact (fun s hs => ih s (by omega)) _ (valid t)

/-- An optimal parent trace uses an optimal child trace, so no pruned child can be needed. -/
theorem Trace.optimal_children {t s u : S} {fee : ℝ} {h : .pair fee s u ∈ rules t}
    (a : Trace rules s) (b : Trace rules u)
    (opt : ∀ z : Trace rules t, (Trace.pair t s u fee h a b).cost ≤ z.cost) :
    (∀ a' : Trace rules s, a.cost ≤ a'.cost) ∧ (∀ b' : Trace rules u, b.cost ≤ b'.cost) := by
  constructor
  · intro a'
    have hs := opt (Trace.pair t s u fee h a' b)
    simp only [Trace.cost] at hs
    linarith only [hs]
  · intro b'
    have hs := opt (Trace.pair t s u fee h a b')
    simp only [Trace.cost] at hs
    linarith only [hs]

/-- Choosing any matching rule and tied children exactly reconstructs optimal pair traces. -/
theorem Trace.pair_tied_iff {t s u : S} {fee tz sx ux : ℝ} {h : .pair fee s u ∈ rules t}
    (a : Trace rules s) (b : Trace rules u)
    (ha : IsLeast (Set.range (Trace.cost (rules := rules) (t := s))) sx)
    (hb : IsLeast (Set.range (Trace.cost (rules := rules) (t := u))) ux)
    (hz : IsLeast (Set.range (Trace.cost (rules := rules) (t := t))) tz) :
    (Trace.pair t s u fee h a b).cost = tz ↔ fee + sx + ux = tz ∧ a.cost = sx ∧ b.cost = ux := by
  constructor
  · intro he
    have childOpt := a.optimal_children b (h := h) fun z => he ▸ hz.2 ⟨z,rfl⟩
    obtain ⟨a', ha'⟩ := ha.1
    obtain ⟨b', hb'⟩ := hb.1
    have hea : a.cost = sx := le_antisymm (ha' ▸ childOpt.1 a') (ha.2 ⟨a,rfl⟩)
    have heb : b.cost = ux := le_antisymm (hb' ▸ childOpt.2 b') (hb.2 ⟨b,rfl⟩)
    exact ⟨by simpa only [Trace.cost, hea, heb] using he,hea,heb⟩
  · rintro ⟨hcost, rfl, rfl⟩
    exact hcost

/-- Take the least available optimum among several completed state classes. -/
noncomputable def chooseValues : List (Option ℝ) → Option ℝ
  | [] => none
  | x :: xs => pick x (chooseValues xs)

theorem chooseValues_exact {I : Type*} (xs : List I) (value : I → Option ℝ) (choices : I → Set ℝ)
    (h : ∀ i ∈ xs, ExactLeast (value i) (choices i)) :
    ExactLeast (chooseValues (xs.map value)) {a | ∃ i ∈ xs, a ∈ choices i} := by
  induction xs with
  | nil => simp [chooseValues,ExactLeast]
  | cons x xs ih =>
    have he : {a | ∃ i ∈ x :: xs, a ∈ choices i} = choices x ∪ {a | ∃ i ∈ xs, a ∈ choices i} := by
      ext a
      simp [List.mem_cons,or_and_right,exists_or]
    rw [he]
    exact exact_pick (h x List.mem_cons_self)
      (ih fun i hi => h i (List.mem_cons_of_mem x hi))

end MergeRule

end EulerSomborGrammar

/- Backtracking -/
namespace EulerSomborGrammar.MergeRule

variable {S : Type*} {rules : S → List (MergeRule S)}

noncomputable def tableValue (rank : S → ℕ) (rules : S → List (MergeRule S)) (s : S) : Option ℝ :=
  best rules (rank s + 1) s

/-- Backtracking keeps each transition whose charge and optimal child values
    equal the stored optimum. It recursively keeps all tied child traces. -/
def Trace.Backtracked (rank : S → ℕ) {t : S} : Trace rules t → Prop
  | .empty t fee _ => tableValue rank rules t = some fee
  | .single t s fee _ a =>
    a.Backtracked rank ∧ tableValue rank rules t = (tableValue rank rules s).map (fee + ·)
  | .pair t s u fee _ a b =>
    a.Backtracked rank ∧ b.Backtracked rank ∧
      tableValue rank rules t = (tableValue rank rules s).bind fun x =>
        (tableValue rank rules u).map fun y => fee + x + y

theorem best_cost_iff (rank : S → ℕ) (valid : ∀ t rule, rule ∈ rules t → rule.Lower rank t)
    {t : S} (a : Trace rules t) :
    tableValue rank rules t = some a.cost ↔ ∀ b : Trace rules t, a.cost ≤ b.cost := by
  have h := best_exact rank valid (rank t + 1) t (Nat.lt_succ_self _)
  change ExactLeast (tableValue rank rules t) _ at h
  constructor
  · intro he b
    rw [he] at h
    exact h.2 ⟨b,rfl⟩
  · intro opt
    have least : IsLeast (Set.range (Trace.cost (rules := rules) (t := t))) a.cost := by
      refine ⟨⟨a,rfl⟩,?_⟩
      rintro _ ⟨b,rfl⟩
      exact opt b
    cases hb : tableValue rank rules t with
    | none =>
      rw [hb] at h
      have he : Set.range (Trace.cost (rules := rules) (t := t)) = ∅ := h
      have bad := least.1
      rw [he] at bad
      exact bad.elim
    | some c =>
      rw [hb] at h
      exact congrArg some ((show IsLeast _ c from h).unique least)

/-- Local table equalities recover precisely all globally optimal traces
    in a state, including every equality case. -/
theorem Trace.backtracked_iff (rank : S → ℕ) (valid : ∀ t rule, rule ∈ rules t → rule.Lower rank t)
    {t : S} (a : Trace rules t) :
    a.Backtracked rank ↔ tableValue rank rules t = some a.cost := by
  induction a with
  | empty => rfl
  | single t s fee h a ih =>
    change (_ ∧ _) ↔ _
    rw [ih]
    constructor
    · rintro ⟨ha,ht⟩
      rw [ha] at ht
      exact ht
    · intro ht
      have opt := (best_cost_iff rank valid (.single t s fee h a)).1 ht
      have child : tableValue rank rules s = some a.cost := by
        apply (best_cost_iff rank valid a).2
        intro b
        have hq := opt (.single t s fee h b)
        simp only [Trace.cost] at hq
        linarith only [hq]
      exact ⟨child,by rw [child]; exact ht⟩
  | pair t s u fee h a b iha ihb =>
    change (_ ∧ _ ∧ _) ↔ _
    rw [iha,ihb]
    constructor
    · rintro ⟨ha,hb,ht⟩
      rw [ha,hb] at ht
      exact ht
    · intro ht
      have opt := (best_cost_iff rank valid (.pair t s u fee h a b)).1 ht
      obtain ⟨ha,hb⟩ := a.optimal_children b (h := h) opt
      have ha' := (best_cost_iff rank valid a).2 ha
      have hb' := (best_cost_iff rank valid b).2 hb
      exact ⟨ha',hb',by rw [ha',hb']; exact ht⟩

end EulerSomborGrammar.MergeRule

/- OptimizerKeys -/
open scoped Finset

namespace EulerSomborGrammar

/-- The information exposed by a rooted tree to all surrounding constructions. -/
structure TreeKey (L : Type*) where
  size : ℕ
  marks : Finset L
  hasParent : Bool
  rootMark : Option L
  finalDegree : ℕ
  domination : Finset L → LeastOptions
  markedDegrees : L → Option ℕ

/-- The information exposed by a forest to the prospective parent. Its edge
    score includes the edges joining each forest root to that parent. -/
structure ForestKey (L : Type*) where
  size : ℕ
  count : ℕ
  marks : Finset L
  parentMark : Option L
  parentDegree : ℕ
  domination : Finset L → ForestCosts
  markedDegrees : L → Option ℕ

namespace ForestKey

variable {L : Type*} [DecidableEq L]

def empty (parentMark : Option L) (parentDegree : ℕ) : ForestKey L where
  size := 0
  count := 0
  marks := ∅
  parentMark := parentMark
  parentDegree := parentDegree
  domination := fun _ => ForestCosts.empty
  markedDegrees := fun _ => none

/-- Prepend a child and update only the visible fields. -/
def prepend (tail : ForestKey L) (first : TreeKey L) : ForestKey L where
  size := first.size + tail.size
  count := tail.count + 1
  marks := first.marks ∪ tail.marks
  parentMark := tail.parentMark
  parentDegree := tail.parentDegree
  domination := fun S => (tail.domination S).prepend (first.domination S)
  markedDegrees := fun mark => (first.markedDegrees mark).or (tail.markedDegrees mark)

def canPrepend (neighbors : L → Finset L) (tail : ForestKey L) (first : TreeKey L) : Prop :=
  0 < first.size ∧ first.hasParent = true ∧ Disjoint first.marks tail.marks ∧
    ∀ a b, tail.parentMark = some a → first.rootMark = some b → b ∉ neighbors a

def markNeighbors (neighbors : L → Finset L) : Option L → Finset L
  | none => ∅
  | some mark => neighbors mark

/-- The final degree of the prospective root. -/
def rootDegree (neighbors : L → Finset L) (f : ForestKey L) (hasParent : Bool) : ℕ :=
  f.count + hasParent.toNat + (markNeighbors neighbors f.parentMark).card

def canAttach (neighbors : L → Finset L) (f : ForestKey L) (hasParent : Bool) : Prop :=
  f.parentDegree = f.rootDegree neighbors hasParent ∧
    ∀ m, f.parentMark = some m → m ∉ f.marks

def rootExternal {L : Type*} (neighbors : L → Finset L) (S : Finset L) (m : Option L) : Prop :=
  ∃ k, m = some k ∧ ∃ j ∈ S, j ∈ neighbors k

noncomputable def rootSelectedAllowed {L : Type*} (m : Option L) (S : Finset L) : Bool := by
  classical
  exact decide (∀ j, m = some j → j ∈ S)

noncomputable def rootAbsentAllowed {L : Type*} (m : Option L) (S : Finset L) : Bool := by
  classical
  exact decide (∀ j, m = some j → j ∉ S)

noncomputable def rootExternallyCovered {L : Type*} (neighbors : L → Finset L) (S : Finset L) (m : Option L) : Bool := by
  classical
  exact decide (rootExternal neighbors S m)

/-- Build a rooted tree from the child forest, inserting the root mark and its degree. -/
noncomputable def attachRoot (neighbors : L → Finset L) (f : ForestKey L) (hasParent : Bool) : TreeKey L where
  size := f.size + 1
  marks := match f.parentMark with
    | none => f.marks
    | some mark => insert mark f.marks
  hasParent := hasParent
  rootMark := f.parentMark
  finalDegree := f.parentDegree
  domination := fun S => (f.domination S).attachRoot (rootSelectedAllowed f.parentMark S)
    (rootAbsentAllowed f.parentMark S) (rootExternallyCovered neighbors S f.parentMark)
  markedDegrees := fun mark => if f.parentMark = some mark then some f.parentDegree else f.markedDegrees mark

end ForestKey

/-- Trees and forests are interleaved by size in the bottom-up ordering. -/
abbrev BuildKey (L : Type*) := TreeKey L ⊕ ForestKey L

def BuildKey.rank {L : Type*} : BuildKey L → ℕ
  | .inl t => 2 * t.size
  | .inr f => 2 * f.size + 1

noncomputable def charge (a b : ℕ) : ℝ :=
  Real.sqrt ((a : ℝ)^2 + a*b + (b : ℝ)^2)

noncomputable def signed (maximize : Bool) (z : ℝ) : ℝ := if maximize then -z else z

/-- A transition inventory is a list of candidate keys, independent of the
    number of graph traces that realize each key. -/
structure KeyInventory (L : Type*) where
  trees : List (TreeKey L)
  forests : List (ForestKey L)

/-- Each rule uses only compatible state keys and charges a fixed edge cost. -/
noncomputable def keyRules {L : Type*} [Fintype L] [DecidableEq L]
    (neighbors : L → Finset L) (inventory : KeyInventory L) (maximize : Bool) :
    BuildKey L → List (MergeRule (BuildKey L)) := by
  classical
  exact fun
    | .inl t => inventory.forests.filterMap fun f =>
      if f.canAttach neighbors t.hasParent ∧ f.attachRoot neighbors t.hasParent = t then
        some (.single 0 (.inr f)) else none
    | .inr f =>
      (if f = ForestKey.empty f.parentMark f.parentDegree then [MergeRule.empty 0] else []) ++
      inventory.trees.flatMap fun t => inventory.forests.filterMap fun rest =>
        if rest.canPrepend neighbors t ∧ rest.prepend t = f then
          some (.pair (signed maximize (charge f.parentDegree t.finalDegree)) (.inl t) (.inr rest)) else none

/-- The concrete memoization keys satisfy the optimizer’s strict-rank invariant. -/
theorem keyRules_lower {L : Type*} [Fintype L] [DecidableEq L]
    (neighbors : L → Finset L) (inventory : KeyInventory L) (maximize : Bool)
    (k : BuildKey L) (rule : MergeRule (BuildKey L))
    (hRule : rule ∈ keyRules neighbors inventory maximize k) : rule.Lower BuildKey.rank k := by
  classical
  cases k with
  | inl t =>
    obtain ⟨f, _, hf⟩ := List.mem_filterMap.mp hRule
    split at hf
    next h =>
      cases Option.some.inj hf
      have hs := congrArg TreeKey.size h.2
      change f.size + 1 = t.size at hs
      change 2 * f.size + 1 < 2 * t.size
      omega
    next h => simp at hf
  | inr f =>
    change rule ∈ (if f = ForestKey.empty f.parentMark f.parentDegree then [MergeRule.empty 0] else []) ++ _ at hRule
    rcases List.mem_append.mp hRule with he | hp
    · split at he
      next h =>
        have hEq := List.mem_singleton.mp he
        subst rule
        trivial
      next h => simp at he
    · obtain ⟨t, _, ht⟩ := List.mem_flatMap.mp hp
      obtain ⟨rest, _, hrest⟩ := List.mem_filterMap.mp ht
      split at hrest
      next h =>
        cases Option.some.inj hrest
        have hs := congrArg ForestKey.size h.2
        change t.size + rest.size = f.size at hs
        have ht := h.1.1
        change 2 * t.size < 2 * f.size + 1 ∧ 2 * rest.size + 1 < 2 * f.size + 1
        omega
      next h => simp at hrest

/-- The ranked recurrence computes the exact best signed tree-edge score
    for the traces admitted by the concrete inventory of state keys. -/
theorem keyRules_best_exact {L : Type*} [Fintype L] [DecidableEq L]
    (neighbors : L → Finset L) (inventory : KeyInventory L) (maximize : Bool) (k : BuildKey L) :
    MergeRule.ExactLeast (MergeRule.best (keyRules neighbors inventory maximize) (k.rank + 1) k)
      (Set.range (MergeRule.Trace.cost (rules := keyRules neighbors inventory maximize) (t := k))) :=
  MergeRule.best_exact BuildKey.rank (keyRules_lower neighbors inventory maximize) _ k (by omega)

private instance : Fintype RootStatus where
  elems := {RootStatus.selected, RootStatus.covered, RootStatus.needsParent}
  complete := by intro s; cases s <;> simp

private abbrev Entry (n : ℕ) := Option (Fin (n + 1))

private abbrev TreeCoordinates (L : Type*) (n : ℕ) :=
  Fin (n + 1) × Finset L × Bool × Option L × Fin (n + 1) ×
    (Finset L → RootStatus → Entry n) × (L → Entry n)

private abbrev ForestCoordinates (L : Type*) (n : ℕ) :=
  Fin (n + 1) × Fin (n + 1) × Finset L × Option L × Fin (n + 1) ×
    (Finset L → Fin 4 → Entry n) × (L → Entry n)

private def unpackEntry {n : ℕ} (x : Entry n) : Option ℕ := x.map Fin.val

/-- All finite numbers recorded in a key are at most the given order. -/
def entryBound (n : ℕ) (x : Option ℕ) : Prop := ∀ a, x = some a → a ≤ n

private def pack (n a : ℕ) : Fin (n + 1) := ⟨min n a, Nat.lt_succ_of_le (min_le_left _ _)⟩

private theorem unpackPack (n a : ℕ) (h : a ≤ n) : (pack n a).val = a := min_eq_right h

private def packEntry (n : ℕ) (x : Option ℕ) : Entry n := x.map (pack n)

private theorem unpackEntry_packEntry (n : ℕ) (x : Option ℕ) (h : entryBound n x) :
    unpackEntry (packEntry n x) = x := by
  cases x with
  | none => rfl
  | some a => exact congrArg some (unpackPack n a (h a rfl))

private theorem unpackEntry_bound {n : ℕ} (x : Entry n) : entryBound n (unpackEntry x) := by
  cases x with
  | none => intro a h; cases h
  | some a => intro b h; cases h; exact Nat.le_of_lt_succ a.isLt

private def unpackTree {L : Type*} {n : ℕ} (key : TreeCoordinates L n) : TreeKey L :=
  ⟨key.1, key.2.1, key.2.2.1, key.2.2.2.1, key.2.2.2.2.1,
    fun S s => unpackEntry (key.2.2.2.2.2.1 S s), fun m => unpackEntry (key.2.2.2.2.2.2 m)⟩

private def packTree {L : Type*} (n : ℕ) (key : TreeKey L) : TreeCoordinates L n :=
  ⟨pack n key.size,key.marks,key.hasParent,key.rootMark,pack n key.finalDegree,
    fun S s => packEntry n (key.domination S s), fun m => packEntry n (key.markedDegrees m)⟩

private def unpackForest {L : Type*} {n : ℕ} (key : ForestCoordinates L n) : ForestKey L :=
  ⟨key.1,key.2.1,key.2.2.1,key.2.2.2.1,key.2.2.2.2.1,
    fun S =>
      ⟨unpackEntry (key.2.2.2.2.2.1 S 0),unpackEntry (key.2.2.2.2.2.1 S 1),
      unpackEntry (key.2.2.2.2.2.1 S 2),unpackEntry (key.2.2.2.2.2.1 S 3)⟩,
    fun m => unpackEntry (key.2.2.2.2.2.2 m)⟩

def forestEntry (f : ForestCosts) (i : Fin 4) : Option ℕ :=
  match i with
  | 0 => f.forSelectedParent
  | 1 => f.fullyDominated
  | 2 => f.someRootSelected
  | 3 => f.noRootSelected

private def packForest {L : Type*} (n : ℕ) (key : ForestKey L) : ForestCoordinates L n :=
  ⟨pack n key.size,pack n key.count,key.marks,key.parentMark,pack n key.parentDegree,
    fun S i => packEntry n (forestEntry (key.domination S) i), fun m => packEntry n (key.markedDegrees m)⟩

def TreeKey.bounded {L : Type*} (n : ℕ) (key : TreeKey L) : Prop :=
  key.size ≤ n ∧ key.finalDegree ≤ n ∧ (∀ S s, entryBound n (key.domination S s)) ∧
    ∀ m, entryBound n (key.markedDegrees m)

def ForestKey.bounded {L : Type*} (n : ℕ) (key : ForestKey L) : Prop :=
  key.size ≤ n ∧ key.count ≤ n ∧ key.parentDegree ≤ n ∧
    (∀ S i, entryBound n (forestEntry (key.domination S) i)) ∧ ∀ m, entryBound n (key.markedDegrees m)

/-- Enumerate bounded abstract keys, independently of the number of graph realizations. -/
noncomputable def boundedInventory (L : Type*) [Fintype L] [DecidableEq L] (n : ℕ) : KeyInventory L := by
  classical
  exact ⟨(Finset.univ : Finset (TreeCoordinates L n)).toList.map unpackTree,
    (Finset.univ : Finset (ForestCoordinates L n)).toList.map unpackForest⟩

theorem mem_boundedTrees {L : Type*} [Fintype L] [DecidableEq L] (n : ℕ) (t : TreeKey L) :
    t ∈ (boundedInventory L n).trees ↔ t.bounded n := by
  classical
  simp only [boundedInventory, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨key,rfl⟩
    exact ⟨Nat.le_of_lt_succ key.1.isLt, Nat.le_of_lt_succ key.2.2.2.2.1.isLt,
      fun S s => unpackEntry_bound (key.2.2.2.2.2.1 S s), fun m => unpackEntry_bound (key.2.2.2.2.2.2 m)⟩
  · rintro ⟨hsize,hdeg,hdom,hmarks⟩
    refine ⟨packTree n t,?_⟩
    cases t
    simp only [packTree, unpackTree, unpackPack _ _ hsize, unpackPack _ _ hdeg,
      unpackEntry_packEntry _ _ (hdom _ _), unpackEntry_packEntry _ _ (hmarks _)]

theorem mem_boundedForests {L : Type*} [Fintype L] [DecidableEq L] (n : ℕ) (f : ForestKey L) :
    f ∈ (boundedInventory L n).forests ↔ f.bounded n := by
  classical
  simp only [boundedInventory, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨key,rfl⟩
    refine ⟨Nat.le_of_lt_succ key.1.isLt,Nat.le_of_lt_succ key.2.1.isLt,Nat.le_of_lt_succ key.2.2.2.2.1.isLt,
      ?_,fun m => unpackEntry_bound (key.2.2.2.2.2.2 m)⟩
    intro S i
    fin_cases i <;> exact unpackEntry_bound _
  · rintro ⟨hsize,hcount,hdeg,hdom,hmarks⟩
    refine ⟨packForest n f,?_⟩
    have h (S : Finset L) (i : Fin 4) := unpackEntry_packEntry n (forestEntry (f.domination S) i) (hdom S i)
    have hf (S : Finset L) :
        (⟨forestEntry (f.domination S) 0,forestEntry (f.domination S) 1,
          forestEntry (f.domination S) 2,forestEntry (f.domination S) 3⟩ : ForestCosts) = f.domination S := by
      cases f.domination S
      rfl
    cases f
    simp only [packForest, unpackForest, unpackPack _ _ hsize, unpackPack _ _ hcount, unpackPack _ _ hdeg,
      h, hf, unpackEntry_packEntry _ _ (hmarks _)]

/-- A complete bounded key inventory gives these many accepted state slots. -/
theorem boundedInventory_size {L : Type*} [Fintype L] [DecidableEq L] (n : ℕ) :
    (boundedInventory L n).trees.length =
      (n+1) * 2^(Fintype.card L) * 2 * (Fintype.card L+1) * (n+1) *
        ((n+2)^(3*2^(Fintype.card L))) * (n+2)^(Fintype.card L) ∧
    (boundedInventory L n).forests.length =
      (n+1) * (n+1) * 2^(Fintype.card L) * (Fintype.card L+1) * (n+1) *
        ((n+2)^(4*2^(Fintype.card L))) * (n+2)^(Fintype.card L) := by
  classical
  have hc : Fintype.card RootStatus = 3 := by decide
  simp [boundedInventory, TreeCoordinates, ForestCoordinates, Entry, hc, ← pow_mul, mul_assoc,
    Nat.add_assoc, mul_comm, mul_left_comm]

end EulerSomborGrammar

/- OrderedDerivation -/
namespace EulerSomborGrammar

universe u

mutual
  /-- A rooted tree with ordered children and at most one mark on each node. -/
  inductive TreeShape (L : Type u) where
    | node (mark : Option L) (children : ForestShape L)

  /-- An ordered list of rooted child trees. -/
  inductive ForestShape (L : Type u) where
    | empty
    | prepend (first : TreeShape L) (rest : ForestShape L)
end

variable {L : Type*} [Fintype L] [DecidableEq L]

/-- The ordered constructions represented by a state key. These rules preserve
    the full shape even though only the state and cost are needed to optimize. -/
inductive OrderedBuild (neighbors : L → Finset L) (inv : KeyInventory L) :
    (BuildKey L) → ℝ → (TreeShape L ⊕ ForestShape L) → Prop
  | empty (mark : Option L) (degree : ℕ) :
      OrderedBuild neighbors inv (.inr (ForestKey.empty mark degree)) 0 (.inr .empty)
  | attach (f : ForestKey L) (flag : Bool) {z : ℝ} {children : ForestShape L}
      (mem : f ∈ inv.forests) (legal : f.canAttach neighbors flag)
      (child : OrderedBuild neighbors inv (.inr f) z (.inr children)) :
      OrderedBuild neighbors inv (.inl (f.attachRoot neighbors flag)) z (.inl (.node f.parentMark children))
  | prepend (first : TreeKey L) (tail : ForestKey L) {x y : ℝ} {t : TreeShape L} {f : ForestShape L}
      (memFirst : first ∈ inv.trees) (memTail : tail ∈ inv.forests) (legal : tail.canPrepend neighbors first)
      (a : OrderedBuild neighbors inv (.inl first) x (.inl t))
      (b : OrderedBuild neighbors inv (.inr tail) y (.inr f)) :
      OrderedBuild neighbors inv (.inr (tail.prepend first)) (charge tail.parentDegree first.finalDegree + x + y)
        (.inr (.prepend t f))

private theorem signed_add (maximize : Bool) (x y : ℝ) : signed maximize (x + y) = signed maximize x + signed maximize y := by
  cases maximize <;> simp [signed, add_comm]

omit [Fintype L] in
/-- The shape-construction rules admit only the appropriate tree/forest shape. -/
theorem OrderedBuild.shapeKind {neighbors : L → Finset L} {inv : KeyInventory L} {k : BuildKey L}
    {z : ℝ} {shape : TreeShape L ⊕ ForestShape L} (h : OrderedBuild neighbors inv k z shape) :
    (match k with | .inl _ => ∃ t, shape = .inl t | .inr _ => ∃ f, shape = .inr f) := by
  cases h <;> exact ⟨_,rfl⟩

private theorem attach_rule (neighbors : L → Finset L) (inv : KeyInventory L) (maximize : Bool)
    (f : ForestKey L) (flag : Bool) (mem : f ∈ inv.forests) (legal : f.canAttach neighbors flag) :
    MergeRule.single 0 (.inr f) ∈ keyRules neighbors inv maximize (.inl (f.attachRoot neighbors flag)) := by
  apply List.mem_filterMap.mpr
  exact ⟨f,mem,by simp [ForestKey.attachRoot, legal]⟩

private theorem prepend_rule (neighbors : L → Finset L) (inv : KeyInventory L) (maximize : Bool)
    (first : TreeKey L) (tail : ForestKey L) (memFirst : first ∈ inv.trees) (memTail : tail ∈ inv.forests)
    (legal : tail.canPrepend neighbors first) :
    MergeRule.pair (signed maximize (charge tail.parentDegree first.finalDegree)) (.inl first) (.inr tail) ∈
      keyRules neighbors inv maximize (.inr (tail.prepend first)) := by
  apply List.mem_append_right
  apply List.mem_flatMap.mpr
  refine ⟨first,memFirst,List.mem_filterMap.mpr ⟨tail,memTail,?_⟩⟩
  simp [legal, ForestKey.prepend]

/-- Decode a trace into its ordered shape without inspecting competitors. -/
def decodeTrace {neighbors : L → Finset L} {inv : KeyInventory L} {maximize : Bool} {k : BuildKey L} :
    MergeRule.Trace (keyRules neighbors inv maximize) k → Option (TreeShape L ⊕ ForestShape L)
  | .empty _ _ _ => some (.inr .empty)
  | .single (.inl t) _ _ _ a =>
    match decodeTrace a with
    | some (.inr f) => some (.inl (.node t.rootMark f))
    | _ => none
  | .single (.inr _) _ _ _ _ => none
  | .pair _ _ _ _ _ a b =>
    match decodeTrace a, decodeTrace b with
    | some (.inl t), some (.inr f) => some (.inr (.prepend t f))
    | _, _ => none

/-- Each actual ordered construction has a trace in the numerical optimizer. -/
theorem OrderedBuild.toTrace {neighbors : L → Finset L} {inv : KeyInventory L} {k : BuildKey L}
    {z : ℝ} {shape : TreeShape L ⊕ ForestShape L} (h : OrderedBuild neighbors inv k z shape)
    (maximize : Bool) :
    ∃ trace : MergeRule.Trace (keyRules neighbors inv maximize) k,
      trace.cost = signed maximize z ∧ decodeTrace trace = some shape := by
  classical
  induction h with
  | empty mark degree =>
    have hr : MergeRule.empty 0 ∈ keyRules neighbors inv maximize (.inr (ForestKey.empty mark degree)) := by
      apply List.mem_append_left
      simp [ForestKey.empty]
    exact ⟨.empty _ _ hr, by simp [MergeRule.Trace.cost, signed], rfl⟩
  | attach f flag mem legal _ ih =>
    obtain ⟨a,ha,shapeA⟩ := ih
    exact ⟨.single _ _ _ (attach_rule neighbors inv maximize f flag mem legal) a,
      by simp [MergeRule.Trace.cost, ha], by simp [decodeTrace,shapeA,ForestKey.attachRoot]⟩
  | prepend first tail memFirst memTail legal _ _ iha ihb =>
    obtain ⟨a,ha,shapeA⟩ := iha
    obtain ⟨b,hb,shapeB⟩ := ihb
    exact ⟨.pair _ _ _ _ (prepend_rule neighbors inv maximize first tail memFirst memTail legal) a b,
      by simp only [MergeRule.Trace.cost, signed_add, ha, hb], by simp [decodeTrace,shapeA,shapeB]⟩

private theorem selectedUnary {neighbors : L → Finset L} {inv : KeyInventory L} {maximize : Bool}
    {k source : BuildKey L} {fee : ℝ}
    (hr : MergeRule.single fee source ∈ keyRules neighbors inv maximize k) :
    ∃ f : ForestKey L, ∃ flag : Bool, fee = 0 ∧ source = .inr f ∧ k = .inl (f.attachRoot neighbors flag) ∧
      f ∈ inv.forests ∧ f.canAttach neighbors flag := by
  classical
  cases k with
  | inl t =>
    obtain ⟨f,hm,hf⟩ := List.mem_filterMap.mp hr
    split at hf
    next h =>
      have he := MergeRule.single.inj (Option.some.inj hf)
      exact ⟨f,t.hasParent,he.1.symm,he.2.symm,congrArg Sum.inl h.2.symm,hm,h.1⟩
    next h => simp at hf
  | inr f =>
    change _ ∈ (if f = ForestKey.empty f.parentMark f.parentDegree then _ else []) ++ _ at hr
    rcases List.mem_append.mp hr with he | hp
    · split at he <;> simp at he
    · obtain ⟨t,_,ht⟩ := List.mem_flatMap.mp hp
      obtain ⟨rest,_,hrest⟩ := List.mem_filterMap.mp ht
      split at hrest <;> simp at hrest

private theorem selectedBinary {neighbors : L → Finset L} {inv : KeyInventory L} {maximize : Bool}
    {k left right : BuildKey L} {fee : ℝ}
    (hr : MergeRule.pair fee left right ∈ keyRules neighbors inv maximize k) :
    ∃ t : TreeKey L, ∃ rest : ForestKey L,
      fee = signed maximize (charge rest.parentDegree t.finalDegree) ∧ left = .inl t ∧ right = .inr rest ∧
        k = .inr (rest.prepend t) ∧ t ∈ inv.trees ∧ rest ∈ inv.forests ∧ rest.canPrepend neighbors t := by
  classical
  cases k with
  | inl t =>
    obtain ⟨f,_,hf⟩ := List.mem_filterMap.mp hr
    split at hf <;> simp at hf
  | inr f =>
    change _ ∈ (if f = ForestKey.empty f.parentMark f.parentDegree then _ else []) ++ _ at hr
    rcases List.mem_append.mp hr with he | hp
    · split at he <;> simp at he
    · obtain ⟨t,hm,ht⟩ := List.mem_flatMap.mp hp
      obtain ⟨rest,hs,hrest⟩ := List.mem_filterMap.mp ht
      split at hrest
      next h =>
        have he := MergeRule.pair.inj (Option.some.inj hrest)
        have hdegree := congrArg ForestKey.parentDegree h.2
        change rest.parentDegree = f.parentDegree at hdegree
        exact ⟨t,rest,he.1.symm.trans (by rw [hdegree]),he.2.1.symm,he.2.2.symm,
          congrArg Sum.inr h.2.symm,hm,hs,h.1⟩
      next h => simp at hrest

private theorem selectedEmpty {neighbors : L → Finset L} {inv : KeyInventory L} {maximize : Bool}
    {k : BuildKey L} {fee : ℝ}
    (hr : MergeRule.empty fee ∈ keyRules neighbors inv maximize k) :
    ∃ (m : Option L) (d : ℕ), fee = 0 ∧ k = .inr (ForestKey.empty m d) := by
  classical
  cases k with
  | inl t =>
    obtain ⟨f,_,hf⟩ := List.mem_filterMap.mp hr
    split at hf <;> simp at hf
  | inr f =>
    change _ ∈ (if f = ForestKey.empty f.parentMark f.parentDegree then _ else []) ++ _ at hr
    rcases List.mem_append.mp hr with he | hp
    · split at he
      next h => exact ⟨f.parentMark,f.parentDegree,MergeRule.empty.inj (List.mem_singleton.mp he),congrArg Sum.inr h⟩
      next h => simp at he
    · obtain ⟨t,_,ht⟩ := List.mem_flatMap.mp hp
      obtain ⟨rest,_,hrest⟩ := List.mem_filterMap.mp ht
      split at hrest <;> simp at hrest

/-- Every optimizer trace decodes to a legal ordered marked construction with
    exactly its signed cost. -/
theorem trace_to_orderedBuild {neighbors : L → Finset L} {inv : KeyInventory L} {maximize : Bool} {k : BuildKey L}
    (a : MergeRule.Trace (keyRules neighbors inv maximize) k) :
    ∃ (z : ℝ) (shape : TreeShape L ⊕ ForestShape L), OrderedBuild neighbors inv k z shape ∧
      a.cost = signed maximize z ∧ decodeTrace a = some shape := by
  induction a with
  | empty k fee h =>
    obtain ⟨m,d,rfl,rfl⟩ := selectedEmpty h
    exact ⟨0,_,.empty m d,by simp [MergeRule.Trace.cost,signed],rfl⟩
  | single k source fee h a ih =>
    obtain ⟨f,flag,rfl,rfl,rfl,hm,hl⟩ := selectedUnary h
    obtain ⟨x,shape,hb,ha,shapeA⟩ := ih
    obtain ⟨children,rfl⟩ := hb.shapeKind
    exact ⟨x,_,.attach f flag hm hl hb,by simp [MergeRule.Trace.cost,ha],by simp [decodeTrace,shapeA,ForestKey.attachRoot]⟩
  | pair k left right fee h a b iha ihb =>
    obtain ⟨t,rest,rfl,rfl,rfl,rfl,ht,hr,hl⟩ := selectedBinary h
    obtain ⟨x,shapet,hat,ha,shapeA⟩ := iha
    obtain ⟨y,shaper,hbr,hb,shapeB⟩ := ihb
    obtain ⟨first,rfl⟩ := hat.shapeKind
    obtain ⟨tail,rfl⟩ := hbr.shapeKind
    exact ⟨_,_,.prepend t rest ht hr hl hat hbr,by simp only [MergeRule.Trace.cost, signed_add, ha, hb], by simp [decodeTrace,shapeA,shapeB]⟩

/-- The pruned optimizer computes the exact optimum over all legal ordered
    constructions in a concrete state, with signed costs for either objective. -/
theorem exact_ordered_optimum (neighbors : L → Finset L) (inv : KeyInventory L)
    (maximize : Bool) (k : BuildKey L) :
    MergeRule.ExactLeast (MergeRule.best (keyRules neighbors inv maximize) (k.rank + 1) k)
      {value | ∃ z shape, OrderedBuild neighbors inv k z shape ∧ value = signed maximize z} := by
  have eq : {value | ∃ z shape, OrderedBuild neighbors inv k z shape ∧ value = signed maximize z} =
      Set.range (MergeRule.Trace.cost (rules := keyRules neighbors inv maximize) (t := k)) := by
    ext value
    constructor
    · rintro ⟨z,shape,h,rfl⟩
      obtain ⟨x,hx,_⟩ := h.toTrace maximize
      exact ⟨x,hx⟩
    · rintro ⟨a,rfl⟩
      obtain ⟨z,shape,hBuild,hCost,_⟩ := trace_to_orderedBuild a
      exact ⟨z,shape,hBuild,hCost⟩
  rw [eq]
  exact keyRules_best_exact neighbors inv maximize k

end EulerSomborGrammar

/- OrderedOptimization -/
namespace EulerSomborGrammar

open RootStatus
open scoped Finset

variable {L : Type*} [Fintype L] [DecidableEq L]

/-- Sum the weights charged for the fixed chord pattern. -/
noncomputable def TreeKey.chordCost (t : TreeKey L) (chords : Finset (Sym2 L)) : ℝ :=
  let d (m : L) := (t.markedDegrees m).getD 0
  let w : Sym2 L → ℝ := Sym2.lift ⟨fun a b => charge (d a) (d b), fun a b => by unfold charge; apply congrArg Real.sqrt; ring⟩
  ∑ f ∈ chords, w f

/-- Both feasible full-root states are tested over all frozen mark selections. -/
noncomputable def TreeKey.domNumber (t : TreeKey L) : Option ℕ := by
  classical
  exact leastAlternatives (Finset.univ.toList.flatMap fun (S : Finset L) =>
    [t.domination S selected, t.domination S covered])

def TreeKey.terminal (t : TreeKey L) (n gamma : ℕ) : Prop :=
  t.size = n ∧ t.marks = Finset.univ ∧ t.hasParent = false ∧ t.domNumber = some gamma

private noncomputable def terminalKeys (n gamma : ℕ) : List (TreeKey L) := by
  classical
  exact (boundedInventory L n).trees.filter fun t => t.terminal n gamma

private theorem mem_terminalKeys (n gamma : ℕ) (t : TreeKey L) :
    t ∈ terminalKeys n gamma ↔ t.bounded n ∧ t.terminal n gamma := by
  classical
  simp [terminalKeys, mem_boundedTrees]

/-- Compute a best complete score by adding chords only after the tree states have been optimized. -/
noncomputable def orderedBest (neighbors : L → Finset L) (chords : Finset (Sym2 L))
    (n gamma : ℕ) (maximize : Bool) : Option ℝ :=
  let inv := boundedInventory L n
  let vals : BuildKey L → Option ℝ := fun k => MergeRule.best (keyRules neighbors inv maximize) (k.rank+1) k
  let terminals : List (MergeRule (BuildKey L)) :=
    (terminalKeys n gamma).map fun t => MergeRule.single (signed maximize (t.chordCost chords)) (.inl t)
  MergeRule.chooseRules vals terminals

/-- Exact global optimization over the ordered marked constructions at the specified slice. -/
theorem orderedBest_exact (neighbors : L → Finset L) (chords : Finset (Sym2 L))
    (n gamma : ℕ) (maximize : Bool) : MergeRule.ExactLeast (orderedBest neighbors chords n gamma maximize)
      {value | ∃ t : TreeKey L, t.bounded n ∧ t.terminal n gamma ∧
        ∃ z shape, OrderedBuild neighbors (boundedInventory L n) (.inl t) z (.inl shape) ∧
          value = signed maximize (t.chordCost chords + z)} := by
  let inv := boundedInventory L n
  let v : BuildKey L → Option ℝ := fun k => MergeRule.best (keyRules neighbors inv maximize) (k.rank+1) k
  let A : BuildKey L → Set ℝ := fun k =>
    {value | ∃ z shape, OrderedBuild neighbors inv k z shape ∧ value = signed maximize z}
  let terminals : List (MergeRule (BuildKey L)) :=
    (terminalKeys n gamma).map fun t => .single (signed maximize (t.chordCost chords)) (.inl t)
  let rank : Option (BuildKey L) → ℕ := fun k => k.elim (2*n+1) BuildKey.rank
  -- All terminal rules are unary. Their inputs are ordinary tree states of size `n`.
  let augmented := terminals.map fun
    | .empty fee => MergeRule.empty fee
    | .single fee t => MergeRule.single fee (some t)
    | .pair fee t f => MergeRule.pair fee (some t) (some f)
  let v' : Option (BuildKey L) → Option ℝ := fun k => k.bind v
  let A' : Option (BuildKey L) → Set ℝ := fun k => k.elim ∅ A
  have lower : ∀ rule ∈ augmented, rule.Lower rank none := by
    intro rule hr
    obtain ⟨_,hterm,rfl⟩ := List.mem_map.mp hr
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hterm
    have hn := ((mem_terminalKeys n gamma t).mp ht).2
    have hn' : t.size = n := hn.1
    change 2 * t.size < 2 * n + 1
    omega
  have step : ∀ k, rank k < rank none → MergeRule.ExactLeast (v' k) (A' k) := by
    intro k _
    cases k with
    | none => rfl
    | some k => exact exact_ordered_optimum neighbors inv maximize k
  have selected := MergeRule.chooseRules_exact step augmented lower
  have vals : MergeRule.chooseRules v' augmented = MergeRule.chooseRules v terminals := by
    have same (rs : List (MergeRule (BuildKey L))) :
        MergeRule.chooseRules v' (rs.map fun
          | .empty fee => .empty fee
          | .single fee t => .single fee (some t)
          | .pair fee t f => .pair fee (some t) (some f)) = MergeRule.chooseRules v rs := by
      induction rs with
      | nil => rfl
      | cons r rs ih => cases r <;> simp only [List.map_cons, MergeRule.chooseRules, ih] <;> rfl
    exact same terminals
  have results : {value | ∃ rule ∈ augmented, value ∈ MergeRule.costChoices A' rule} =
      {value | ∃ t : TreeKey L, t.bounded n ∧ t.terminal n gamma ∧
        ∃ z shape, OrderedBuild neighbors inv (.inl t) z (.inl shape) ∧
          value = signed maximize (t.chordCost chords + z)} := by
    ext value
    constructor
    · rintro ⟨rule,hr,hs⟩
      obtain ⟨_,hterm,rfl⟩ := List.mem_map.mp hr
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hterm
      have hm := (mem_terminalKeys n gamma t).mp ht
      obtain ⟨_,⟨z,shape,hb,rfl⟩,hval⟩ := hs
      obtain ⟨tree,rfl⟩ := hb.shapeKind
      refine ⟨t,hm.1,hm.2,z,tree,hb,?_⟩
      cases maximize <;> simp [signed] at hval ⊢ <;> linarith only [hval]
    · rintro ⟨t,hb,ht,z,shape,hbuild,rfl⟩
      have hm : t ∈ terminalKeys n gamma := (mem_terminalKeys n gamma t).mpr ⟨hb,ht⟩
      refine ⟨.single _ (some (.inl t)),List.mem_map.mpr ⟨.single _ (.inl t),List.mem_map.mpr ⟨t,hm,rfl⟩,rfl⟩,
        signed maximize z,⟨z,.inl shape,hbuild,rfl⟩,?_⟩
      cases maximize <;> simp [signed, add_comm]
  rw [vals,results] at selected
  exact selected

end EulerSomborGrammar

/- OrderedGraph -/
open SimpleGraph

namespace EulerSomborGrammar

universe u

mutual
  /-- One vertex for the root and one for each position in the child forest. -/
  @[reducible] def TreeShape.Vertex {L : Type u} : TreeShape L → Type
    | .node _ f => Unit ⊕ f.Vertex

  @[reducible] def ForestShape.Vertex {L : Type u} : ForestShape L → Type
    | .empty => Empty
    | .prepend t f => t.Vertex ⊕ f.Vertex
end

mutual
  @[instance_reducible] def TreeShape.fintype {L : Type u} (t : TreeShape L) : Fintype t.Vertex :=
    match t with
    | .node _ f =>
      let _ := f.fintype
      inferInstanceAs (Fintype (Unit ⊕ f.Vertex))

  @[instance_reducible] def ForestShape.fintype {L : Type u} (f : ForestShape L) : Fintype f.Vertex :=
    match f with
    | .empty => inferInstanceAs (Fintype Empty)
    | .prepend t f =>
      let _ := t.fintype
      let _ := f.fintype
      inferInstanceAs (Fintype (t.Vertex ⊕ f.Vertex))
end

attribute [instance] TreeShape.fintype ForestShape.fintype

def TreeShape.root {L : Type u} : (t : TreeShape L) → t.Vertex
  | .node _ _ => Sum.inl ()

mutual
  /-- Parent map on positions in a marked tree. -/
  def TreeShape.parent {L : Type u} : (t : TreeShape L) → t.Vertex → Option t.Vertex
    | .node _ f, v => match v with
      | .inl _ => none
      | .inr w => some ((f.parent w).elim (Sum.inl ()) Sum.inr)

  def ForestShape.parent {L : Type u} : (f : ForestShape L) → f.Vertex → Option f.Vertex
    | .empty, v => nomatch v
    | .prepend t f, v => match v with
      | .inl w => (t.parent w).map Sum.inl
      | .inr w => (f.parent w).map Sum.inr
end

mutual
  def TreeShape.depth {L : Type u} : (t : TreeShape L) → t.Vertex → ℕ
    | .node _ f, v => match v with
      | .inl _ => 0
      | .inr w => f.depth w + 1

  def ForestShape.depth {L : Type u} : (f : ForestShape L) → f.Vertex → ℕ
    | .empty, v => nomatch v
    | .prepend t f, v => match v with
      | .inl w => t.depth w
      | .inr w => f.depth w
end

mutual
  /-- The mark at each ordered position. -/
  def TreeShape.markAt {L : Type u} : (t : TreeShape L) → t.Vertex → Option L
    | .node mark f, v => match v with
      | .inl _ => mark
      | .inr w => f.markAt w

  def ForestShape.markAt {L : Type u} : (f : ForestShape L) → f.Vertex → Option L
    | .empty, v => nomatch v
    | .prepend t f, v => match v with
      | .inl w => t.markAt w
      | .inr w => f.markAt w
end

@[simp] theorem TreeShape.parent_none_iff {L : Type u} (t : TreeShape L) (v : t.Vertex) :
    t.parent v = none ↔ v = t.root := by
  cases t with
  | node _ f =>
    change _ at v
    cases v with
    | inl v => have hv : v = () := Subsingleton.elim _ _; subst v; simp [TreeShape.parent, TreeShape.root]
    | inr v => simp [TreeShape.parent, TreeShape.root]

mutual
  theorem TreeShape.depth_zero_of_no_parent {L : Type u} (t : TreeShape L) (v : t.Vertex)
      (h : t.parent v = none) : t.depth v = 0 := by
    rw [(t.parent_none_iff v).1 h]
    cases t
    rfl

  theorem ForestShape.depth_zero_of_no_parent {L : Type u} (f : ForestShape L) (v : f.Vertex)
      (h : f.parent v = none) : f.depth v = 0 := by
    cases f with
    | empty => exact nomatch v
    | prepend t f =>
      change t.Vertex ⊕ f.Vertex at v
      cases v with
      | inl v => exact t.depth_zero_of_no_parent v (Option.map_eq_none_iff.mp h)
      | inr v => exact f.depth_zero_of_no_parent v (Option.map_eq_none_iff.mp h)
end

mutual
  theorem TreeShape.depth_of_parent {L : Type u} (t : TreeShape L) (v w : t.Vertex)
      (h : t.parent v = some w) : t.depth v = t.depth w + 1 := by
    cases t with
    | node _ f =>
      change Unit ⊕ f.Vertex at v w
      cases v with
      | inl v => simp [TreeShape.parent] at h
      | inr v =>
        change some ((f.parent v).elim (Sum.inl ()) Sum.inr) = some w at h
        cases he : f.parent v with
        | none =>
          have hw : (Sum.inl () : Unit ⊕ f.Vertex) = w := by simpa [he] using h
          subst w
          exact congrArg (· + 1) (f.depth_zero_of_no_parent v he)
        | some w' =>
          have hw : (Sum.inr w' : Unit ⊕ f.Vertex) = w := by simpa [he] using h
          subst w
          have hdepth := f.depth_of_parent v w' he
          change f.depth v + 1 = f.depth w' + 1 + 1
          omega

  theorem ForestShape.depth_of_parent {L : Type u} (f : ForestShape L) (v w : f.Vertex)
      (h : f.parent v = some w) : f.depth v = f.depth w + 1 := by
    cases f with
    | empty => exact nomatch v
    | prepend t f =>
      change t.Vertex ⊕ f.Vertex at v w
      cases v with
      | inl v =>
        obtain ⟨w',h',rfl⟩ := Option.map_eq_some_iff.mp h
        exact t.depth_of_parent v w' h'
      | inr v =>
        obtain ⟨w',h',rfl⟩ := Option.map_eq_some_iff.mp h
        exact f.depth_of_parent v w' h'
end

/-- The tree adjacency encoded by the ordered parent relation. -/
def TreeShape.graph {L : Type u} (t : TreeShape L) : SimpleGraph t.Vertex where
  Adj v w := t.parent v = some w ∨ t.parent w = some v
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun v h => by
    have hd := t.depth_of_parent v v (h.elim id id)
    omega⟩

theorem TreeShape.connected {L : Type u} (t : TreeShape L) : t.graph.Connected := by
  have h (v : t.Vertex) : t.graph.Reachable v t.root := by
    suffices h : ∀ n v, t.depth v = n → t.graph.Reachable v t.root from h _ v rfl
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro v hv
      cases he : t.parent v with
      | none =>
        rw [(t.parent_none_iff v).1 he]
      | some w =>
        have ht := t.depth_of_parent v w he
        exact (SimpleGraph.Adj.reachable (G := t.graph) (Or.inl he)).trans (ih (t.depth w) (by omega) w rfl)
  have : Nonempty t.Vertex := ⟨t.root⟩
  exact ⟨fun v w => (h v).trans (h w).symm⟩

private noncomputable def TreeShape.edgeOf {L : Type u} (t : TreeShape L) (v : {v // v ≠ t.root}) : t.graph.edgeSet :=
  ⟨s(v.val,(t.parent v.val).getD t.root), by
    apply (SimpleGraph.mem_edgeSet (G := t.graph)).mpr
    cases h : t.parent v.val with
    | none => exact (v.property ((t.parent_none_iff v.val).1 h)).elim
    | some w => exact Or.inl (by simp [h])⟩

private theorem TreeShape.edgeOf_bijective {L : Type u} (t : TreeShape L) : Function.Bijective t.edgeOf := by
  constructor
  · intro v w h
    apply Subtype.ext
    have he := congrArg Subtype.val h
    simp only [edgeOf, Sym2.eq_iff] at he
    rcases he with ⟨hv,_⟩ | ⟨hv,hw⟩
    · exact hv
    · have h₁ : t.parent v.val = some w.val := by
        cases h : t.parent v.val with
        | none => exact (v.property ((t.parent_none_iff v.val).1 h)).elim
        | some v' => simpa [h] using hw
      have h₂ : t.parent w.val = some v.val := by
        cases h : t.parent w.val with
        | none => exact (w.property ((t.parent_none_iff w.val).1 h)).elim
        | some w' => simpa [h] using hv.symm
      have hd₁ := t.depth_of_parent v.val w.val h₁
      have hd₂ := t.depth_of_parent w.val v.val h₂
      omega
  · rintro ⟨e,he⟩
    obtain ⟨v,w,rfl⟩ : ∃ v w, e = s(v,w) := Sym2.ind (fun v w => ⟨v,w,rfl⟩) e
    have hvw : t.parent v = some w ∨ t.parent w = some v := (SimpleGraph.mem_edgeSet (G := t.graph)).mp he
    have nonroot (a b) (h : t.parent a = some b) : a ≠ t.root := by
      intro he
      have hp := (t.parent_none_iff a).2 he
      simp [hp] at h
    rcases hvw with h | h
    · refine ⟨⟨v,nonroot v w h⟩,Subtype.ext ?_⟩
      simp [edgeOf,h]
    · refine ⟨⟨w,nonroot w v h⟩,Subtype.ext ?_⟩
      simpa only [edgeOf,h,Option.getD_some] using Sym2.eq_swap (a := w) (b := v)

/-- The nonroot positions are in one-to-one correspondence with the tree edges. -/
noncomputable def TreeShape.edgeEquiv {L : Type u} (t : TreeShape L) :
    {v // v ≠ t.root} ≃ t.graph.edgeSet :=
  Equiv.ofBijective t.edgeOf t.edgeOf_bijective

theorem TreeShape.edgeEquiv_val {L : Type u} (t : TreeShape L) (v : {v // v ≠ t.root}) :
    (t.edgeEquiv v).val = s(v.val,(t.parent v.val).getD t.root) := rfl

/-- Every decoded ordered marked tree is an actual simple tree, for all orders. -/
theorem TreeShape.isTree {L : Type u} (t : TreeShape L) : t.graph.IsTree := by
  classical
  refine (isTree_iff_connected_and_card).2 ⟨t.connected, ?_⟩
  rw [← Nat.card_congr (Equiv.ofBijective t.edgeOf t.edgeOf_bijective), Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card]
  have h : 0 < Fintype.card t.Vertex := Fintype.card_pos_iff.mpr ⟨t.root⟩
  simp only [Fintype.card_subtype_compl, Fintype.card_unique]
  omega

def RecordsMarks {L V : Type*} (marks : Finset L) (name : V → Option L) : Prop :=
  (∀ m, m ∈ marks ↔ ∃ v, name v = some m) ∧ ∀ v w m, name v = some m → name w = some m → v = w

private theorem recordsMarks_sum {L V W : Type*} [DecidableEq L] {A B : Finset L}
    {a : V → Option L} {b : W → Option L} (hA : RecordsMarks A a) (hB : RecordsMarks B b)
    (hdisj : Disjoint A B) : RecordsMarks (A ∪ B) (Sum.elim a b) := by
  constructor
  · intro m
    rw [Finset.mem_union, hA.1, hB.1]
    constructor
    · rintro (⟨v,hv⟩ | ⟨w,hw⟩)
      · exact ⟨.inl v,hv⟩
      · exact ⟨.inr w,hw⟩
    · rintro ⟨v | w,h⟩
      · exact Or.inl ⟨v,h⟩
      · exact Or.inr ⟨w,h⟩
  · intro x y m hx hy
    cases x with
    | inl v =>
      cases y with
      | inl w => exact congrArg Sum.inl (hA.2 v w m hx hy)
      | inr w => exact (Finset.disjoint_left.mp hdisj ((hA.1 m).2 ⟨v,hx⟩) ((hB.1 m).2 ⟨w,hy⟩)).elim
    | inr v =>
      cases y with
      | inl w => exact (Finset.disjoint_left.mp hdisj ((hA.1 m).2 ⟨w,hy⟩) ((hB.1 m).2 ⟨v,hx⟩)).elim
      | inr w => exact congrArg Sum.inr (hB.2 v w m hx hy)

private def rootMarks {L : Type*} : Option L → Finset L
  | none => ∅
  | some m => {m}

private theorem rootMarks_exact {L : Type*} (m : Option L) :
    RecordsMarks (rootMarks m) (fun _ : Unit => m) := by
  classical
  constructor
  · intro a
    cases m <;> simp [rootMarks, eq_comm]
  · intro _ _ _ _ _
    exact Subsingleton.elim _ _

def BuildRecords {L : Type u} (k : BuildKey L) (shape : TreeShape L ⊕ ForestShape L) : Prop :=
  match k, shape with
  | .inl t, .inl s => t.size = Fintype.card s.Vertex ∧ RecordsMarks t.marks s.markAt
  | .inr f, .inr s => f.size = Fintype.card s.Vertex ∧ RecordsMarks f.marks s.markAt
  | _, _ => False

/-- The size and mark fields are exactly the number of positions and the
    injective mark assignment in every ordered realization. -/
theorem OrderedBuild.size_marks {L : Type u} [DecidableEq L] {neighbors : L → Finset L} {inv : KeyInventory L}
    {k : BuildKey L} {z : ℝ} {shape : TreeShape L ⊕ ForestShape L} (h : OrderedBuild neighbors inv k z shape) :
    BuildRecords k shape := by
  classical
  induction h with
  | empty mark degree =>
    change 0 = Fintype.card Empty ∧ RecordsMarks ∅ ForestShape.empty.markAt
    constructor
    · simp
    · constructor
      · intro m
        constructor
        · intro hm; exact (Finset.notMem_empty m hm).elim
        · rintro ⟨v,hv⟩; exact nomatch v
      · intro v
        exact nomatch v
  | @attach f flag z children _ hg _ ih =>
    obtain ⟨hsize,hmarks⟩ := ih
    constructor
    · change f.size + 1 = Fintype.card (Unit ⊕ children.Vertex)
      rw [Fintype.card_sum, Fintype.card_unit, hsize, Nat.add_comm]
    · have hd : Disjoint (rootMarks f.parentMark) f.marks := by
        cases hm : f.parentMark with
        | none => simp [rootMarks]
        | some m => simpa [rootMarks, hm] using hg.2 m hm
      have h := recordsMarks_sum (rootMarks_exact f.parentMark) hmarks hd
      have he : (TreeShape.node f.parentMark children).markAt =
          (Sum.elim (fun _ : Unit => f.parentMark) children.markAt) := by
        funext v
        change Unit ⊕ children.Vertex at v
        cases v <;> rfl
      rw [he]
      change @RecordsMarks L (Unit ⊕ children.Vertex) (match f.parentMark with | none => f.marks | some m => insert m f.marks) _
      cases hm : f.parentMark <;> simpa [rootMarks, hm, Finset.singleton_union] using h
  | @prepend t f a b first rest _ _ legal _ _ iht ihf =>
    obtain ⟨hs₁,hm₁⟩ := iht
    obtain ⟨hs₂,hm₂⟩ := ihf
    constructor
    · change t.size + f.size = Fintype.card (first.Vertex ⊕ rest.Vertex)
      rw [Fintype.card_sum,hs₁,hs₂]
    · have he : (ForestShape.prepend first rest).markAt = Sum.elim first.markAt rest.markAt := by
        funext v
        change first.Vertex ⊕ rest.Vertex at v
        cases v <;> rfl
      rw [he]
      exact recordsMarks_sum hm₁ hm₂ legal.2.2.1

theorem OrderedBuild.mark_at_root {L : Type u} [DecidableEq L] {neighbors : L → Finset L} {inv : KeyInventory L}
    {k : TreeKey L} {z : ℝ} {shape : TreeShape L} (h : OrderedBuild neighbors inv (.inl k) z (.inl shape)) :
    shape.markAt shape.root = k.rootMark := by
  cases h
  rfl

def ChordFree {L V : Type*} (neighbors : L → Finset L) (p : V → Option V) (name : V → Option L) : Prop :=
  ∀ v w a b, p v = some w → name w = some a → name v = some b → b ∉ neighbors a

def ChordFreeBuild {L : Type u} (neighbors : L → Finset L) (key : BuildKey L)
    (shape : TreeShape L ⊕ ForestShape L) : Prop :=
  match key, shape with
  | .inl _, .inl t => ChordFree neighbors t.parent t.markAt
  | .inr k, .inr f => ChordFree neighbors f.parent f.markAt ∧
      ∀ v a b, f.parent v = none → k.parentMark = some a → f.markAt v = some b → b ∉ neighbors a
  | _, _ => False

/-- A graph built from an accepted shape never uses a chord as a tree edge. -/
theorem OrderedBuild.chord_free {L : Type u} [DecidableEq L] {neighbors : L → Finset L} {inv : KeyInventory L}
    {k : BuildKey L} {z : ℝ} {shape : TreeShape L ⊕ ForestShape L} (h : OrderedBuild neighbors inv k z shape) :
    ChordFreeBuild neighbors k shape := by
  induction h with
  | empty mark degree =>
    constructor
    · intro v; exact nomatch v
    · intro v; exact nomatch v
  | @attach f flag x children _ _ _ ih =>
    obtain ⟨inner,boundary⟩ := ih
    intro v w a b hparent ha hb
    change Unit ⊕ children.Vertex at v w
    cases v with
    | inl _ => cases hparent
    | inr v =>
      change some ((children.parent v).elim (Sum.inl ()) Sum.inr) = some w at hparent
      cases he : children.parent v with
      | none =>
        have hw : (Sum.inl () : Unit ⊕ children.Vertex) = w := by simpa [he] using hparent
        subst w
        exact boundary v a b he ha hb
      | some p =>
        have hw : (Sum.inr p : Unit ⊕ children.Vertex) = w := by simpa [he] using hparent
        subst w
        exact inner v p a b he ha hb
  | @prepend first rest x y t f _ _ legal ht _ iht ihf =>
    obtain ⟨inner,boundary⟩ := ihf
    constructor
    · intro v w a b hp ha hb
      change t.Vertex ⊕ f.Vertex at v w
      cases v with
      | inl v =>
        obtain ⟨p,he,rfl⟩ := Option.map_eq_some_iff.mp hp
        exact iht v p a b he ha hb
      | inr v =>
        obtain ⟨p,he,rfl⟩ := Option.map_eq_some_iff.mp hp
        exact inner v p a b he ha hb
    · intro v a b hp ha hb
      change t.Vertex ⊕ f.Vertex at v
      cases v with
      | inl v =>
        have hv := (t.parent_none_iff v).1 (Option.map_eq_none_iff.mp hp)
        subst v
        change t.markAt t.root = some b at hb
        rw [ht.mark_at_root] at hb
        exact legal.2.2.2 a b ha hb
      | inr v => exact boundary v a b (Option.map_eq_none_iff.mp hp) ha hb

noncomputable def markedVertex {L : Type u} [Fintype L] (t : TreeShape L) (h : RecordsMarks Finset.univ t.markAt) : L ↪ t.Vertex := by
  classical
  let e : L → t.Vertex := fun m => ((h.1 m).1 (Finset.mem_univ m)).choose
  have eq (m : L) : t.markAt (e m) = some m := ((h.1 m).1 (Finset.mem_univ m)).choose_spec
  exact ⟨e, fun {a b} hab => Option.some.inj ((eq a).symm.trans ((congrArg t.markAt hab).trans (eq b)))⟩

theorem markedVertex_eq {L : Type u} [Fintype L] (t : TreeShape L) (h : RecordsMarks Finset.univ t.markAt)
    (m : L) : t.markAt (markedVertex t h m) = some m := ((h.1 m).1 (Finset.mem_univ m)).choose_spec

/-- Transport the marked chord patterns along an injective vertex labeling. -/
theorem ChordPattern.map {L V : Type*} [DecidableEq L] [DecidableEq V] (e : L ↪ V)
    {r : ℕ} {F : Finset (Sym2 L)} (h : ChordPattern r F) :
    ChordPattern r (F.map ⟨Sym2.map e,Sym2.map.injective e.injective⟩) := by
  cases h with
  | single a b ab =>
    simpa using ChordPattern.single (e a) (e b) (e.injective.ne ab)
  | incident a b c ab ac bc =>
    simpa using ChordPattern.incident (e a) (e b) (e c) (e.injective.ne ab) (e.injective.ne ac) (e.injective.ne bc)
  | disjoint a b c d ab ac ad bc bd cd =>
    simpa using ChordPattern.disjoint (e a) (e b) (e c) (e d) (e.injective.ne ab) (e.injective.ne ac)
      (e.injective.ne ad) (e.injective.ne bc) (e.injective.ne bd) (e.injective.ne cd)

/-- Each complete accepted shape realizes a simple graph of the exact order
    and excess. Marks transport the prescribed chord pattern into the tree. -/
theorem OrderedBuild.realizes_domain {L : Type u} [Fintype L] [DecidableEq L] {neighbors : L → Finset L}
    {inv : KeyInventory L} {k : TreeKey L} {z : ℝ} {shape : TreeShape L}
    (h : OrderedBuild neighbors inv (.inl k) z (.inl shape)) (hfull : k.marks = Finset.univ)
    {r : ℕ} {F : Finset (Sym2 L)} (hpattern : ChordPattern r F)
    (hNeighbors : ∀ a b, s(a,b) ∈ F → b ∈ neighbors a) :
    ∃ _ : DecidableEq shape.Vertex, ∃ c : GraphCode shape.Vertex r,
      c.tree = shape.graph ∧ c.root = shape.root ∧ Fintype.card shape.Vertex = k.size := by
  classical
  have hr := h.size_marks
  change k.size = Fintype.card shape.Vertex ∧ RecordsMarks k.marks shape.markAt at hr
  let e := markedVertex shape (hfull ▸ hr.2)
  let chords := F.map ⟨Sym2.map e,Sym2.map.injective e.injective⟩
  have hp := hpattern.map e
  have hchord : Disjoint shape.graph.edgeSet (chords : Set (Sym2 shape.Vertex)) := by
    rw [Set.disjoint_left]
    intro f htree hf
    obtain ⟨f',hf',rfl⟩ := Finset.mem_map.mp hf
    obtain ⟨a,b,rfl⟩ : ∃ a b, f' = s(a,b) := Sym2.ind (fun a b => ⟨a,b,rfl⟩) f'
    have fresh : ChordFree neighbors shape.parent shape.markAt := h.chord_free
    change shape.parent (e a) = some (e b) ∨ shape.parent (e b) = some (e a) at htree
    have ha := markedVertex_eq shape (hfull ▸ hr.2) a
    have hb := markedVertex_eq shape (hfull ▸ hr.2) b
    rcases htree with hparent | hparent
    · exact (fresh _ _ b a hparent hb ha) (hNeighbors b a (Sym2.eq_swap ▸ hf'))
    · exact (fresh _ _ a b hparent ha hb) (hNeighbors a b hf')
  exact ⟨Classical.decEq _,⟨shape.graph,shape.isTree,shape.root,chords,hp,hchord⟩,rfl,rfl,hr.1.symm⟩

end EulerSomborGrammar

/- UnfoldedTrees -/
namespace EulerSomborGrammar

open SimpleGraph

abbrev SubtreeVertex {V : Type*} (p : V → Option V) (t : V) := {v // Below p t v}
abbrev Child {V : Type*} (p : V → Option V) (t : V) := {v // p v = some t}

/-- A rooted subtree is the root and the disjoint union of its child subtrees. -/
noncomputable def splitSubtree {V : Type*} (p : V → Option V) (depth : V → ℕ)
    (depthStep : ∀ {v w}, p v = some w → depth v = depth w + 1) (t : V) :
    (Unit ⊕ (Σ c : Child p t, SubtreeVertex p c.val)) ≃ SubtreeVertex p t := by
  let embed : (Unit ⊕ (Σ c : Child p t, SubtreeVertex p c.val)) → SubtreeVertex p t := fun
    | .inl _ => ⟨t,⟨0,rfl⟩⟩
    | .inr ⟨c,v⟩ => ⟨v.val,below_parent p c.property v.property⟩
  have above (c : Child p t) (v : SubtreeVertex p c.val) : v.val ≠ t := by
    obtain ⟨k,h⟩ := v.property
    have he := steps_depth p depth depthStep h
    have hc := depthStep c.property
    intro hv
    rw [hv] at he
    omega
  apply Equiv.ofBijective embed
  constructor
  · intro a b h
    have hval := congrArg Subtype.val h
    rcases a with a | ⟨a,v⟩ <;> rcases b with b | ⟨b,w⟩
    · congr
    · exact (above b w hval.symm).elim
    · exact (above a v hval).elim
    · change v.val = w.val at hval
      have vb := hval ▸ v.property
      obtain ⟨_,_,unique⟩ := unique_child_subtree p depth depthStep (above b w)
        (below_parent p b.property w.property)
      have eq : a = b := Subtype.ext ((unique a.val ⟨a.property,vb⟩).trans (unique b.val ⟨b.property,w.property⟩).symm)
      subst b
      have eq : v = w := Subtype.ext hval
      subst w
      rfl
  · intro v
    by_cases hv : v.val = t
    · exact ⟨.inl (),Subtype.ext hv.symm⟩
    · obtain ⟨c,⟨hc,hw⟩,_⟩ := unique_child_subtree p depth depthStep hv v.property
      exact ⟨.inr ⟨⟨c,hc⟩,⟨v.val,hw⟩⟩,Subtype.ext rfl⟩

/-- The split preserves the underlying vertices on every child component. -/
@[simp] theorem splitSubtree_child {V : Type*} (p : V → Option V) (depth : V → ℕ)
    (depthStep : ∀ {v w}, p v = some w → depth v = depth w + 1) (t : V)
    (c : Child p t) (v : SubtreeVertex p c.val) :
    ((splitSubtree p depth depthStep t) (.inr ⟨c,v⟩)).val = v.val := rfl

@[simp] theorem splitSubtree_root {V : Type*} (p : V → Option V) (depth : V → ℕ)
    (depthStep : ∀ {v w}, p v = some w → depth v = depth w + 1) (t : V) :
    ((splitSubtree p depth depthStep t) (.inl ())).val = t := rfl

/-- The local parent uses the original rooted-tree relation, with its root
    detached from the rest of the graph. -/
noncomputable def localParent {V : Type*} (p : V → Option V) (t : V) (v : SubtreeVertex p t) :
    Option (SubtreeVertex p t) := by
  classical
  exact (p v.val).pbind fun w _ => if h : Below p t w then some ⟨w,h⟩ else none

/-- Every proper descendant has a parent within the local subtree. -/
theorem localParent_eq_some {V : Type*} (p : V → Option V) (t : V) (v : SubtreeVertex p t)
    (hne : v.val ≠ t) : ∃ w : SubtreeVertex p t, localParent p t v = some w := by
  classical
  obtain ⟨k,hk⟩ := v.property
  cases k with
  | zero => exact (hne (Option.some.inj hk)).elim
  | succ k =>
    change (p v.val).bind (parentSteps p k) = some t at hk
    cases hp : p v.val with
    | none => simp [hp] at hk
    | some w =>
      have hw : Below p t w := ⟨k,by simpa [hp] using hk⟩
      exact ⟨⟨w,hw⟩,by simp [localParent,hp,hw]⟩

/-- At the local root the parent has been detached. -/
theorem localParent_root {V : Type*} (p : V → Option V) (depth : V → ℕ)
    (depthStep : ∀ {v w}, p v = some w → depth v = depth w + 1) (t : V)
    (v : SubtreeVertex p t) (hv : v.val = t) : localParent p t v = none := by
  classical
  cases hp : p v.val with
  | none => simp [localParent, hp]
  | some w =>
    have hdepth := depthStep hp
    rw [hv] at hdepth
    have hw : ¬Below p t w := by
      rintro ⟨k,h⟩
      have hd := steps_depth p depth depthStep h
      omega
    simp [localParent, hp, hw]

private def sigmaFinSplit {n : ℕ} (Q : Fin (n+1) → Type*) :
    (Σ i, Q i) ≃ Q 0 ⊕ (Σ i : Fin n, Q i.succ) where
  toFun q := Fin.cases (motive := fun i => Q i → _) (fun x => .inl x) (fun i x => .inr ⟨i,x⟩) q.1 q.2
  invFun q := match q with
    | .inl x => ⟨0,x⟩
    | .inr ⟨i,x⟩ => ⟨i.succ,x⟩
  left_inv := by rintro ⟨i,x⟩; induction i using Fin.cases with | zero => rfl | succ i => rfl
  right_inv := by rintro (x | ⟨i,x⟩) <;> rfl

private def packParent {L : Type*} {A : Type*} (shapes : A → TreeShape L)
    (v : Σ a, (shapes a).Vertex) : Option (Σ a, (shapes a).Vertex) :=
  ((shapes v.1).parent v.2).map (Sigma.mk v.1)

private theorem assembleFinForest {L : Type*} (n : ℕ) (shapes : Fin n → TreeShape L) :
    ∃ f : ForestShape L, ∃ e : (Σ i, (shapes i).Vertex) ≃ f.Vertex,
      (∀ i v, f.markAt (e ⟨i,v⟩) = (shapes i).markAt v) ∧
      (∀ v, f.parent (e v) = (packParent shapes v).map e) := by
  induction n with
  | zero =>
    let e : (Σ i, (shapes i).Vertex) ≃ (ForestShape.empty : ForestShape L).Vertex :=
      { toFun := fun v => Fin.elim0 v.1
        invFun := fun v => nomatch v
        left_inv := fun v => Fin.elim0 v.1
        right_inv := fun v => nomatch v }
    exact ⟨.empty,e,fun i _ => Fin.elim0 i,fun v => Fin.elim0 v.1⟩
  | succ n ih =>
    obtain ⟨rest,e,hmark,hparent⟩ := ih (fun i => shapes i.succ)
    let f := ForestShape.prepend (shapes 0) rest
    let ef : (Σ i, (shapes i).Vertex) ≃ f.Vertex :=
      (sigmaFinSplit (fun i => (shapes i).Vertex)).trans (Equiv.sumCongr (Equiv.refl _) e)
    refine ⟨f,ef,?_,?_⟩
    · intro i v
      induction i using Fin.cases with
      | zero => rfl
      | succ i => exact hmark i v
    · rintro ⟨i,v⟩
      induction i using Fin.cases with
      | zero =>
        change ((shapes 0).parent v).map Sum.inl = _
        simp only [packParent]
        cases (shapes 0).parent v <;> rfl
      | succ i =>
        change (rest.parent (e ⟨i,v⟩)).map Sum.inr = _
        rw [hparent]
        simp only [packParent]
        cases (shapes i.succ).parent v <;> rfl

private theorem assembleForest {L A : Type*} [Fintype A] (shapes : A → TreeShape L) :
    ∃ f : ForestShape L, ∃ e : (Σ i, (shapes i).Vertex) ≃ f.Vertex,
      (∀ i v, f.markAt (e ⟨i,v⟩) = (shapes i).markAt v) ∧
      (∀ v, f.parent (e v) = (packParent shapes v).map e) := by
  classical
  let b := Fintype.equivFin A
  obtain ⟨f,e,hmark,hparent⟩ := assembleFinForest (Fintype.card A) (fun i => shapes (b.symm i))
  let shift := Equiv.sigmaCongrLeft (β := fun a => (shapes a).Vertex) b.symm
  let e' := shift.symm.trans e
  have hm : ∀ v : Σ i, (shapes i).Vertex, f.markAt (e' v) = (shapes v.1).markAt v.2 := by
    intro v
    obtain ⟨⟨j,w⟩,rfl⟩ := shift.surjective v
    change f.markAt (e (shift.symm (shift ⟨j,w⟩))) = (shapes (b.symm j)).markAt w
    rw [Equiv.symm_apply_apply]
    exact hmark j w
  refine ⟨f,e',fun i v => hm ⟨i,v⟩,?_⟩
  intro v
  obtain ⟨⟨j,w⟩,rfl⟩ := shift.surjective v
  have he : packParent shapes (shift ⟨j,w⟩) =
      (packParent (fun i => shapes (b.symm i)) ⟨j,w⟩).map shift := by
    change ((shapes (b.symm j)).parent w).map (Sigma.mk (b.symm j)) =
      (((shapes (b.symm j)).parent w).map (Sigma.mk j)).map shift
    cases (shapes (b.symm j)).parent w <;> rfl
  simp only [e', Equiv.trans_apply, Equiv.symm_apply_apply, he, Option.map_map]
  have hp := hparent ⟨j,w⟩
  rw [hp]
  exact congrArg (fun m => (packParent (fun i => shapes (b.symm i)) ⟨j,w⟩).map m)
    (by funext x; simp)

private theorem localParent_some_iff {V : Type*} (p : V → Option V) (t : V) (v w : SubtreeVertex p t) :
    localParent p t v = some w ↔ p v.val = some w.val := by
  classical
  cases he : p v.val with
  | none => simp [localParent, he]
  | some u =>
    constructor
    · intro h
      by_cases hu : Below p t u
      · exact congrArg some (congrArg Subtype.val (by simpa [localParent, he, hu] using h) : u = w.val)
      · simp [localParent, he, hu] at h
    · intro h
      have eq := Option.some.inj h
      subst u
      simp [localParent, he, w.property]

/-- Every finite rooted subtree can be unfolded into an ordered shape while
    preserving the mark of every vertex and the exact parent map. -/
theorem unfoldSubtree {L V : Type*} [Fintype V] (p : V → Option V) (depth : V → ℕ)
    (depthStep : ∀ {v w}, p v = some w → depth v = depth w + 1) (mark : V → Option L) (t : V) :
    ∃ shape : TreeShape L, ∃ e : shape.Vertex ≃ SubtreeVertex p t,
      (e shape.root).val = t ∧ (∀ v, shape.markAt v = mark (e v).val) ∧
      ∀ v, (shape.parent v).map e = localParent p t (e v) := by
  classical
  suffices h : ∀ n t, Fintype.card (SubtreeVertex p t) = n →
      ∃ shape : TreeShape L, ∃ e : shape.Vertex ≃ SubtreeVertex p t,
        (e shape.root).val = t ∧ (∀ v, shape.markAt v = mark (e v).val) ∧
        ∀ v, (shape.parent v).map e = localParent p t (e v) from h _ t rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro t hn
    let split := splitSubtree p depth depthStep t
    have smaller (c : Child p t) : Fintype.card (SubtreeVertex p c.val) < n := by
      rw [← hn]
      let inc : SubtreeVertex p c.val → SubtreeVertex p t := fun v => split (.inr ⟨c,v⟩)
      apply Fintype.card_lt_of_injective_of_notMem inc (b := split (.inl ()))
      · intro v w h
        have h' := Sum.inr.inj (split.injective h)
        cases h'
        rfl
      · rintro ⟨v,h⟩
        cases split.injective h
    choose shapes es eroot emark eparent using fun c : Child p t => ih _ (smaller c) c.val rfl
    obtain ⟨forest, ef, hfmark, hfparent⟩ := assembleForest shapes
    let esig := Equiv.sigmaCongrRight es
    let shape := TreeShape.node (mark t) forest
    let e : shape.Vertex ≃ SubtreeVertex p t :=
      (Equiv.sumCongr (Equiv.refl Unit) (ef.symm.trans esig)).trans split
    have eChild (c : Child p t) (v : (shapes c).Vertex) :
        e (.inr (ef ⟨c,v⟩)) = split (.inr ⟨c,es c v⟩) := by
      change split (.inr (esig (ef.symm (ef ⟨c,v⟩)))) = _
      rw [Equiv.symm_apply_apply]
      rfl
    refine ⟨shape,e,rfl,?_,?_⟩
    · intro v
      change Unit ⊕ forest.Vertex at v
      rcases v with _ | v
      · rfl
      · obtain ⟨⟨c,v⟩,rfl⟩ := ef.surjective v
        change forest.markAt (ef ⟨c,v⟩) = mark (e (.inr (ef ⟨c,v⟩))).val
        rw [hfmark, emark, eChild]
        rfl
    · intro v
      change Unit ⊕ forest.Vertex at v
      rcases v with _ | v
      · exact (localParent_root p depth depthStep t _ rfl).symm
      · obtain ⟨⟨c,v⟩,rfl⟩ := ef.surjective v
        change (some ((forest.parent (ef ⟨c,v⟩)).elim (Sum.inl ()) Sum.inr)).map e =
          localParent p t (e (.inr (ef ⟨c,v⟩)))
        rw [hfparent, eChild]
        change (some ((((shapes c).parent v).map (Sigma.mk c) |>.map ef).elim
          (Sum.inl ()) Sum.inr)).map e = _
        have hp := eparent c v
        cases he : (shapes c).parent v with
        | none =>
          rw [he] at hp
          have hv : (es c v).val = c.val := by
            by_contra hn
            obtain ⟨w,hw⟩ := localParent_eq_some p c.val (es c v) hn
            rw [hw] at hp
            cases hp
          change some (split (.inl ())) = localParent p t (split (.inr ⟨c,es c v⟩))
          symm
          apply (localParent_some_iff p t _ _).2
          change p (es c v).val = some t
          rw [hv]
          exact c.property
        | some w =>
          rw [he] at hp
          have hp' : p (es c v).val = some (es c w).val := (localParent_some_iff p _ _ _).1 hp.symm
          change some (e (.inr (ef ⟨c,w⟩))) = localParent p t (split (.inr ⟨c,es c v⟩))
          rw [eChild]
          symm
          exact (localParent_some_iff p t _ _).2 hp'

/-- Finite simple trees have a rooted ordered representation up to graph isomorphism. -/
theorem ordered_tree_iso {L V : Type*} [Fintype V] (T : SimpleGraph V) (ht : T.IsTree)
    (root : V) (mark : V → Option L) :
    ∃ shape : TreeShape L, ∃ e : shape.graph ≃g T,
      e shape.root = root ∧ ∀ v, shape.markAt v = mark (e v) := by
  let p := parent T ht root
  let depth : V → ℕ := fun v => T.dist v root
  have depthStep : ∀ {v w}, p v = some w → depth v = depth w + 1 :=
    fun {v w} h => ((parent_iff T ht root v w).1 h).2.symm
  obtain ⟨shape,e,hroot,hmark,hparent⟩ := unfoldSubtree p depth depthStep mark root
  let forget : SubtreeVertex p root ≃ V :=
    { toFun := Subtype.val
      invFun := fun v => ⟨v,reachable_global_root T ht root v⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let e' := e.trans forget
  have parentPreserved (v w : shape.Vertex) :
      shape.parent v = some w ↔ p (e' v) = some (e' w) := by
    change shape.parent v = some w ↔ p (e v).val = some (e w).val
    rw [← localParent_some_iff p root (e v) (e w), ← hparent]
    cases shape.parent v <;> simp [e.injective.eq_iff]
  have adj {v w} : T.Adj (e' v) (e' w) ↔ shape.graph.Adj v w := by
    rw [tree_adj_iff T ht root]
    exact or_congr (parentPreserved v w).symm (parentPreserved w v).symm
  exact ⟨shape,⟨e',adj⟩,hroot,hmark⟩

end EulerSomborGrammar

/- ShapeWeights -/
open scoped Finset

namespace EulerSomborGrammar

universe u

def ForestShape.rootCount {L : Type u} : ForestShape L → ℕ
  | .empty => 0
  | .prepend _ rest => rest.rootCount + 1

def chordDegree {L : Type u} (neighbors : L → Finset L) : Option L → ℕ
  | none => 0
  | some m => (neighbors m).card

def TreeShape.rootDegree {L : Type u} (neighbors : L → Finset L) (flag : Bool) : TreeShape L → ℕ
  | .node m fs => fs.rootCount + flag.toNat + chordDegree neighbors m

mutual
  /-- Degree including the reserved parent incidence and the chord incidences. -/
  def TreeShape.degAt {L : Type u} (neighbors : L → Finset L) (flag : Bool) :
      (shape : TreeShape L) → shape.Vertex → ℕ
    | .node m fs, v => match v with
      | .inl _ => (TreeShape.node m fs).rootDegree neighbors flag
      | .inr v => fs.degAt neighbors v

  def ForestShape.degAt {L : Type u} (neighbors : L → Finset L) :
      (shape : ForestShape L) → shape.Vertex → ℕ
    | .empty, v => nomatch v
    | .prepend first rest, v => match v with
      | .inl v => first.degAt neighbors true v
      | .inr v => rest.degAt neighbors v
end

mutual
  /-- Costs of only the tree edges, with final degrees on both endpoints. -/
  noncomputable def TreeShape.treeCost {L : Type u} (neighbors : L → Finset L) (flag : Bool) : TreeShape L → ℝ
    | .node m fs => fs.forestCost neighbors ((TreeShape.node m fs).rootDegree neighbors flag)

  noncomputable def ForestShape.forestCost {L : Type u} (neighbors : L → Finset L) (parentDegree : ℕ) : ForestShape L → ℝ
    | .empty => 0
    | .prepend first rest => charge parentDegree (first.rootDegree neighbors true) +
      first.treeCost neighbors true + rest.forestCost neighbors parentDegree
end

private theorem rootDegree_eq {L : Type u} [DecidableEq L] (neighbors : L → Finset L)
    (k : ForestKey L) (f : ForestShape L) (flag : Bool) (hcount : k.count = f.rootCount)
    (hdegree : k.parentDegree = k.rootDegree neighbors flag) :
    k.parentDegree = (TreeShape.node k.parentMark f).rootDegree neighbors flag := by
  rw [hdegree, ForestKey.rootDegree, hcount]
  cases k.parentMark <;> rfl

def MarksDegrees {L V : Type*} (markAt : V → Option L) (degAt : V → ℕ)
    (marks : Finset L) (degrees : L → Option ℕ) : Prop :=
  (∀ v m, markAt v = some m → degrees m = some (degAt v)) ∧
    ∀ m, m ∉ marks → degrees m = none

def ShapeWeightSpec {L : Type u} (neighbors : L → Finset L) (k : BuildKey L) (z : ℝ)
    (shape : TreeShape L ⊕ ForestShape L) : Prop :=
  match k, shape with
  | .inl t, .inl s =>
    t.finalDegree = s.rootDegree neighbors t.hasParent ∧ z = s.treeCost neighbors t.hasParent ∧
      MarksDegrees s.markAt (s.degAt neighbors t.hasParent) t.marks t.markedDegrees
  | .inr f, .inr s =>
    f.count = s.rootCount ∧ z = s.forestCost neighbors f.parentDegree ∧
      MarksDegrees s.markAt (s.degAt neighbors) f.marks f.markedDegrees
  | _, _ => False

/-- The state key records precisely the shape's final degree and its marked
    degree vector, and the optimizer charges each shape edge exactly once. -/
theorem OrderedBuild.shape_weight {L : Type u} [DecidableEq L] {neighbors : L → Finset L} {inv : KeyInventory L}
    {k : BuildKey L} {z : ℝ} {shape : TreeShape L ⊕ ForestShape L} (h : OrderedBuild neighbors inv k z shape) :
    ShapeWeightSpec neighbors k z shape := by
  classical
  induction h with
  | empty mark degree =>
    refine ⟨rfl,rfl,?_,?_⟩
    · intro v; exact nomatch v
    · intro m _; rfl
  | @attach f flag x children _ hg hb ih =>
    obtain ⟨hn,hcost,hmarked,habsent⟩ := ih
    have hdegree := rootDegree_eq neighbors f children flag hn hg.1
    have hrecords := hb.size_marks
    change f.size = Fintype.card children.Vertex ∧ RecordsMarks f.marks children.markAt at hrecords
    refine ⟨hdegree,?_,?_,?_⟩
    · change x = children.forestCost neighbors ((TreeShape.node f.parentMark children).rootDegree neighbors flag)
      simpa only [← hdegree] using hcost
    · intro v m hm
      change Unit ⊕ children.Vertex at v
      cases v with
      | inl u =>
        change f.parentMark = some m at hm
        change (if f.parentMark = some m then some f.parentDegree else f.markedDegrees m) =
          some ((TreeShape.node f.parentMark children).rootDegree neighbors flag)
        rw [ite_eq_left hm,hdegree]
      | inr v =>
        change children.markAt v = some m at hm
        have hmn : f.parentMark ≠ some m := fun bad =>
          hg.2 m bad ((hrecords.2.1 m).2 ⟨v,hm⟩)
        change (if f.parentMark = some m then some f.parentDegree else f.markedDegrees m) =
          some (children.degAt neighbors v)
        simpa only [ite_eq_right hmn] using hmarked v m hm
    · intro m hm
      change (if f.parentMark = some m then some f.parentDegree else f.markedDegrees m) = none
      have hn : m ∉ f.marks := by
        intro h
        apply hm
        change m ∈ (match f.parentMark with | none => f.marks | some a => insert a f.marks)
        cases f.parentMark <;> simp [h]
      have hm' : f.parentMark ≠ some m := by
        intro h
        apply hm
        change m ∈ (match f.parentMark with | none => f.marks | some a => insert a f.marks)
        simp [h]
      simpa [hm'] using habsent m hn
  | @prepend t f a b first rest _ _ legal ht hf iht ihf =>
    obtain ⟨hdegree,hcostt,hmardt,habst⟩ := iht
    obtain ⟨hcount,hcostf,hmardf,habsf⟩ := ihf
    have hflag : t.hasParent = true := legal.2.1
    rw [hflag] at hdegree hcostt hmardt
    have rect := ht.size_marks
    have recf := hf.size_marks
    change t.size = Fintype.card first.Vertex ∧ RecordsMarks t.marks first.markAt at rect
    change f.size = Fintype.card rest.Vertex ∧ RecordsMarks f.marks rest.markAt at recf
    refine ⟨congrArg (· + 1) hcount,?_,?_,?_⟩
    · change _ = charge f.parentDegree (first.rootDegree neighbors true) +
        first.treeCost neighbors true + rest.forestCost neighbors f.parentDegree
      rw [hdegree,hcostt,hcostf]
    · intro v m hm
      change first.Vertex ⊕ rest.Vertex at v
      cases v with
      | inl v =>
        change (t.markedDegrees m).or (f.markedDegrees m) = some (first.degAt neighbors true v)
        rw [hmardt v m hm]
        rfl
      | inr v =>
        have hm' : m ∉ t.marks := fun h =>
          Finset.disjoint_left.mp legal.2.2.1 h ((recf.2.1 m).2 ⟨v,hm⟩)
        change (t.markedDegrees m).or (f.markedDegrees m) = some (rest.degAt neighbors v)
        rw [habst m hm',hmardf v m hm]
        rfl
    · intro m hm
      change m ∉ t.marks ∪ f.marks at hm
      change (t.markedDegrees m).or (f.markedDegrees m) = none
      rw [habst m (fun h => hm (Finset.mem_union_left _ h)),habsf m (fun h => hm (Finset.mem_union_right _ h))]
      rfl

end EulerSomborGrammar

/- ShapeParents -/
open SimpleGraph

namespace EulerSomborGrammar

universe u

private theorem TreeShape.depth_walk_bound {L : Type u} (t : TreeShape L)
    {v w : t.Vertex} (p : t.graph.Walk v w) : t.depth v ≤ t.depth w + p.length := by
  induction p with
  | nil => simp
  | @cons x y _ h q ih =>
    have ha : t.parent x = some y ∨ t.parent y = some x := h
    have hd : t.depth x ≤ t.depth y + 1 := by
      rcases ha with h | h
      · exact (t.depth_of_parent x y h).le
      · have h := t.depth_of_parent y x h
        omega
    simp only [Walk.length_cons]
    omega

private theorem TreeShape.depth_walk_exists {L : Type u} (t : TreeShape L) (v : t.Vertex) :
    ∃ w : t.graph.Walk v t.root, w.length = t.depth v := by
  suffices h : ∀ n v, t.depth v = n → ∃ w : t.graph.Walk v t.root, w.length = n from h _ v rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro v hn
    cases h : t.parent v with
    | none =>
      subst n
      have hv := (t.parent_none_iff v).1 h
      subst v
      exact ⟨.nil,(t.depth_zero_of_no_parent t.root h).symm⟩
    | some u =>
      have hd := t.depth_of_parent v u h
      obtain ⟨p,hp⟩ := ih (t.depth u) (by omega) u rfl
      have adj : t.graph.Adj v u := Or.inl h
      exact ⟨.cons adj p,by simp only [Walk.length_cons,hp]; omega⟩

/-- The depth computed from an ordered shape is its actual graph distance to the root. -/
theorem TreeShape.dist_root {L : Type u} (t : TreeShape L) (v : t.Vertex) :
    t.graph.dist v t.root = t.depth v := by
  obtain ⟨p,hp⟩ := t.depth_walk_exists v
  have htop := (t.parent_none_iff t.root).2 rfl
  obtain ⟨q,_,hq⟩ := (t.connected v t.root).exists_path_of_dist
  have hd := t.depth_walk_bound q
  rw [t.depth_zero_of_no_parent t.root htop,zero_add,hq] at hd
  exact le_antisymm (hp ▸ t.graph.dist_le p) hd

/-- The distance-defined graph parent and the shape parent coincide. -/
theorem TreeShape.canonical_parent {L : Type u} (t : TreeShape L) :
    EulerSomborGrammar.parent t.graph t.isTree t.root = t.parent := by
  classical
  funext v
  cases he : t.parent v with
  | none =>
    have hv := (t.parent_none_iff v).1 he
    subst v
    simp [EulerSomborGrammar.parent]
  | some w =>
    apply (parent_iff t.graph t.isTree t.root v w).2
    exact ⟨Or.inl he,by rw [t.dist_root,t.dist_root,t.depth_of_parent v w he]⟩

end EulerSomborGrammar

/- ShapeDegrees -/
open SimpleGraph
open scoped Finset

namespace EulerSomborGrammar

universe u

private theorem natCard_pred_sum {V W : Type*} (a : V → Prop) (b : W → Prop) :
    Nat.card {x : V ⊕ W // Sum.elim a b x} = Nat.card ({x // a x} ⊕ {x // b x}) := by
  apply Nat.card_congr
  exact
    { toFun := fun x => match x with
        | ⟨.inl v, h⟩ => .inl ⟨v,h⟩
        | ⟨.inr w, h⟩ => .inr ⟨w,h⟩
      invFun := fun x => match x with
        | .inl v => ⟨.inl v.val, v.property⟩
        | .inr w => ⟨.inr w.val, w.property⟩
      left_inv := by rintro ⟨v | w, _⟩ <;> rfl
      right_inv := by intro x; cases x <;> rfl }

private theorem natCard_pred_sum_add {V W : Type*} [Finite V] [Finite W]
    (a : V → Prop) (b : W → Prop) :
    Nat.card {x : V ⊕ W // Sum.elim a b x} = Nat.card {x // a x} + Nat.card {x // b x} := by
  classical
  have _ : Fintype {x // a x} := Fintype.ofFinite _
  have _ : Fintype {x // b x} := Fintype.ofFinite _
  rw [natCard_pred_sum, Nat.card_eq_fintype_card, Fintype.card_sum, ← Nat.card_eq_fintype_card,
    ← Nat.card_eq_fintype_card]

private theorem natCard_congr_pred {V : Type*} (a b : V → Prop) (eq : ∀ v, a v ↔ b v) :
    Nat.card {v // a v} = Nat.card {v // b v} :=
  Nat.card_congr (Equiv.subtypeEquivRight eq)

private theorem natCard_false (V : Type*) : Nat.card {_v : V // False} = 0 := by simp

/-- The number of first-level roots in a forest is the number of positions
    without an internal parent. -/
theorem ForestShape.rootCount_exact {L : Type u} (f : ForestShape L) :
    Nat.card {v // f.parent v = none} = f.rootCount := by
  cases f with
  | empty =>
    have _ : IsEmpty {v // (ForestShape.empty : ForestShape L).parent v = none} := ⟨fun v => nomatch v.val⟩
    simp [ForestShape.rootCount]
  | prepend t f =>
    have ih := f.rootCount_exact
    change Nat.card {v : t.Vertex ⊕ f.Vertex // (ForestShape.prepend t f).parent v = none} = f.rootCount + 1
    have h :
        Nat.card {v : t.Vertex ⊕ f.Vertex // (ForestShape.prepend t f).parent v = none} =
          Nat.card {v // t.parent v = none} + Nat.card {v // f.parent v = none} := by
      rw [show Nat.card {v : t.Vertex ⊕ f.Vertex // (ForestShape.prepend t f).parent v = none} =
          Nat.card {v : t.Vertex ⊕ f.Vertex // Sum.elim (fun v => t.parent v = none) (fun v => f.parent v = none) v} from
        natCard_congr_pred _ _ (by intro v; cases v <;> exact Option.map_eq_none_iff)]
      exact natCard_pred_sum_add _ _
    have ht : Nat.card {v // t.parent v = none} = 1 := by
      rw [natCard_congr_pred _ _ (t.parent_none_iff ·)]
      have _ : Unique {v // v = t.root} := ⟨⟨⟨t.root,rfl⟩⟩, fun v => Subtype.ext v.prop⟩
      simp
    omega

mutual
  /-- Number of child positions, computed recursively without reference to adjacency. -/
  def TreeShape.childCountAt {L : Type u} : (t : TreeShape L) → t.Vertex → ℕ
    | .node _ f, .inl _ => f.rootCount
    | .node _ f, .inr v => f.childCountAt v

  def ForestShape.childCountAt {L : Type u} : (f : ForestShape L) → f.Vertex → ℕ
    | .empty, v => nomatch v
    | .prepend t _, .inl v => t.childCountAt v
    | .prepend _ f, .inr v => f.childCountAt v
end

mutual
  theorem TreeShape.childCount_exact {L : Type u} (t : TreeShape L) (v : t.Vertex) :
      Nat.card {w // t.parent w = some v} = t.childCountAt v := by
    cases t with
    | node m f =>
      change Unit ⊕ f.Vertex at v
      cases v with
      | inl w =>
        have : w = () := Subsingleton.elim _ _
        subst w
        change Nat.card {w : Unit ⊕ f.Vertex // (TreeShape.node m f).parent w = some (.inl ())} = f.rootCount
        rw [natCard_congr_pred _ (Sum.elim (fun _ : Unit => False) (fun w => f.parent w = none)) ?_,
            natCard_pred_sum_add, natCard_false, zero_add, f.rootCount_exact]
        intro v
        cases v with
        | inl v => simp [TreeShape.parent]
        | inr v =>
          change some ((f.parent v).elim (Sum.inl ()) Sum.inr) = some (.inl ()) ↔ _
          cases hp : f.parent v <;> simp [hp]
      | inr w =>
        change Nat.card {v : Unit ⊕ f.Vertex // (TreeShape.node m f).parent v = some (.inr w)} = f.childCountAt w
        rw [natCard_congr_pred _ (Sum.elim (fun _ : Unit => False) (fun v => f.parent v = some w)) ?_,
          natCard_pred_sum_add, natCard_false, zero_add, f.childCount_exact w]
        intro v
        cases v with
        | inl v => simp [TreeShape.parent]
        | inr v =>
          change some ((f.parent v).elim (Sum.inl ()) Sum.inr) = some (.inr w) ↔ _
          cases hp : f.parent v <;> simp [hp]

  theorem ForestShape.childCount_exact {L : Type u} (f : ForestShape L) (v : f.Vertex) :
      Nat.card {w // f.parent w = some v} = f.childCountAt v := by
    cases f with
    | empty => exact nomatch v
    | prepend t f =>
      change t.Vertex ⊕ f.Vertex at v
      cases v with
      | inl w =>
        change Nat.card {v : t.Vertex ⊕ f.Vertex // (ForestShape.prepend t f).parent v = some (.inl w)}
          = t.childCountAt w
        rw [natCard_congr_pred _ (Sum.elim (fun v => t.parent v = some w) (fun _ : f.Vertex => False)) ?_,
          natCard_pred_sum_add, natCard_false, add_zero, t.childCount_exact w]
        intro v
        cases v with
        | inl v => change (t.parent v).map Sum.inl = some (.inl w) ↔ _; cases hp : t.parent v <;> simp [hp]
        | inr v => change (f.parent v).map Sum.inr = some (.inl w) ↔ _; cases f.parent v <;> simp
      | inr w =>
        change Nat.card {v : t.Vertex ⊕ f.Vertex // (ForestShape.prepend t f).parent v = some (.inr w)}
          = f.childCountAt w
        rw [natCard_congr_pred _ (Sum.elim (fun _ : t.Vertex => False) (fun v => f.parent v = some w)) ?_,
          natCard_pred_sum_add, natCard_false, zero_add, f.childCount_exact w]
        intro v
        cases v with
        | inl v => change (t.parent v).map Sum.inl = some (.inr w) ↔ _; cases t.parent v <;> simp
        | inr v => change (f.parent v).map Sum.inr = some (.inr w) ↔ _; cases hp : f.parent v <;> simp [hp]
end

mutual
  theorem TreeShape.degAt_exact {L : Type u} (neighbors : L → Finset L) (flag : Bool)
      (t : TreeShape L) (v : t.Vertex) :
      t.degAt neighbors flag v =
        t.childCountAt v + (if (t.parent v).isSome then 1 else flag.toNat) + chordDegree neighbors (t.markAt v) := by
    classical
    cases t with
    | node m f =>
      change Unit ⊕ f.Vertex at v
      cases v with
      | inl _ => rfl
      | inr v => exact f.degAt_exact neighbors v

  theorem ForestShape.degAt_exact {L : Type u} (neighbors : L → Finset L)
      (f : ForestShape L) (v : f.Vertex) :
      f.degAt neighbors v = f.childCountAt v + 1 + chordDegree neighbors (f.markAt v) := by
    classical
    cases f with
    | empty => exact nomatch v
    | prepend t f =>
      change t.Vertex ⊕ f.Vertex at v
      cases v with
      | inl v =>
        change t.degAt neighbors true v = t.childCountAt v + 1 + chordDegree neighbors (t.markAt v)
        rw [t.degAt_exact neighbors true v]
        congr 1
        cases t.parent v <;> rfl
      | inr v => exact f.degAt_exact neighbors v
end

end EulerSomborGrammar

/- RealizedDegrees -/
open SimpleGraph
open scoped Finset

namespace EulerSomborGrammar

/-- The exact finite neighbor table of a pattern on the mark labels. -/
noncomputable def labelNeighbors {L : Type*} [Fintype L] (F : Finset (Sym2 L)) (m : L) : Finset L := by
  classical
  exact Finset.univ.filter ((SimpleGraph.fromEdgeSet (F : Set (Sym2 L))).Adj m)

@[simp] theorem mem_labelNeighbors {L : Type*} [Fintype L] (F : Finset (Sym2 L)) (a b : L) :
    b ∈ labelNeighbors F a ↔ (SimpleGraph.fromEdgeSet (F : Set (Sym2 L))).Adj a b := by
  classical
  simp [labelNeighbors]

/-- The corresponding chords on realized positions. -/
def mappedChords {L V : Type*} (e : L ↪ V) (F : Finset (Sym2 L)) : Finset (Sym2 V) :=
  F.map ⟨Sym2.map e,Sym2.map.injective e.injective⟩

@[simp] theorem mappedChords_adj_iff {L V : Type*} (e : L ↪ V) (F : Finset (Sym2 L)) (a b : L) :
    (SimpleGraph.fromEdgeSet (mappedChords e F : Set (Sym2 V))).Adj (e a) (e b) ↔
      (SimpleGraph.fromEdgeSet (F : Set (Sym2 L))).Adj a b := by
  simp only [fromEdgeSet_adj]
  refine and_congr ?_ (not_congr e.injective.eq_iff)
  constructor
  · intro h
    obtain ⟨z,hz,he⟩ := Finset.mem_map.mp h
    change Sym2.map e z = Sym2.map e s(a,b) at he
    exact (Sym2.map.injective e.injective he) ▸ hz
  · intro h
    exact Finset.mem_map.mpr ⟨s(a,b),h,rfl⟩

theorem mappedChords_adj_endpoints {L V : Type*} (e : L ↪ V) (F : Finset (Sym2 L))
    {v w : V} (h : (SimpleGraph.fromEdgeSet (mappedChords e F : Set (Sym2 V))).Adj v w) :
    (∃ a, e a = v) ∧ ∃ b, e b = w := by
  obtain ⟨z,_,he⟩ := Finset.mem_map.mp h.1
  obtain ⟨a,b,rfl⟩ : ∃ a b, z = s(a,b) := Sym2.ind (fun a b => ⟨a,b,rfl⟩) z
  change s(e a,e b) = s(v,w) at he
  rcases Sym2.eq_iff.mp he with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · exact ⟨⟨a,ha⟩,⟨b,hb⟩⟩
  · exact ⟨⟨b,hb⟩,⟨a,ha⟩⟩

/-- Mapped chords preserve the exact extra degree, and vertices without a
    mark have no extra degree. -/
theorem mappedChords_degree {L V : Type*} [Fintype L]
    (e : L ↪ V) (F : Finset (Sym2 L)) (mark : V → Option L)
    (name : ∀ m, mark (e m) = some m)
    (unique : ∀ v w m, mark v = some m → mark w = some m → v = w) (v : V) :
    Nat.card ((SimpleGraph.fromEdgeSet (mappedChords e F : Set (Sym2 V))).neighborSet v) =
      chordDegree (labelNeighbors F) (mark v) := by
  classical
  let E := SimpleGraph.fromEdgeSet (mappedChords e F : Set (Sym2 V))
  change Nat.card (E.neighborSet v) = _
  cases hm : mark v with
  | none =>
    have hEmpty : IsEmpty (E.neighborSet v) := by
      constructor
      intro x
      obtain ⟨⟨m,he⟩,_⟩ := mappedChords_adj_endpoints e F x.property
      have bad := name m
      rw [he,hm] at bad
      cases bad
    have _ := hEmpty
    simp [chordDegree]
  | some m =>
    have hv : v = e m := unique v (e m) m hm (name m)
    rw [hv]
    have hmem (b : L) : E.Adj (e m) (e b) ↔ b ∈ labelNeighbors F m :=
      (mappedChords_adj_iff e F m b).trans (mem_labelNeighbors F m b).symm
    let map : {b : L // b ∈ labelNeighbors F m} → E.neighborSet (e m) :=
      fun b => ⟨e b.val,(hmem b.val).2 b.property⟩
    have bij : Function.Bijective map := by
      constructor
      · intro b c he
        exact Subtype.ext (e.injective (congrArg Subtype.val he))
      · intro b
        obtain ⟨_,⟨c,he⟩⟩ := mappedChords_adj_endpoints e F b.property
        have hb : E.Adj (e m) (e c) := he ▸ b.property
        exact ⟨⟨c,(hmem c).1 hb⟩,Subtype.ext he⟩
    rw [← Nat.card_congr (Equiv.ofBijective map bij), chordDegree]
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_of_subtype _ (fun _ => Iff.rfl)

/-- The final degree in the actual graph agrees with the optimizer's
    degree at every position. -/
theorem TreeShape.graph_degree_exact {L : Type*} [Fintype L]
    (t : TreeShape L) [DecidableEq t.Vertex] (e : L ↪ t.Vertex) (F : Finset (Sym2 L))
    (name : ∀ m, t.markAt (e m) = some m)
    (unique : ∀ v w m, t.markAt v = some m → t.markAt w = some m → v = w)
    (fresh : Disjoint t.graph.edgeSet (mappedChords e F : Set (Sym2 t.Vertex))) (v : t.Vertex) :
    Nat.card ((t.graph ⊔ SimpleGraph.fromEdgeSet (mappedChords e F : Set (Sym2 t.Vertex))).neighborSet v) =
      t.degAt (labelNeighbors F) false v := by
  have h := degree_partition t.graph t.isTree t.root v (mappedChords e F : Set (Sym2 t.Vertex)) fresh
  dsimp only at h
  rw [h, t.canonical_parent, t.childCount_exact, mappedChords_degree e F t.markAt name unique,
    t.degAt_exact]
  cases hv : t.parent v with
  | none => simp [(t.parent_none_iff v).1 hv]
  | some w =>
    have hne : v ≠ t.root := by
      intro he
      have hn := (t.parent_none_iff v).2 he
      rw [hv] at hn
      cases hn
    simp [hne]

end EulerSomborGrammar

/- OrientedScores -/
open scoped Finset

namespace EulerSomborGrammar

universe u

private noncomputable def parentCharge {V : Type*} (p : V → Option V) (degree : V → ℕ)
    (onRoot : ℕ → ℝ) (v : V) : ℝ :=
  (p v).elim (onRoot (degree v)) fun w => charge (degree w) (degree v)

mutual
  /-- Every nonroot position supplies exactly the weight of its parent edge. -/
  theorem TreeShape.parentCharges_exact {L : Type u} (neighbors : L → Finset L) (flag : Bool)
      (onRoot : ℕ → ℝ) (t : TreeShape L) :
      (∑ v : t.Vertex, parentCharge t.parent (t.degAt neighbors flag) onRoot v) =
        t.treeCost neighbors flag + onRoot (t.rootDegree neighbors flag) := by
    cases t with
    | node m f =>
      let t := TreeShape.node m f
      change (∑ v : Unit ⊕ f.Vertex, parentCharge t.parent (t.degAt neighbors flag) onRoot v) = _
      rw [Fintype.sum_sum_type]
      have left : (∑ v : Unit, parentCharge t.parent (t.degAt neighbors flag) onRoot (.inl v)) =
          onRoot (t.rootDegree neighbors flag) := by
        simp [parentCharge, t]; rfl
      have right : (∑ v : f.Vertex, parentCharge t.parent (t.degAt neighbors flag) onRoot (.inr v)) =
          ∑ v : f.Vertex, parentCharge f.parent (f.degAt neighbors) (charge (t.rootDegree neighbors flag)) v := by
        apply Finset.sum_congr rfl
        intro v _
        unfold parentCharge
        change (some ((f.parent v).elim (Sum.inl ()) Sum.inr)).elim _
          (fun w => charge (t.degAt neighbors flag w) (f.degAt neighbors v)) = _
        cases f.parent v <;> rfl
      rw [left,right,f.parentCharges_exact]
      exact add_comm _ _

  theorem ForestShape.parentCharges_exact {L : Type u} (neighbors : L → Finset L)
      (parentDegree : ℕ) (f : ForestShape L) :
      (∑ v : f.Vertex, parentCharge f.parent (f.degAt neighbors) (charge parentDegree) v) =
        f.forestCost neighbors parentDegree := by
    cases f with
    | empty =>
      change (∑ v : Empty, _) = 0
      exact Finset.sum_empty
    | prepend t f =>
      let rest := ForestShape.prepend t f
      change (∑ v : t.Vertex ⊕ f.Vertex, parentCharge rest.parent (rest.degAt neighbors) (charge parentDegree) v) = _
      rw [Fintype.sum_sum_type]
      have left : (∑ v : t.Vertex, parentCharge rest.parent (rest.degAt neighbors) (charge parentDegree) (.inl v)) =
          ∑ v : t.Vertex, parentCharge t.parent (t.degAt neighbors true) (charge parentDegree) v := by
        apply Finset.sum_congr rfl
        intro v _
        unfold parentCharge
        change ((t.parent v).map Sum.inl).elim _ _ = _
        cases t.parent v <;> rfl
      have right : (∑ v : f.Vertex, parentCharge rest.parent (rest.degAt neighbors) (charge parentDegree) (.inr v)) =
          ∑ v : f.Vertex, parentCharge f.parent (f.degAt neighbors) (charge parentDegree) v := by
        apply Finset.sum_congr rfl
        intro v _
        unfold parentCharge
        change ((f.parent v).map Sum.inr).elim _ _ = _
        cases f.parent v <;> rfl
      rw [left,right,t.parentCharges_exact,f.parentCharges_exact]
      change _ = charge parentDegree (t.rootDegree neighbors true) +
        t.treeCost neighbors true + f.forestCost neighbors parentDegree
      rw [add_comm (t.treeCost neighbors true)]
end

open SimpleGraph

private theorem charge_comm (a b : ℕ) : charge a b = charge b a := by
  unfold charge
  congr 1
  ring

/-- Exact sum over the tree-edge finset, with degrees in the completed graph. -/
theorem TreeShape.tree_edges_score {L : Type u} [Fintype L]
    (t : TreeShape L) [DecidableEq t.Vertex]
    (e : L ↪ t.Vertex) (F : Finset (Sym2 L)) (name : ∀ m, t.markAt (e m) = some m)
    (unique : ∀ v w m, t.markAt v = some m → t.markAt w = some m → v = w)
    (fresh : Disjoint t.graph.edgeSet (mappedChords e F : Set (Sym2 t.Vertex))) :
    let G := t.graph ⊔ SimpleGraph.fromEdgeSet (mappedChords e F : Set (Sym2 t.Vertex))
    letI : Fintype t.graph.edgeSet := Fintype.ofFinite _
    (∑ a ∈ t.graph.edgeFinset, edgeWeight G a) = t.treeCost (labelNeighbors F) false := by
  classical
  let G := t.graph ⊔ SimpleGraph.fromEdgeSet (mappedChords e F : Set (Sym2 t.Vertex))
  let d := t.degAt (labelNeighbors F) false
  let _ : Fintype t.graph.edgeSet := Fintype.ofFinite _
  have hd (v : t.Vertex) : Nat.card (G.neighborSet v) = d v := t.graph_degree_exact e F name unique fresh v
  rw [show t.treeCost (labelNeighbors F) false =
      ∑ v : t.Vertex, parentCharge t.parent d (fun _ => 0) v by
    simpa using (t.parentCharges_exact (labelNeighbors F) false (fun _ => 0)).symm]
  calc
    _ = ∑ a : t.graph.edgeSet, edgeWeight G a.val :=
      Finset.sum_subtype _ (fun _ => mem_edgeFinset) _
    _ = ∑ v : {v // v ≠ t.root}, parentCharge t.parent d (fun _ => 0) v.val := by
      apply Fintype.sum_equiv t.edgeEquiv.symm
      intro a
      obtain ⟨v,rfl⟩ := t.edgeEquiv.surjective a
      rw [Equiv.symm_apply_apply, t.edgeEquiv_val]
      cases he : t.parent v.val with
      | none => exact (v.property ((t.parent_none_iff v.val).1 he)).elim
      | some w =>
        change edgeWeight G s(v.val,(some w).getD t.root) = parentCharge t.parent d (fun _ => 0) v.val
        simp only [he,Option.getD_some,parentCharge,Option.elim_some,edgeWeight,Sym2.lift_mk,hd]
        exact charge_comm _ _
    _ = ∑ v : t.Vertex, parentCharge t.parent d (fun _ => 0) v := by
      rw [← Finset.sum_subtype (Finset.univ.filter fun v => v ≠ t.root) (fun v => by simp) _,
        Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro v _
      by_cases hv : v = t.root
      · rw [ite_eq_right (not_not.mpr hv)]
        simp [parentCharge,(t.parent_none_iff v).2 hv]
      · rw [ite_eq_left hv]

/-- Every admitted terminal's total charge is the exact Euler–Sombor score
    of its realized graph. -/
theorem OrderedBuild.graph_score_exact {L : Type u} [Fintype L] [DecidableEq L]
    {F : Finset (Sym2 L)} {inv : KeyInventory L} {k : TreeKey L} {z : ℝ} {t : TreeShape L}
    (h : OrderedBuild (labelNeighbors F) inv (.inl k) z (.inl t))
    [DecidableEq t.Vertex] (flag : k.hasParent = false)
    (e : L ↪ t.Vertex) (name : ∀ m, t.markAt (e m) = some m)
    (noloop : ∀ f ∈ F, ¬ f.IsDiag)
    (fresh : Disjoint t.graph.edgeSet (mappedChords e F : Set (Sym2 t.Vertex))) :
    graphScore (t.graph ⊔ SimpleGraph.fromEdgeSet (mappedChords e F : Set (Sym2 t.Vertex))) =
      k.chordCost F + z := by
  let E := SimpleGraph.fromEdgeSet (mappedChords e F : Set (Sym2 t.Vertex))
  let G := t.graph ⊔ E
  let _ : Fintype t.graph.edgeSet := Fintype.ofFinite _
  let _ : Fintype E.edgeSet := Fintype.ofFinite _
  let _ : Fintype G.edgeSet := Fintype.ofFinite _
  have hmarks := h.size_marks
  change k.size = Fintype.card t.Vertex ∧ RecordsMarks k.marks t.markAt at hmarks
  have unique := hmarks.2.2
  have hspec := h.shape_weight
  change k.finalDegree = t.rootDegree (labelNeighbors F) k.hasParent ∧
    z = t.treeCost (labelNeighbors F) k.hasParent ∧
    MarksDegrees t.markAt (t.degAt (labelNeighbors F) k.hasParent) k.marks k.markedDegrees at hspec
  rw [flag] at hspec
  have chordEdges : E.edgeFinset = mappedChords e F := by
    rw [← Finset.coe_inj,coe_edgeFinset]
    change (SimpleGraph.fromEdgeSet (mappedChords e F : Set (Sym2 t.Vertex))).edgeSet = _
    rw [edgeSet_fromEdgeSet]
    ext a
    constructor
    · intro ha
      exact ha.1
    · intro ha
      obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp ha
      refine ⟨ha,?_⟩
      exact fun he => noloop b hb ((Sym2.isDiag_map e.injective).1 he)
  have disj : Disjoint t.graph.edgeFinset (mappedChords e F) := by
    simpa only [← Finset.disjoint_coe,coe_edgeFinset] using fresh
  have split : G.edgeFinset = t.graph.edgeFinset ∪ mappedChords e F := by
    change (t.graph ⊔ E).edgeFinset = _
    rw [edgeFinset_sup,chordEdges]
  have hc : (∑ a ∈ mappedChords e F, edgeWeight G a) = k.chordCost F := by
    rw [mappedChords,Finset.sum_map]
    unfold TreeKey.chordCost
    apply Finset.sum_congr rfl
    intro a _
    refine Sym2.ind (fun x y => ?_) a
    have hedeg (m : L) : Nat.card (G.neighborSet (e m)) = (k.markedDegrees m).getD 0 := by
      rw [t.graph_degree_exact e F name unique fresh]
      have hq := hspec.2.2.1 (e m) m (name m)
      rw [hq, Option.getD_some]
    change edgeWeight G s(e x,e y) = _
    simp only [edgeWeight,Sym2.lift_mk,hedeg,charge]
  have ht : (∑ a ∈ t.graph.edgeFinset, edgeWeight G a) = z :=
    (t.tree_edges_score e F name unique fresh).trans hspec.2.1.symm
  change (∑ a ∈ G.edgeFinset, edgeWeight G a) = _
  rw [split,Finset.sum_union disj,hc,ht,add_comm]

end EulerSomborGrammar

/- ShapeDomination -/
open scoped Finset

namespace EulerSomborGrammar

open RootStatus

universe u

/-- External coverage is fixed by the selected subset of chord labels. -/
def namedExternal {L V : Type*} (neighbors : L → Finset L) (S : Finset L)
    (name : V → Option L) (v : V) : Prop :=
  ∃ m, name v = some m ∧ ∃ a ∈ S, a ∈ neighbors m

/-- Selection of a marked position agrees with the label assignment. -/
def namedSelection {L V : Type*} (S : Finset L) (name : V → Option L) (chosen : Finset V) : Prop :=
  ∀ v m, name v = some m → (v ∈ chosen ↔ m ∈ S)

noncomputable def selectorStatus {V : Type*} (p : V → Option V)
    (external : V → Prop) (S : Finset V) (v : V) : RootStatus := by
  classical
  exact if v ∈ S then selected else if coveredBy p external (S : Set V) v then covered else needsParent

private theorem selectorStatus_selected {V : Type*} (p : V → Option V) (e : V → Prop) (S : Finset V) (v : V) :
    selectorStatus p e S v = selected ↔ v ∈ S := by
  classical
  by_cases hs : v ∈ S <;> by_cases hc : coveredBy p e (S : Set V) v <;> simp [selectorStatus,hs,hc]

theorem selectorStatus_covered {V : Type*} (p : V → Option V) (e : V → Prop) (S : Finset V) (v : V) :
    selectorStatus p e S v ≠ needsParent ↔ coveredBy p e (S : Set V) v := by
  classical
  by_cases hs : v ∈ S
  · have hc : coveredBy p e (S : Set V) v := Or.inl hs
    simp [selectorStatus,hs,hc]
  · by_cases hc : coveredBy p e (S : Set V) v <;> simp [selectorStatus,hs,hc]

private theorem selectorStatus_unselected_covered {V : Type*} (p : V → Option V) (e : V → Prop)
    (S : Finset V) (v : V) :
    selectorStatus p e S v = covered ↔ v ∉ S ∧ coveredBy p e (S : Set V) v := by
  classical
  by_cases hs : v ∈ S <;> by_cases hc : coveredBy p e (S : Set V) v <;> simp [selectorStatus,hs,hc]

private theorem selectorStatus_congr {V W : Type*} (p : V → Option V) (q : W → Option W)
    (e : V → Prop) (f : W → Prop) (a : Finset V) (b : Finset W) (v : V) (w : W)
    (mem : v ∈ a ↔ w ∈ b)
    (cov : coveredBy p e (a : Set V) v ↔ coveredBy q f (b : Set W) w) :
    selectorStatus p e a v = selectorStatus q f b w := by
  classical
  unfold selectorStatus
  exact if_congr mem rfl (if_congr cov rfl rfl)

private def disjParent {V W : Type*} (p : V → Option V) (q : W → Option W) : V ⊕ W → Option (V ⊕ W) :=
  Sum.elim (fun v => (p v).map Sum.inl) (fun w => (q w).map Sum.inr)

private theorem cover_disj_left {V W : Type*} (p : V → Option V) (q : W → Option W)
    (e : V → Prop) (f : W → Prop) (a : Finset V) (b : Finset W) (v : V) :
    coveredBy (disjParent p q) (Sum.elim e f) (a.disjSum b : Set (V ⊕ W)) (.inl v) ↔
      coveredBy p e (a : Set V) v := by
  classical
  simp only [coveredBy, disjParent, Sum.elim_inl, Finset.mem_coe, Finset.inl_mem_disjSum]
  have hm : (∃ w ∈ (a.disjSum b : Set (V ⊕ W)), (p v).map Sum.inl = some w) ↔
      ∃ w ∈ (a : Set V), p v = some w := by
    constructor
    · rintro ⟨w,hw,he⟩
      obtain ⟨u,hu,rfl⟩ := Option.map_eq_some_iff.mp he
      exact ⟨u,Finset.inl_mem_disjSum.mp hw,hu⟩
    · rintro ⟨w,hw,he⟩
      exact ⟨.inl w,Finset.inl_mem_disjSum.mpr hw,by rw [he]; rfl⟩
  have hc : (∃ w ∈ (a.disjSum b : Set (V ⊕ W)),
      Sum.elim (fun u => (p u).map Sum.inl) (fun u => (q u).map Sum.inr) w = some (.inl v)) ↔
      ∃ w ∈ (a : Set V), p w = some v := by
    constructor
    · rintro ⟨w|w,hw,hq⟩
      · obtain ⟨u,hu,he⟩ := Option.map_eq_some_iff.mp hq
        exact ⟨w,Finset.inl_mem_disjSum.mp hw,by simpa only [Sum.inl.inj he] using hu⟩
      · obtain ⟨u,_,bad⟩ := Option.map_eq_some_iff.mp hq
        cases bad
    · rintro ⟨w,hw,hp⟩
      exact ⟨.inl w,Finset.inl_mem_disjSum.mpr hw,by simp [hp]⟩
  simpa only [Finset.mem_coe] using or_congr Iff.rfl (or_congr Iff.rfl (or_congr hm hc))

private theorem cover_disj_right {V W : Type*} (p : V → Option V) (q : W → Option W)
    (e : V → Prop) (f : W → Prop) (a : Finset V) (b : Finset W) (v : W) :
    coveredBy (disjParent p q) (Sum.elim e f) (a.disjSum b : Set (V ⊕ W)) (.inr v) ↔
      coveredBy q f (b : Set W) v := by
  classical
  simp only [coveredBy, disjParent, Sum.elim_inr, Finset.mem_coe, Finset.inr_mem_disjSum]
  have hm : (∃ w ∈ (a.disjSum b : Set (V ⊕ W)), (q v).map Sum.inr = some w) ↔
      ∃ w ∈ (b : Set W), q v = some w := by
    constructor
    · rintro ⟨w,hw,he⟩
      obtain ⟨u,hu,rfl⟩ := Option.map_eq_some_iff.mp he
      exact ⟨u,Finset.inr_mem_disjSum.mp hw,hu⟩
    · rintro ⟨w,hw,he⟩
      exact ⟨.inr w,Finset.inr_mem_disjSum.mpr hw,by rw [he]; rfl⟩
  have hc : (∃ w ∈ (a.disjSum b : Set (V ⊕ W)),
      Sum.elim (fun u => (p u).map Sum.inl) (fun u => (q u).map Sum.inr) w = some (.inr v)) ↔
      ∃ w ∈ (b : Set W), q w = some v := by
    constructor
    · rintro ⟨w|w,hw,hq⟩
      · obtain ⟨u,_,bad⟩ := Option.map_eq_some_iff.mp hq
        cases bad
      · obtain ⟨u,hu,he⟩ := Option.map_eq_some_iff.mp hq
        exact ⟨w,Finset.inr_mem_disjSum.mp hw,by simpa only [Sum.inr.inj he] using hu⟩
    · rintro ⟨w,hw,hp⟩
      exact ⟨.inr w,Finset.inr_mem_disjSum.mpr hw,by simp [hp]⟩
  simpa only [Finset.mem_coe] using or_congr Iff.rfl (or_congr Iff.rfl (or_congr hm hc))

private theorem namedSelection_sum {L V W : Type*} (S : Finset L) (m : V → Option L) (n : W → Option L)
    (a : Finset V) (b : Finset W) :
    namedSelection S (Sum.elim m n) (a.disjSum b) ↔ namedSelection S m a ∧ namedSelection S n b := by
  constructor
  · intro h
    exact ⟨fun v l hl => (Finset.inl_mem_disjSum.symm.trans (h (.inl v) l hl)),
      fun v l hl => (Finset.inr_mem_disjSum.symm.trans (h (.inr v) l hl))⟩
  · rintro ⟨hl,hr⟩ (v|v) l h
    · exact Finset.inl_mem_disjSum.trans (hl v l h)
    · exact Finset.inr_mem_disjSum.trans (hr v l h)

/-- Exact costs of actual selectors on the vertices of one ordered subtree. -/
def TreeShape.selectorOptions {L : Type u} (t : TreeShape L)
    (neighbors : L → Finset L) (S : Finset L) : Options := fun status =>
  {n | ∃ A : Finset t.Vertex, #A = n ∧ namedSelection S t.markAt A ∧
    (∀ v, v ≠ t.root → coveredBy t.parent (namedExternal neighbors S t.markAt) (A : Set t.Vertex) v) ∧
    selectorStatus t.parent (namedExternal neighbors S t.markAt) A t.root = status}

def ForestShape.selectorList {L : Type u} (f : ForestShape L)
    (neighbors : L → Finset L) (S : Finset L) : List Options :=
  match f with
  | .empty => []
  | .prepend t f => t.selectorOptions neighbors S :: f.selectorList neighbors S

private def ForestShape.selectorRules {L : Type u} (f : ForestShape L) (neighbors : L → Finset L)
    (S : Finset L) (allow : RootStatus → Prop) (A : Finset f.Vertex) : Prop :=
  let ext := namedExternal neighbors S f.markAt
  namedSelection S f.markAt A ∧
  (∀ v, f.parent v ≠ none → coveredBy f.parent ext (A : Set f.Vertex) v) ∧
  ∀ v, f.parent v = none → allow (selectorStatus f.parent ext A v)

private def ForestShape.selectedRoot {L : Type u} (f : ForestShape L) (A : Finset f.Vertex) : Prop :=
  ∃ v ∈ A, f.parent v = none

private theorem ForestShape.prepend_rules {L : Type u} (t : TreeShape L) (f : ForestShape L)
    (neighbors : L → Finset L) (S : Finset L) (allow : RootStatus → Prop)
    (a : Finset t.Vertex) (b : Finset f.Vertex) :
    (ForestShape.prepend t f).selectorRules neighbors S allow (a.disjSum b) ↔
      namedSelection S t.markAt a ∧
      (∀ v, v ≠ t.root → coveredBy t.parent (namedExternal neighbors S t.markAt) (a : Set t.Vertex) v) ∧
      allow (selectorStatus t.parent (namedExternal neighbors S t.markAt) a t.root) ∧
      f.selectorRules neighbors S allow b := by
  classical
  let T := ForestShape.prepend t f
  let extT := namedExternal neighbors S t.markAt
  let extF := namedExternal neighbors S f.markAt
  have ep : T.parent = disjParent t.parent f.parent := by funext v; cases v <;> rfl
  have em : T.markAt = Sum.elim t.markAt f.markAt := by funext v; cases v <;> rfl
  have ee : namedExternal neighbors S T.markAt = Sum.elim extT extF := by
    funext v
    cases v <;> rfl
  have leftCov (v : t.Vertex) :
      coveredBy T.parent (namedExternal neighbors S T.markAt) (a.disjSum b : Set T.Vertex) (.inl v) ↔
        coveredBy t.parent extT (a : Set t.Vertex) v := by
    rw [ep,ee]
    exact cover_disj_left t.parent f.parent extT extF a b v
  have rightCov (v : f.Vertex) :
      coveredBy T.parent (namedExternal neighbors S T.markAt) (a.disjSum b : Set T.Vertex) (.inr v) ↔
        coveredBy f.parent extF (b : Set f.Vertex) v := by
    rw [ep,ee]
    exact cover_disj_right t.parent f.parent extT extF a b v
  have leftStatus (v : t.Vertex) :
      selectorStatus T.parent (namedExternal neighbors S T.markAt) (a.disjSum b) (.inl v) =
        selectorStatus t.parent extT a v := by
    have hm : (Sum.inl v : T.Vertex) ∈ a.disjSum b ↔ v ∈ a := Finset.inl_mem_disjSum
    exact selectorStatus_congr _ _ _ _ _ _ _ _ hm (leftCov v)
  have rightStatus (v : f.Vertex) :
      selectorStatus T.parent (namedExternal neighbors S T.markAt) (a.disjSum b) (.inr v) =
        selectorStatus f.parent extF b v := by
    have hm : (Sum.inr v : T.Vertex) ∈ a.disjSum b ↔ v ∈ b := Finset.inr_mem_disjSum
    exact selectorStatus_congr _ _ _ _ _ _ _ _ hm (rightCov v)
  have leftParent v : T.parent (.inl v) = none ↔ v = t.root :=
    Option.map_eq_none_iff.trans (t.parent_none_iff v)
  have rightParent v : T.parent (.inr v) = none ↔ f.parent v = none := Option.map_eq_none_iff
  change T.selectorRules neighbors S allow _ ↔ _
  unfold selectorRules
  constructor
  · rintro ⟨hm,hp,hr⟩
    have hm' := (namedSelection_sum S t.markAt f.markAt a b).1 (em ▸ hm)
    refine ⟨hm'.1,fun v hn => (leftCov v).1 (hp (.inl v) (fun he => hn ((leftParent v).1 he))),?_,hm'.2,?_,?_⟩
    · rw [← leftStatus t.root]
      exact hr (.inl t.root) ((leftParent t.root).2 rfl)
    · exact fun v hi => (rightCov v).1 (hp (.inr v) (fun h => hi ((rightParent v).1 h)))
    · intro v hv
      rw [← rightStatus v]
      exact hr (.inr v) ((rightParent v).2 hv)
  · rintro ⟨hm,hi,hr,hm',hi',hr'⟩
    refine ⟨em.symm ▸ (namedSelection_sum S t.markAt f.markAt a b).2 ⟨hm,hm'⟩,?_,?_⟩
    · rintro (v|v) hv
      · exact (leftCov v).2 (hi v (fun he => hv ((leftParent v).2 he)))
      · exact (rightCov v).2 (hi' v (fun he => hv ((rightParent v).2 he)))
    · rintro (v|v) hv
      · have he := (leftParent v).1 hv
        subst v
        rwa [leftStatus]
      · rw [rightStatus]
        exact hr' v ((rightParent v).1 hv)

private theorem ForestShape.prepend_selectedRoot {L : Type u} (t : TreeShape L) (f : ForestShape L)
    (a : Finset t.Vertex) (b : Finset f.Vertex) :
    (ForestShape.prepend t f).selectedRoot (a.disjSum b) ↔ t.root ∈ a ∨ f.selectedRoot b := by
  constructor
  · rintro ⟨v|v,hm,hp⟩
    · have he := (t.parent_none_iff v).1 (Option.map_eq_none_iff.mp hp)
      exact Or.inl (he ▸ Finset.inl_mem_disjSum.mp hm)
    · exact Or.inr ⟨v,Finset.inr_mem_disjSum.mp hm,Option.map_eq_none_iff.mp hp⟩
  · rintro (ha | ⟨v,hb,hp⟩)
    · exact ⟨.inl t.root,Finset.inl_mem_disjSum.mpr ha,Option.map_eq_none_iff.mpr ((t.parent_none_iff t.root).2 rfl)⟩
    · exact ⟨.inr v,Finset.inr_mem_disjSum.mpr hb,Option.map_eq_none_iff.mpr hp⟩

/-- The abstract forest list is exact on a single selector over the realized
    positions of the forest. -/
private theorem ForestShape.witness_iff {L : Type u} (f : ForestShape L) (neighbors : L → Finset L)
    (S : Finset L) (allow : RootStatus → Prop) (flag : Prop) (n : ℕ) :
    (∃ ss, ForestWitness allow (f.selectorList neighbors S) ss n ∧ (flag → selected ∈ ss)) ↔
      ∃ A : Finset f.Vertex, #A = n ∧ f.selectorRules neighbors S allow A ∧ (flag → f.selectedRoot A) := by
  classical
  cases f with
  | empty =>
    constructor
    · rintro ⟨ss,hw,hflag⟩
      cases hw
      have hf : ¬flag := fun hh => List.not_mem_nil (hflag hh)
      refine ⟨∅,rfl,⟨?_,?_,?_⟩,fun hh => (hf hh).elim⟩ <;>
        intro v <;> exact nomatch v
    · rintro ⟨A,hn,_,hf⟩
      have hEmpty : A = ∅ := by ext v; exact nomatch v
      subst A
      have hzero : n = 0 := hn.symm
      subst n
      refine ⟨[],.nil,?_⟩
      intro h
      obtain ⟨v,_,_⟩ := hf h
      exact nomatch v
  | prepend t f =>
    let T := ForestShape.prepend t f
    let extT := namedExternal neighbors S t.markAt
    show (∃ ss, ForestWitness allow (t.selectorOptions neighbors S :: f.selectorList neighbors S) ss n ∧
      (flag → selected ∈ ss)) ↔ _
    constructor
    · rintro ⟨ss,hw,hflag⟩
      cases hw with
      | @cons _ _ status ss x y hall hx hy =>
        obtain ⟨a,rfl,hm,hi,hs⟩ := hx
        have hyflag : (flag ∧ status ≠ selected) → selected ∈ ss := by
          rintro ⟨hF,hn⟩
          exact (List.mem_cons.mp (hflag hF)).resolve_left (fun h => hn h.symm)
        obtain ⟨b,rfl,hb,hsel⟩ := (f.witness_iff neighbors S allow (flag ∧ status ≠ selected) y).mp ⟨ss,hy,hyflag⟩
        refine ⟨a.disjSum b,Finset.card_disjSum a b,(ForestShape.prepend_rules t f neighbors S allow a b).2 ?_,?_⟩
        · exact ⟨hm,hi,hs.symm ▸ hall,hb⟩
        · intro hF
          apply (ForestShape.prepend_selectedRoot t f a b).2
          by_cases hS : status = selected
          · exact Or.inl ((selectorStatus_selected t.parent extT a t.root).1 (hs.trans hS))
          · exact Or.inr (hsel ⟨hF,hS⟩)
    · rintro ⟨A,rfl,hA,hflag⟩
      let a := A.toLeft
      let b := A.toRight
      have he : a.disjSum b = A := Finset.toLeft_disjSum_toRight
      rw [← he] at hA hflag
      obtain ⟨hm,hi,hallow,hr⟩ := (ForestShape.prepend_rules t f neighbors S allow a b).1 hA
      let status := selectorStatus t.parent extT a t.root
      have hrest : (flag ∧ status ≠ selected) → f.selectedRoot b := by
        rintro ⟨hF,hne⟩
        exact ((ForestShape.prepend_selectedRoot t f a b).1 (hflag hF)).resolve_left fun ha =>
          hne ((selectorStatus_selected t.parent extT a t.root).2 ha)
      obtain ⟨ss,hw,hs⟩ := (f.witness_iff neighbors S allow (flag ∧ status ≠ selected) (#b)).mpr
        ⟨b,rfl,hr,hrest⟩
      have hcost : #a ∈ t.selectorOptions neighbors S status := ⟨a,rfl,hm,hi,rfl⟩
      rw [← he,Finset.card_disjSum]
      refine ⟨status :: ss,.cons hallow hcost hw,?_⟩
      intro hF
      by_cases hS : status = selected
      · exact List.mem_cons.mpr (Or.inl hS.symm)
      · exact List.mem_cons.mpr (Or.inr (hs ⟨hF,hS⟩))

private theorem TreeShape.attach_cover_child {L : Type u} (m : Option L) (f : ForestShape L)
    (neighbors : L → Finset L) (S : Finset L) (a : Finset Unit) (b : Finset f.Vertex) (v : f.Vertex) :
    coveredBy (TreeShape.node m f).parent (namedExternal neighbors S (TreeShape.node m f).markAt)
        (a.disjSum b : Set (Unit ⊕ f.Vertex)) (.inr v) ↔
      coveredBy f.parent (namedExternal neighbors S f.markAt) (b : Set f.Vertex) v ∨
        (f.parent v = none ∧ () ∈ a) := by
  let t := TreeShape.node m f
  have parentEq (w : Unit ⊕ f.Vertex) :
      t.parent (.inr v) = some w ↔
      (f.parent v = none ∧ w = .inl ()) ∨ ∃ u, f.parent v = some u ∧ w = .inr u := by
    change some ((f.parent v).elim (Sum.inl ()) Sum.inr) = some w ↔ _
    cases f.parent v <;> simp [eq_comm]
  have hp : (∃ w ∈ (a.disjSum b : Set (Unit ⊕ f.Vertex)), t.parent (.inr v) = some w) ↔
      (∃ w ∈ (b : Set f.Vertex), f.parent v = some w) ∨ (f.parent v = none ∧ () ∈ a) := by
    constructor
    · rintro ⟨w,hm,hq⟩
      rcases (parentEq w).1 hq with ⟨h,rfl⟩ | ⟨u,h,rfl⟩
      · exact Or.inr ⟨h,Finset.inl_mem_disjSum.mp hm⟩
      · exact Or.inl ⟨u,Finset.inr_mem_disjSum.mp hm,h⟩
    · rintro (⟨u,hm,hq⟩ | ⟨hq,hm⟩)
      · exact ⟨.inr u,Finset.inr_mem_disjSum.mpr hm,(parentEq _).2 (Or.inr ⟨u,hq,rfl⟩)⟩
      · exact ⟨.inl (),Finset.inl_mem_disjSum.mpr hm,(parentEq _).2 (Or.inl ⟨hq,rfl⟩)⟩
  have hc : (∃ w ∈ (a.disjSum b : Set (Unit ⊕ f.Vertex)), t.parent w = some (.inr v)) ↔
      ∃ w ∈ (b : Set f.Vertex), f.parent w = some v := by
    constructor
    · rintro ⟨w|w,hm,hq⟩
      · cases hq
      · refine ⟨w,Finset.inr_mem_disjSum.mp hm,?_⟩
        change some ((f.parent w).elim (Sum.inl ()) Sum.inr) = some (Sum.inr v) at hq
        cases he : f.parent w <;> simp [he] at hq ⊢
        exact hq
    · rintro ⟨w,hm,hq⟩
      refine ⟨.inr w,Finset.inr_mem_disjSum.mpr hm,?_⟩
      change some ((f.parent w).elim (Sum.inl ()) Sum.inr) = some (Sum.inr v)
      rw [hq]
      rfl
  constructor
  · intro h
    rcases h with hm | he | hp' | hc'
    · exact Or.inl (Or.inl (Finset.inr_mem_disjSum.mp hm))
    · exact Or.inl (Or.inr (Or.inl he))
    · exact (hp.1 hp').imp_left (fun h => Or.inr (Or.inr (Or.inl h)))
    · exact Or.inl (Or.inr (Or.inr (Or.inr (hc.1 hc'))))
  · intro h
    rcases h with h | h
    · rcases h with hm | he | hp' | hc'
      · exact Or.inl (Finset.inr_mem_disjSum.mpr hm)
      · exact Or.inr (Or.inl he)
      · exact Or.inr (Or.inr (Or.inl (hp.2 (Or.inl hp'))))
      · exact Or.inr (Or.inr (Or.inr (hc.2 hc')))
    · exact Or.inr (Or.inr (Or.inl (hp.2 (Or.inr h))))

private theorem TreeShape.attach_cover_root {L : Type u} (m : Option L) (f : ForestShape L)
    (neighbors : L → Finset L) (S : Finset L) (a : Finset Unit) (b : Finset f.Vertex) :
    coveredBy (TreeShape.node m f).parent (namedExternal neighbors S (TreeShape.node m f).markAt)
        (a.disjSum b : Set (Unit ⊕ f.Vertex)) (TreeShape.node m f).root ↔
      () ∈ a ∨ (∃ k, m = some k ∧ ∃ j ∈ S, j ∈ neighbors k) ∨ f.selectedRoot b := by
  let t := TreeShape.node m f
  have hc : (∃ w ∈ (a.disjSum b : Set (Unit ⊕ f.Vertex)), t.parent w = some (.inl ())) ↔
      f.selectedRoot b := by
    constructor
    · rintro ⟨w|w,hm,hp⟩
      · cases hp
      · refine ⟨w,Finset.inr_mem_disjSum.mp hm,?_⟩
        change some ((f.parent w).elim (Sum.inl ()) Sum.inr) = some (Sum.inl ()) at hp
        cases he : f.parent w <;> simp [he] at hp ⊢
    · rintro ⟨w,hm,hp⟩
      refine ⟨.inr w,Finset.inr_mem_disjSum.mpr hm,?_⟩
      change some ((f.parent w).elim (Sum.inl ()) Sum.inr) = some (Sum.inl ())
      rw [hp]
      rfl
  constructor
  · intro h
    rcases h with hm | he | ⟨w,hw,hp⟩ | hc'
    · exact Or.inl (Finset.inl_mem_disjSum.mp hm)
    · exact Or.inr (Or.inl he)
    · cases hp
    · exact Or.inr (Or.inr (hc.1 hc'))
  · rintro (hm | he | hc')
    · exact Or.inl (Finset.inl_mem_disjSum.mpr hm)
    · exact Or.inr (Or.inl he)
    · exact Or.inr (Or.inr (Or.inr (hc.2 hc')))

private theorem selectorStatus_pending {V : Type*} (p : V → Option V) (e : V → Prop)
    (S : Finset V) (v : V) :
    selectorStatus p e S v = needsParent ↔ ¬coveredBy p e (S : Set V) v := by
  classical
  simpa only [not_not] using not_congr (selectorStatus_covered p e S v)

private theorem rootNamed {L : Type u} (m : Option L) (f : ForestShape L) (S : Finset L)
    (a : Finset Unit) (b : Finset f.Vertex) :
    namedSelection S (TreeShape.node m f).markAt (a.disjSum b) ↔
      (∀ j, m = some j → (() ∈ a ↔ j ∈ S)) ∧ namedSelection S f.markAt b := by
  have h : (TreeShape.node m f).markAt = Sum.elim (fun _ : Unit => m) f.markAt := by funext v; cases v <;> rfl
  rw [h,namedSelection_sum]
  constructor
  · rintro ⟨ha,hb⟩
    exact ⟨fun j hj => ha () j hj,hb⟩
  · rintro ⟨ha,hb⟩
    exact ⟨fun v j hj => (Subsingleton.elim () v) ▸ ha j hj,hb⟩

private theorem unit_card (a : Finset Unit) : #a = if () ∈ a then 1 else 0 := by
  classical
  by_cases h : () ∈ a
  · have he : a = {()} := by ext v; have hv : v = () := Subsingleton.elim _ _; simp [hv,h]
    simp [he]
  · have he : a = ∅ := by ext v; have hv : v = () := Subsingleton.elim _ _; simp [hv,h]
    simp [he]

private def childAllowed (parentStatus childStatus : RootStatus) : Prop :=
  (childStatus ≠ needsParent ∨ parentStatus = selected) ∧
    (parentStatus = needsParent → childStatus ≠ selected)

private theorem childAllowed_selected : childAllowed selected = fun _ => True := by
  funext s
  cases s <;> simp [childAllowed]

private theorem childAllowed_covered : childAllowed covered = (· ≠ needsParent) := by
  funext s
  simp [childAllowed]

private theorem childAllowed_pending : childAllowed needsParent = (· = covered) := by
  funext s
  cases s <;> simp [childAllowed]

set_option maxHeartbeats 1000000 in
private theorem TreeShape.attachOptions {L : Type u} (m : Option L) (f : ForestShape L)
    (neighbors : L → Finset L) (S : Finset L) (s : RootStatus) (n : ℕ) :
    n ∈ (TreeShape.node m f).selectorOptions neighbors S s ↔
      ∃ b : Finset f.Vertex,
        n = (if s = selected then 1 else 0) + #b ∧
        (∀ j, m = some j → (s = selected ↔ j ∈ S)) ∧
        f.selectorRules neighbors S (childAllowed s) b ∧
        (s = needsParent → ¬ForestKey.rootExternal neighbors S m) ∧
        (s = covered → ¬ForestKey.rootExternal neighbors S m → f.selectedRoot b) := by
  classical
  let t := TreeShape.node m f
  let et := namedExternal neighbors S t.markAt
  let ef := namedExternal neighbors S f.markAt
  have internal (a : Finset Unit) (b : Finset f.Vertex) :
      (∀ v, v ≠ t.root → coveredBy t.parent et (a.disjSum b : Set t.Vertex) v) ↔
      (∀ v, coveredBy f.parent ef (b : Set f.Vertex) v ∨ (f.parent v = none ∧ () ∈ a)) := by
    constructor
    · intro h v
      exact (TreeShape.attach_cover_child m f neighbors S a b v).1 (h (.inr v) (by intro he; cases he))
    · rintro h (v|v) hn
      · exact (hn (congrArg Sum.inl (Subsingleton.elim v ()))).elim
      · exact (TreeShape.attach_cover_child m f neighbors S a b v).2 (h v)
  have top (a : Finset Unit) (b : Finset f.Vertex) :
      coveredBy t.parent et (a.disjSum b : Set t.Vertex) t.root ↔
        () ∈ a ∨ ForestKey.rootExternal neighbors S m ∨ f.selectedRoot b :=
    TreeShape.attach_cover_root m f neighbors S a b
  have rootChosen (a : Finset Unit) (b : Finset f.Vertex) :
      selectorStatus t.parent et (a.disjSum b) t.root = selected ↔ () ∈ a :=
    (selectorStatus_selected _ _ _ _).trans Finset.inl_mem_disjSum
  constructor
  · rintro ⟨A,rfl,hm,hi,hs⟩
    let a := A.toLeft
    let b := A.toRight
    have he : a.disjSum b = A := Finset.toLeft_disjSum_toRight
    rw [← he] at hm hi hs
    obtain ⟨hmr,hmf⟩ := (rootNamed m f S a b).1 hm
    have hsel : s = selected ↔ () ∈ a := hs ▸ rootChosen a b
    have hwhole := (internal a b).1 hi
    refine ⟨b,?_,fun j hj => hsel.trans (hmr j hj), ⟨hmf,?_,?_⟩,?_,?_⟩
    · rw [← he,Finset.card_disjSum,unit_card,if_congr hsel rfl rfl]
    · intro v hv
      exact (hwhole v).resolve_right (fun h => hv h.1)
    · intro v hv
      refine ⟨(hwhole v).imp (selectorStatus_covered _ _ _ _).2 (fun h => hsel.2 h.2),?_⟩
      intro hs' hv'
      have hs'' : selectorStatus t.parent et (a.disjSum b) t.root = needsParent := hs.trans hs'
      have bad := (selectorStatus_pending _ _ _ _).1 hs''
      exact bad ((top a b).2 (Or.inr (Or.inr ⟨v,(selectorStatus_selected _ _ _ _).1 hv',hv⟩)))
    · intro hs' hext
      exact (selectorStatus_pending _ _ _ _).1 (hs.trans hs') ((top a b).2 (Or.inr (Or.inl hext)))
    · intro hs' hno
      have hst := (selectorStatus_unselected_covered _ _ _ _).1 (hs.trans hs')
      exact ((top a b).1 hst.2).resolve_left (fun ha => hst.1 (Finset.inl_mem_disjSum.mpr ha)) |>.resolve_left hno
  · rintro ⟨b,rfl,hm,⟨hmf,hi,hf⟩,hn,hs⟩
    let a : Finset Unit := if s = selected then {()} else ∅
    have hsel : s = selected ↔ () ∈ a := by
      by_cases h : s = selected <;> simp [a,h]
    refine ⟨a.disjSum b,?_,(rootNamed m f S a b).2 ⟨fun j hj => hsel.symm.trans (hm j hj),hmf⟩,?_,?_⟩
    · rw [Finset.card_disjSum,unit_card,if_congr hsel rfl rfl]
    · apply (internal a b).2
      intro v
      by_cases h : f.parent v = none
      · exact (hf v h).1.imp (selectorStatus_covered _ _ _ _).1 (fun hv => ⟨h,hsel.1 hv⟩)
      · exact Or.inl (hi v h)
    · cases s with
      | selected => exact (rootChosen a b).2 (hsel.1 rfl)
      | covered =>
        apply (selectorStatus_unselected_covered _ _ _ _).2
        refine ⟨?_, (top a b).2 ?_⟩
        · intro h
          have bad := hsel.2 (Finset.inl_mem_disjSum.mp h)
          cases bad
        · by_cases he : ForestKey.rootExternal neighbors S m
          · exact Or.inr (Or.inl he)
          · exact Or.inr (Or.inr (hs rfl he))
      | needsParent =>
        apply (selectorStatus_pending _ _ _ _).2
        intro hc
        rcases (top a b).1 hc with ha | he | ⟨v,hv,hvp⟩
        · have bad := hsel.2 ha; cases bad
        · exact hn rfl he
        · exact (hf v hvp).2 rfl ((selectorStatus_selected _ _ _ _).2 hv)

theorem ForestShape.totals_exact {L : Type u} (f : ForestShape L) (neighbors : L → Finset L)
    (S : Finset L) (allow : RootStatus → Prop) (cost : ℕ) :
    cost ∈ totals allow (f.selectorList neighbors S) ↔
      ∃ b : Finset f.Vertex, cost = #b ∧ f.selectorRules neighbors S allow b := by
  simpa [totals,eq_comm] using f.witness_iff neighbors S allow False cost

theorem ForestShape.some_exact {L : Type u} (f : ForestShape L) (neighbors : L → Finset L)
    (S : Finset L) (cost : ℕ) :
    cost ∈ someSelected (f.selectorList neighbors S) ↔
      ∃ b : Finset f.Vertex, cost = #b ∧ f.selectorRules neighbors S (· ≠ needsParent) b ∧ f.selectedRoot b := by
  simpa [someSelected,eq_comm,and_comm] using f.witness_iff neighbors S (· ≠ needsParent) True cost

/-- The three numerical states describe exactly the real selectors of an
    ordered tree, with frozen selection of the chord endpoints. -/
theorem TreeShape.selectorOptions_eq_rootTotals {L : Type u} (m : Option L) (f : ForestShape L)
    (neighbors : L → Finset L) (S : Finset L) :
    (TreeShape.node m f).selectorOptions neighbors S =
      rootTotals (ForestKey.rootSelectedAllowed m S) (ForestKey.rootAbsentAllowed m S)
        (ForestKey.rootExternallyCovered neighbors S m) (f.selectorList neighbors S) := by
  classical
  funext s
  ext n
  rw [TreeShape.attachOptions]
  have sel : n ∈ joinCosts {1} (totals (fun _ => True) (f.selectorList neighbors S)) ↔
      ∃ b : Finset f.Vertex, n = 1 + #b ∧ f.selectorRules neighbors S (fun _ => True) b := by
    constructor
    · rintro ⟨x,hx,y,hy,hn⟩
      have hx' : x = 1 := hx
      obtain ⟨b,hb,hm⟩ := (f.totals_exact neighbors S (fun _ => True) y).1 hy
      exact ⟨b,by rw [hn,hx',hb],hm⟩
    · rintro ⟨b,hn,hb⟩
      exact ⟨1,rfl,#b,(f.totals_exact neighbors S _ _).2 ⟨b,rfl,hb⟩,hn⟩
  cases s with
  | selected =>
    cases m with
    | none => simp [rootTotals,ForestKey.rootSelectedAllowed,childAllowed_selected,sel]
    | some m =>
      by_cases hm : m ∈ S <;> simp [rootTotals,ForestKey.rootSelectedAllowed,childAllowed_selected,sel,hm]
  | covered =>
    by_cases he : ForestKey.rootExternal neighbors S m
    · cases m with
      | none => simp [rootTotals,ForestKey.rootAbsentAllowed,ForestKey.rootExternallyCovered,childAllowed_covered,he,f.totals_exact]
      | some m =>
        by_cases hm : m ∈ S <;> simp [rootTotals,ForestKey.rootAbsentAllowed,ForestKey.rootExternallyCovered,childAllowed_covered,he,hm,f.totals_exact]
    · cases m with
      | none => simp [rootTotals,ForestKey.rootAbsentAllowed,ForestKey.rootExternallyCovered,childAllowed_covered,he,f.some_exact]
      | some m =>
        by_cases hm : m ∈ S <;> simp [rootTotals,ForestKey.rootAbsentAllowed,ForestKey.rootExternallyCovered,childAllowed_covered,he,hm,f.some_exact]
  | needsParent =>
    by_cases he : ForestKey.rootExternal neighbors S m
    · simp [rootTotals,ForestKey.rootAbsentAllowed,ForestKey.rootExternallyCovered,he]
    · cases m with
      | none => simp [rootTotals,ForestKey.rootAbsentAllowed,ForestKey.rootExternallyCovered,childAllowed_pending,he,f.totals_exact]
      | some m =>
        by_cases hm : m ∈ S <;> simp [rootTotals,ForestKey.rootAbsentAllowed,ForestKey.rootExternallyCovered,childAllowed_pending,he,hm,f.totals_exact]

def BuildSelectorSpec {L : Type u} (neighbors : L → Finset L) (S : Finset L)
    (k : BuildKey L) (shape : TreeShape L ⊕ ForestShape L) : Prop :=
  match k, shape with
  | .inl t, .inl s => ∀ status, EncodesLeast (t.domination S status) (s.selectorOptions neighbors S status)
  | .inr f, .inr s => ∃ opts, Paired opts (s.selectorList neighbors S) ∧ f.domination S = foldCosts opts
  | _, _ => False

/-- Every admitted state encodes the exact minimum size of a selector for
    each actual boundary status on the realized positions. -/
theorem OrderedBuild.selector_exact {L : Type u} [DecidableEq L] {neighbors : L → Finset L}
    {inv : KeyInventory L} {k : BuildKey L} {z : ℝ} {shape : TreeShape L ⊕ ForestShape L}
    (h : OrderedBuild neighbors inv k z shape) (S : Finset L) :
    BuildSelectorSpec neighbors S k shape := by
  classical
  induction h with
  | empty mark degree => exact ⟨[],.nil,rfl⟩
  | @attach f flag _ children _ _ _ ih =>
    obtain ⟨opts,hPair,hcost⟩ := ih
    intro status
    rw [TreeShape.selectorOptions_eq_rootTotals]
    change EncodesLeast ((f.domination S).attachRoot _ _ _ status) _
    rw [hcost]
    exact rootLeast_exact _ _ _ hPair status
  | @prepend t f _ _ first rest _ _ _ _ _ ihTree ihForest =>
    obtain ⟨opts,hPair,hcost⟩ := ihForest
    refine ⟨t.domination S :: opts,.cons ihTree hPair,?_⟩
    change (f.domination S).prepend (t.domination S) = (foldCosts opts).prepend (t.domination S)
    rw [hcost]

end EulerSomborGrammar

/- RealizedDomination -/
open SimpleGraph
open scoped Finset

namespace EulerSomborGrammar

open RootStatus

private theorem namedExternal_exact {L V : Type*} [Fintype L] (F : Finset (Sym2 L)) (e : L ↪ V)
    (mark : V → Option L) (name : ∀ a, mark (e a) = some a)
    (unique : ∀ v w a, mark v = some a → mark w = some a → v = w)
    (S : Finset L) (A : Finset V) (good : namedSelection S mark A) (v : V) :
    namedExternal (labelNeighbors F) S mark v ↔
      ∃ w ∈ A, (SimpleGraph.fromEdgeSet (mappedChords e F : Set (Sym2 V))).Adj v w := by
  constructor
  · rintro ⟨m,hm,a,ha,h⟩
    have hv : v = e m := unique v (e m) m hm (name m)
    exact ⟨e a,(good (e a) a (name a)).2 ha, hv ▸ (mappedChords_adj_iff e F m a).2 ((mem_labelNeighbors F m a).1 h)⟩
  · rintro ⟨w,hw,h⟩
    obtain ⟨⟨m,rfl⟩,⟨a,rfl⟩⟩ := mappedChords_adj_endpoints e F h
    exact ⟨m,name m,a,(good (e a) a (name a)).1 hw,(mem_labelNeighbors F m a).2 ((mappedChords_adj_iff e F m a).1 h)⟩

private theorem TreeShape.cover_exact {L : Type*} [Fintype L] (t : TreeShape L) (F : Finset (Sym2 L))
    (e : L ↪ t.Vertex) (name : ∀ a, t.markAt (e a) = some a)
    (unique : ∀ v w a, t.markAt v = some a → t.markAt w = some a → v = w)
    (S : Finset L) (A : Finset t.Vertex) (good : namedSelection S t.markAt A) (v : t.Vertex) :
    coveredBy t.parent (namedExternal (labelNeighbors F) S t.markAt) (A : Set t.Vertex) v ↔
      v ∈ A ∨ ∃ w ∈ A, (t.graph ⊔ SimpleGraph.fromEdgeSet (mappedChords e F : Set (Sym2 t.Vertex))).Adj v w := by
  let E := SimpleGraph.fromEdgeSet (mappedChords e F : Set (Sym2 t.Vertex))
  have ext := namedExternal_exact F e t.markAt name unique S A good v
  constructor
  · rintro (hv | he | ⟨w,hw,hp⟩ | ⟨w,hw,hp⟩)
    · exact Or.inl hv
    · obtain ⟨w,hw,h⟩ := ext.1 he
      exact Or.inr ⟨w,hw,Or.inr h⟩
    · exact Or.inr ⟨w,hw,Or.inl (Or.inl hp)⟩
    · exact Or.inr ⟨w,hw,Or.inl (Or.inr hp)⟩
  · rintro (hv | ⟨w,hw,hp⟩)
    · exact Or.inl hv
    · change (t.parent v = some w ∨ t.parent w = some v) ∨ E.Adj v w at hp
      rcases hp with (hp | hp) | hc
      · exact Or.inr (Or.inr (Or.inl ⟨w,hw,hp⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨w,hw,hp⟩))
      · exact Or.inr (Or.inl (ext.2 ⟨w,hw,hc⟩))

/-- The accepted terminal domination field gives the actual domination number
    of the realized graph, including all frozen endpoint assignments. -/
theorem OrderedBuild.graph_domination_exact {L : Type*} [Fintype L] [DecidableEq L]
    {F : Finset (Sym2 L)} {inv : KeyInventory L} {k : TreeKey L} {z : ℝ} {t : TreeShape L}
    (h : OrderedBuild (labelNeighbors F) inv (.inl k) z (.inl t))
    (e : L ↪ t.Vertex) (name : ∀ m, t.markAt (e m) = some m) :
    EncodesLeast k.domNumber
      (dominatingSizes (t.graph ⊔ SimpleGraph.fromEdgeSet (mappedChords e F : Set (Sym2 t.Vertex)))) := by
  classical
  let E := SimpleGraph.fromEdgeSet (mappedChords e F : Set (Sym2 t.Vertex))
  let G := t.graph ⊔ E
  have hmarks := h.size_marks
  change k.size = Fintype.card t.Vertex ∧ RecordsMarks k.marks t.markAt at hmarks
  have unique := hmarks.2.2
  let configs : List (Finset L × RootStatus) := Finset.univ.toList.flatMap fun S => [(S,selected),(S,covered)]
  let cost := fun q : Finset L × RootStatus => k.domination q.1 q.2
  let options := fun q : Finset L × RootStatus => t.selectorOptions (labelNeighbors F) q.1 q.2
  have cfgmem (S : Finset L) (s : RootStatus) : (S,s) ∈ configs ↔ s = selected ∨ s = covered := by
    simp [configs, ← and_or_left]
  have complete q : EncodesLeast (cost q) (options q) :=
    (h.selector_exact q.1) q.2
  have hLeast := leastAlternatives_exact configs cost options (fun q _ => complete q)
  have value : k.domNumber = leastAlternatives (configs.map cost) := by
    unfold TreeKey.domNumber
    simp [configs,cost,List.map_flatMap]
  rw [value]
  suffices hs : {n | ∃ q ∈ configs, n ∈ options q} = dominatingSizes G by
    rw [← hs]
    exact hLeast
  ext n
  constructor
  · rintro ⟨⟨S,s⟩,hS,hn⟩
    obtain ⟨A,rfl,hname,hproper,hs⟩ := hn
    refine ⟨A,rfl,?_⟩
    intro v
    apply (t.cover_exact F e name unique S A hname v).1
    by_cases hroot : v = t.root
    · subst v
      apply (selectorStatus_covered _ _ _ _).1
      rw [hs]
      rcases (cfgmem S s).1 hS with rfl | rfl <;> simp
    · exact hproper v hroot
  · rintro ⟨A,rfl,hall⟩
    let S : Finset L := Finset.univ.filter fun m => e m ∈ A
    have named : namedSelection S t.markAt A := by
      intro v m hm
      have eq := unique v (e m) m hm (name m)
      subst v
      simp [S]
    have covers (v : t.Vertex) :=
      (t.cover_exact F e name unique S A named v).2 (hall v)
    let s := selectorStatus t.parent (namedExternal (labelNeighbors F) S t.markAt) A t.root
    have hs : s ≠ needsParent := (selectorStatus_covered _ _ _ _).2 (covers t.root)
    have hm : (S,s) ∈ configs := (cfgmem S s).2 (by cases he : s <;> simp [he] at hs ⊢)
    exact ⟨(S,s),hm,A,rfl,named,fun v _ => covers v,rfl⟩

end EulerSomborGrammar

/- ShapeAdmission -/
open scoped Finset

namespace EulerSomborGrammar

universe u

private theorem card_selection_le {V : Type*} [Fintype V] (A : Finset V) :
    #A ≤ Fintype.card V := by
  classical
  simpa using Finset.card_le_card (Finset.subset_univ A)

private theorem marksDegrees_bounded {L V : Type*} {marks : Finset L} {name : V → Option L}
    {d : V → ℕ} {ds : L → Option ℕ} {n : ℕ} (hmarks : RecordsMarks marks name)
    (hdegrees : MarksDegrees name d marks ds) (hd : ∀ v, d v ≤ n) :
    ∀ m, entryBound n (ds m) := by
  classical
  intro m value he
  by_cases hm : m ∈ marks
  · obtain ⟨v,hv⟩ := (hmarks.1 m).1 hm
    rw [hdegrees.1 v m hv] at he
    exact (Option.some.inj he) ▸ hd v
  · rw [hdegrees.2 m hm] at he
    cases he

theorem OrderedBuild.tree_bounded {L : Type u} [DecidableEq L] {neighbors : L → Finset L}
    {inv : KeyInventory L} {k : TreeKey L} {z : ℝ} {t : TreeShape L}
    (h : OrderedBuild neighbors inv (.inl k) z (.inl t)) {n : ℕ}
    (hs : Fintype.card t.Vertex ≤ n) (hd : ∀ v, t.degAt neighbors k.hasParent v ≤ n) : k.bounded n := by
  have hm := h.size_marks
  change k.size = Fintype.card t.Vertex ∧ RecordsMarks k.marks t.markAt at hm
  have hw := h.shape_weight
  change k.finalDegree = t.rootDegree neighbors k.hasParent ∧ _ ∧
    MarksDegrees t.markAt (t.degAt neighbors k.hasParent) k.marks k.markedDegrees at hw
  have hr : t.rootDegree neighbors k.hasParent ≤ n := by
    cases t with
    | node m f => exact hd (Sum.inl ())
  refine ⟨hm.1 ▸ hs,hw.1 ▸ hr,?_,marksDegrees_bounded hm.2 hw.2.2 hd⟩
  intro S s a he
  have hmin := (h.selector_exact S) s
  rw [he] at hmin
  have ha : a ∈ t.selectorOptions neighbors S s := hmin.1
  obtain ⟨A,rfl,_,_,_⟩ := ha
  exact (card_selection_le A).trans hs

theorem OrderedBuild.forest_bounded {L : Type u} [DecidableEq L] {neighbors : L → Finset L}
    {inv : KeyInventory L} {k : ForestKey L} {z : ℝ} {f : ForestShape L}
    (h : OrderedBuild neighbors inv (.inr k) z (.inr f)) {n : ℕ}
    (hs : Fintype.card f.Vertex ≤ n) (hd : ∀ v, f.degAt neighbors v ≤ n) (hp : k.parentDegree ≤ n) :
    k.bounded n := by
  classical
  have hm := h.size_marks
  change k.size = Fintype.card f.Vertex ∧ RecordsMarks k.marks f.markAt at hm
  have hw := h.shape_weight
  change k.count = f.rootCount ∧ _ ∧ MarksDegrees f.markAt (f.degAt neighbors) k.marks k.markedDegrees at hw
  have hcount : k.count ≤ n := by
    rw [hw.1,← f.rootCount_exact,Nat.card_eq_fintype_card]
    exact (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans hs
  refine ⟨hm.1 ▸ hs,hcount,hp,?_,marksDegrees_bounded hm.2 hw.2.2 hd⟩
  intro S i
  obtain ⟨opts,hpair,hcost⟩ := h.selector_exact S
  obtain ⟨hs₁,hs₂,hs₃,hs₄⟩ := foldCosts_exact hpair
  have bound (allow : RootStatus → Prop) (v : Option ℕ)
      (hv : EncodesLeast v (totals allow (f.selectorList neighbors S))) : entryBound n v := by
    intro a he
    rw [he] at hv
    have ha : a ∈ totals allow (f.selectorList neighbors S) := hv.1
    obtain ⟨B,rfl,_⟩ := (f.totals_exact neighbors S allow a).1 ha
    exact (card_selection_le B).trans hs
  have someBound : entryBound n (foldCosts opts).someRootSelected := by
    intro a he
    rw [he] at hs₃
    have ha : a ∈ someSelected (f.selectorList neighbors S) := hs₃.1
    obtain ⟨B,rfl,_,_⟩ := (f.some_exact neighbors S a).1 ha
    exact (card_selection_le B).trans hs
  rw [hcost]
  fin_cases i
  · exact bound _ _ hs₁
  · exact bound _ _ hs₂
  · exact someBound
  · exact bound _ _ hs₄

/-- No label occurs at two positions in the same construction. -/
def InjectiveMarks {L V : Type*} (mark : V → Option L) : Prop :=
  ∀ v w m, mark v = some m → mark w = some m → v = w

mutual
  /-- Every legal ordered tree with bounded position degrees appears among the concrete keys. -/
  theorem TreeShape.admitted {L : Type u} [Fintype L] [DecidableEq L] (t : TreeShape L)
      (neighbors : L → Finset L) (n : ℕ) (flag : Bool)
      (unique : InjectiveMarks t.markAt) (fresh : ChordFree neighbors t.parent t.markAt)
      (size : Fintype.card t.Vertex ≤ n) (degree : ∀ v, t.degAt neighbors flag v ≤ n) :
      ∃ (k : TreeKey L) (z : ℝ), k.bounded n ∧ k.hasParent = flag ∧
        OrderedBuild neighbors (boundedInventory L n) (.inl k) z (.inl t) := by
    cases t with
    | node m f =>
      let t := TreeShape.node m f
      let d := t.rootDegree neighbors flag
      have hdeg : d ≤ n := degree t.root
      have inner : ChordFree neighbors f.parent f.markAt := by
        intro v w a b hp ha hb
        have hq : t.parent (.inr v) = some (.inr w) := by
          change some ((f.parent v).elim (Sum.inl ()) Sum.inr) = _
          rw [hp]
          rfl
        exact fresh (.inr v) (.inr w) a b hq ha hb
      have boundary v a b (hp : f.parent v = none) (ha : m = some a) (hb : f.markAt v = some b) :
          b ∉ neighbors a := by
        have hq : t.parent (.inr v) = some t.root := by
          change some ((f.parent v).elim (Sum.inl ()) Sum.inr) = _
          rw [hp]
          rfl
        exact fresh (.inr v) t.root a b hq ha hb
      have u : InjectiveMarks f.markAt := fun v w m hv hw => Sum.inr.inj (unique (.inr v) (.inr w) m hv hw)
      have subsize : Fintype.card f.Vertex ≤ n :=
        (Fintype.card_le_of_injective (fun v => (Sum.inr v : t.Vertex)) Sum.inr_injective).trans size
      obtain ⟨kf,z,hb,hm,hp,hbuild⟩ :=
        f.admitted neighbors n m d hdeg u inner boundary subsize (fun v => degree (.inr v))
      have hkc := hbuild.shape_weight
      change kf.count = f.rootCount ∧ _ at hkc
      have hlegal : kf.canAttach neighbors flag := by
        constructor
        · rw [ForestKey.rootDegree,hkc.1,hp,hm]
          cases m <;> rfl
        · intro a ha hmem
          rw [hm] at ha
          have hmarks := hbuild.size_marks
          change _ ∧ RecordsMarks kf.marks f.markAt at hmarks
          obtain ⟨v,hv⟩ := (hmarks.2.1 a).1 hmem
          have bad := unique t.root (.inr v) a ha hv
          cases bad
      have assembled := OrderedBuild.attach kf flag ((mem_boundedForests n kf).2 hb) hlegal hbuild
      have assembled' : OrderedBuild neighbors (boundedInventory L n) (.inl (kf.attachRoot neighbors flag)) z (.inl t) := by
        dsimp [t]
        simpa only [hm] using assembled
      have hbound := assembled'.tree_bounded size (fun v => degree v)
      exact ⟨_,z,hbound,rfl,assembled'⟩

  /-- The bounded recurrence admits every legal ordered child forest. -/
  theorem ForestShape.admitted {L : Type u} [Fintype L] [DecidableEq L] (f : ForestShape L)
      (neighbors : L → Finset L) (n : ℕ) (parentMark : Option L) (parentDegree : ℕ)
      (hparent : parentDegree ≤ n) (unique : InjectiveMarks f.markAt)
      (fresh : ChordFree neighbors f.parent f.markAt)
      (boundary : ∀ v a b, f.parent v = none → parentMark = some a → f.markAt v = some b → b ∉ neighbors a)
      (size : Fintype.card f.Vertex ≤ n) (degree : ∀ v, f.degAt neighbors v ≤ n) :
      ∃ (k : ForestKey L) (z : ℝ), k.bounded n ∧ k.parentMark = parentMark ∧ k.parentDegree = parentDegree ∧
         OrderedBuild neighbors (boundedInventory L n) (.inr k) z (.inr f) := by
    cases f with
    | empty =>
      have h : OrderedBuild neighbors (boundedInventory L n) (.inr (ForestKey.empty parentMark parentDegree)) 0
          (.inr .empty) := .empty parentMark parentDegree
      exact ⟨_,0,h.forest_bounded size degree hparent,rfl,rfl,h⟩
    | prepend t f =>
      let Q := ForestShape.prepend t f
      have tuniq : InjectiveMarks t.markAt := fun v w m hv hw => Sum.inl.inj (unique (.inl v) (.inl w) m hv hw)
      have funiq : InjectiveMarks f.markAt := fun v w m hv hw => Sum.inr.inj (unique (.inr v) (.inr w) m hv hw)
      have tfresh : ChordFree neighbors t.parent t.markAt := by
        intro v w a b hp ha hb
        exact fresh (.inl v) (.inl w) a b (Option.map_eq_some_iff.mpr ⟨w,hp,rfl⟩) ha hb
      have ffresh : ChordFree neighbors f.parent f.markAt := by
        intro v w a b hp ha hb
        exact fresh (.inr v) (.inr w) a b (Option.map_eq_some_iff.mpr ⟨w,hp,rfl⟩) ha hb
      have fboundary v a b (hp : f.parent v = none) (ha : parentMark = some a) (hb : f.markAt v = some b) :
          b ∉ neighbors a := boundary (.inr v) a b (Option.map_eq_none_iff.mpr hp) ha hb
      have ts : Fintype.card t.Vertex ≤ n :=
        (Fintype.card_le_of_injective (fun v => (Sum.inl v : Q.Vertex)) Sum.inl_injective).trans size
      have fs : Fintype.card f.Vertex ≤ n :=
        (Fintype.card_le_of_injective (fun v => (Sum.inr v : Q.Vertex)) Sum.inr_injective).trans size
      obtain ⟨tk,x,htb,htp,ht⟩ := t.admitted neighbors n true tuniq tfresh ts (fun v => degree (.inl v))
      obtain ⟨fk,y,hfb,hfm,hfp,hf⟩ := f.admitted neighbors n parentMark parentDegree hparent
        funiq ffresh fboundary fs (fun v => degree (.inr v))
      have tm := ht.size_marks
      change tk.size = Fintype.card t.Vertex ∧ RecordsMarks tk.marks t.markAt at tm
      have fm := hf.size_marks
      change fk.size = Fintype.card f.Vertex ∧ RecordsMarks fk.marks f.markAt at fm
      have hc : fk.canPrepend neighbors tk := by
        constructor
        · rw [tm.1]
          exact Fintype.card_pos_iff.mpr ⟨t.root⟩
        · refine ⟨htp, Finset.disjoint_left.mpr ?_,?_⟩
          · intro a ha hb
            obtain ⟨v,hv⟩ := (tm.2.1 a).1 ha
            obtain ⟨w,hw⟩ := (fm.2.1 a).1 hb
            have bad := unique (.inl v) (.inr w) a hv hw
            cases bad
          · intro a b ha hb
            rw [hfm] at ha
            have he : t.parent t.root = none := (t.parent_none_iff t.root).2 rfl
            rw [← ht.mark_at_root] at hb
            exact boundary (.inl t.root) a b (Option.map_eq_none_iff.mpr he) ha hb
      have assembled := OrderedBuild.prepend tk fk ((mem_boundedTrees n tk).2 htb)
        ((mem_boundedForests n fk).2 hfb) hc ht hf
      have hbound := assembled.forest_bounded size degree (by simpa only [ForestKey.prepend,hfp] using hparent)
      exact ⟨_,_,hbound,hfm,hfp,assembled⟩
end

end EulerSomborGrammar

/- GraphInvariants -/
open SimpleGraph
open scoped Finset

namespace EulerSomborGrammar

private theorem dominatingSizes_mono_of_iso {A B : Type*} {J : SimpleGraph A} {K : SimpleGraph B}
    (f : J ≃g K) : dominatingSizes J ⊆ dominatingSizes K := by
  rintro n ⟨S,rfl,hd⟩
  let S' := S.map f.toEquiv.toEmbedding
  refine ⟨S',Finset.card_map _,?_⟩
  intro b
  obtain ⟨a,rfl⟩ := f.toEquiv.surjective b
  rcases hd a with h | ⟨a',ha',h⟩
  · exact Or.inl (Finset.mem_map.mpr ⟨a,h,rfl⟩)
  · exact Or.inr ⟨f a',Finset.mem_map.mpr ⟨a',ha',rfl⟩,f.map_adj_iff.mpr h⟩

/-- The exact sizes of dominating sets are independent of graph labeling. -/
theorem dominatingSizes_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    dominatingSizes G = dominatingSizes H :=
  Set.Subset.antisymm (dominatingSizes_mono_of_iso e) (dominatingSizes_mono_of_iso e.symm)

private def edgeRelabel {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    Sym2 V ≃ Sym2 W where
  toFun := Sym2.map e
  invFun := Sym2.map e.symm
  left_inv := Sym2.ind fun a b => by simp
  right_inv := Sym2.ind fun a b => by simp

/-- Relabeling preserves the objective, including every equality case. -/
theorem graphScore_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) : graphScore G = graphScore H := by
  let _ : Fintype G.edgeSet := Fintype.ofFinite _
  let _ : Fintype H.edgeSet := Fintype.ofFinite _
  change (∑ a ∈ G.edgeFinset, edgeWeight G a) = ∑ a ∈ H.edgeFinset, edgeWeight H a
  apply Finset.sum_equiv (edgeRelabel e)
  · intro a
    rw [mem_edgeFinset, mem_edgeFinset]
    exact e.map_mem_edgeSet_iff.symm
  · intro a _
    refine Sym2.ind (fun a b => ?_) a
    have ha := Nat.card_congr (e.mapNeighborSet a)
    have hb := Nat.card_congr (e.mapNeighborSet b)
    change edgeWeight G s(a,b) = edgeWeight H s(e a,e b)
    simp only [edgeWeight, Sym2.lift_mk,ha,hb]

end EulerSomborGrammar

/- ChordLabels -/
open SimpleGraph
open scoped Finset

namespace EulerSomborGrammar

/-- The three supported chord patterns, with their canonical mark labels. -/
inductive PatternTag
  | single
  | incident
  | disjoint
  deriving DecidableEq

@[reducible] def PatternTag.arity : PatternTag → ℕ
  | .single => 2
  | .incident => 3
  | .disjoint => 4

def PatternTag.excess : PatternTag → ℕ
  | .single => 1
  | .incident | .disjoint => 2

def PatternTag.chords : (p : PatternTag) → Finset (Sym2 (Fin p.arity))
  | .single => {s((0 : Fin 2),1)}
  | .incident => {s((0 : Fin 3),1),s((0 : Fin 3),2)}
  | .disjoint => {s((0 : Fin 4),1),s((2 : Fin 4),3)}

theorem PatternTag.valid (p : PatternTag) : ChordPattern p.excess p.chords := by
  cases p
  · exact .single (0 : Fin 2) 1 (by decide)
  · exact .incident (0 : Fin 3) 1 2 (by decide) (by decide) (by decide)
  · exact .disjoint (0 : Fin 4) 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Every chord pattern is the image of one of the three types. -/
theorem ChordPattern.hasLabels {V : Type*} [DecidableEq V] {F : Finset (Sym2 V)} {r : ℕ}
    (h : ChordPattern r F) :
    ∃ p : PatternTag, p.excess = r ∧ ∃ e : Fin p.arity ↪ V, mappedChords e p.chords = F := by
  cases h with
  | single a b hab =>
    let e : Fin 2 ↪ V :=
      ⟨![a,b],by intro i j h; fin_cases i <;> fin_cases j <;> simp_all [eq_comm]⟩
    refine ⟨.single,rfl,e,?_⟩
    unfold mappedChords PatternTag.chords
    rw [Finset.map_singleton]
    rfl
  | incident a b c hab hac hbc =>
    let e : Fin 3 ↪ V :=
      ⟨![a,b,c],by intro i j h; fin_cases i <;> fin_cases j <;> simp_all [eq_comm]⟩
    refine ⟨.incident,rfl,e,?_⟩
    unfold mappedChords PatternTag.chords
    rw [Finset.map_insert,Finset.map_singleton]
    rfl
  | disjoint a b c d hab hac had hbc hbd hcd =>
    let e : Fin 4 ↪ V :=
      ⟨![a,b,c,d],by intro i j h; fin_cases i <;> fin_cases j <;> simp_all [eq_comm]⟩
    refine ⟨.disjoint,rfl,e,?_⟩
    unfold mappedChords PatternTag.chords
    rw [Finset.map_insert,Finset.map_singleton]
    rfl

/-- Labeling function inverse to the marked-position embedding. -/
noncomputable def markOfEmbedding {L V : Type*} (e : L ↪ V) (v : V) : Option L := by
  classical
  exact if h : ∃ a, e a = v then some h.choose else none

theorem markOfEmbedding_some {L V : Type*} (e : L ↪ V) (v : V) (m : L) :
    markOfEmbedding e v = some m ↔ e m = v := by
  classical
  by_cases h : ∃ a, e a = v
  · rw [markOfEmbedding,dite_eq_left h,Option.some.injEq]
    exact ⟨fun he => he ▸ h.choose_spec,fun he => e.injective (h.choose_spec.trans he.symm)⟩
  · rw [markOfEmbedding,dite_eq_right h]
    constructor
    · intro he; cases he
    · intro he; exact (h ⟨m,he⟩).elim

theorem mappedChords_trans_iff {L V W : Type*} (e : L ↪ V) (f : V ≃ W) (F : Finset (Sym2 L))
    (a : Sym2 V) :
    Sym2.map f a ∈ mappedChords (e.trans f.toEmbedding) F ↔ a ∈ mappedChords e F := by
  constructor
  · intro h
    obtain ⟨b,hb,he⟩ := Finset.mem_map.mp h
    apply Finset.mem_map.mpr
    refine ⟨b,hb,Sym2.map.injective f.injective ?_⟩
    change Sym2.map f (Sym2.map e b) = Sym2.map f a
    rw [Sym2.map_map]
    exact he
  · intro h
    obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp h
    exact Finset.mem_map.mpr ⟨b,hb,by change _ = Sym2.map f (Sym2.map e b); rw [Sym2.map_map]; rfl⟩

/-- A tree isomorphism transports the completed graph with its chords. -/
def completedIso {L V W : Type*} {T : SimpleGraph V} {H : SimpleGraph W}
    (f : T ≃g H) (e : L ↪ V) (F : Finset (Sym2 L)) :
    (T ⊔ SimpleGraph.fromEdgeSet (mappedChords e F : Set (Sym2 V))) ≃g
      (H ⊔ SimpleGraph.fromEdgeSet (mappedChords (e.trans f.toEquiv.toEmbedding) F : Set (Sym2 W))) where
  toEquiv := f.toEquiv
  map_rel_iff' := by
    intro v w
    change (H ⊔ _).Adj (f v) (f w) ↔ (T ⊔ _).Adj v w
    rw [sup_adj,sup_adj,f.map_adj_iff,fromEdgeSet_adj,fromEdgeSet_adj]
    have iffmem : s(f v,f w) ∈ mappedChords (e.trans f.toEquiv.toEmbedding) F ↔ s(v,w) ∈ mappedChords e F :=
      mappedChords_trans_iff e f.toEquiv F s(v,w)
    exact or_congr Iff.rfl (and_congr iffmem (not_congr f.injective.eq_iff))

end EulerSomborGrammar

/- ExactFamily -/
open SimpleGraph
open scoped Finset

namespace EulerSomborGrammar

/-- An admitted top state with its ordered witness and assigned endpoints. -/
structure TerminalShape (p : PatternTag) (n gamma : ℕ) where
  shape : TreeShape (Fin p.arity)
  key : TreeKey (Fin p.arity)
  treeCost : ℝ
  keyBound : key.bounded n
  terminal : key.terminal n gamma
  admitted : OrderedBuild (labelNeighbors p.chords) (boundedInventory (Fin p.arity) n)
      (.inl key) treeCost (.inl shape)
  ends : Fin p.arity ↪ shape.Vertex
  names : ∀ m, shape.markAt (ends m) = some m
  fresh : Disjoint shape.graph.edgeSet (mappedChords ends p.chords : Set (Sym2 shape.Vertex))

abbrev TerminalShape.graph {p : PatternTag} {n gamma : ℕ} (a : TerminalShape p n gamma) :
    SimpleGraph a.shape.Vertex :=
  a.shape.graph ⊔ SimpleGraph.fromEdgeSet (mappedChords a.ends p.chords : Set (Sym2 a.shape.Vertex))

noncomputable def TerminalShape.score {p : PatternTag} {n gamma : ℕ} (a : TerminalShape p n gamma) : ℝ :=
  a.key.chordCost p.chords + a.treeCost

private theorem accepted_fresh {L : Type*} [Fintype L] [DecidableEq L] {F : Finset (Sym2 L)}
    {inv : KeyInventory L} {k : TreeKey L} {z : ℝ} {t : TreeShape L}
    (h : OrderedBuild (labelNeighbors F) inv (.inl k) z (.inl t))
    (e : L ↪ t.Vertex) (name : ∀ m, t.markAt (e m) = some m)
    (noloop : ∀ a ∈ F, ¬a.IsDiag) :
    Disjoint t.graph.edgeSet (mappedChords e F : Set (Sym2 t.Vertex)) := by
  rw [Set.disjoint_left]
  intro a ha hm
  obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hm
  obtain ⟨x,y,rfl⟩ : ∃ x y, b = s(x,y) := Sym2.ind (fun x y => ⟨x,y,rfl⟩) b
  have hf : ChordFree (labelNeighbors F) t.parent t.markAt := h.chord_free
  have adj : (SimpleGraph.fromEdgeSet (F : Set (Sym2 L))).Adj x y :=
    ⟨hb,fun he => noloop _ hb (Sym2.mk_isDiag_iff.2 he)⟩
  change t.parent (e x) = some (e y) ∨ t.parent (e y) = some (e x) at ha
  rcases ha with hp | hp
  · exact hf _ _ y x hp (name y) (name x) ((mem_labelNeighbors F y x).2 adj.symm)
  · exact hf _ _ x y hp (name x) (name y) ((mem_labelNeighbors F x y).2 adj)

noncomputable def TerminalShape.ofOrdered {p : PatternTag} {n gamma : ℕ}
    {k : TreeKey (Fin p.arity)} {z : ℝ} {t : TreeShape (Fin p.arity)}
    (h : OrderedBuild (labelNeighbors p.chords) (boundedInventory (Fin p.arity) n)
      (.inl k) z (.inl t)) (hb : k.bounded n) (ht : k.terminal n gamma) : TerminalShape p n gamma := by
  have hm := h.size_marks
  change _ ∧ RecordsMarks k.marks t.markAt at hm
  have marks : RecordsMarks Finset.univ t.markAt := ht.2.1 ▸ hm.2
  let e := markedVertex t marks
  have he := markedVertex_eq t marks
  exact ⟨t,k,z,hb,ht,h,e,he,accepted_fresh h e he p.valid.sound.2⟩

theorem TerminalShape.order {p : PatternTag} {n gamma : ℕ} (a : TerminalShape p n gamma) :
    Fintype.card a.shape.Vertex = n := by
  have hs := a.admitted.size_marks
  change a.key.size = Fintype.card a.shape.Vertex ∧ _ at hs
  exact hs.1.symm.trans a.terminal.1

/-- A terminal graph has exactly the prescribed order, excess and domination. -/
theorem TerminalShape.graph_feasible {p : PatternTag} {n gamma : ℕ} (a : TerminalShape p n gamma) :
    a.graph ∈ graphSlice p.excess gamma := by
  classical
  let c : GraphCode a.shape.Vertex p.excess :=
    ⟨a.shape.graph,a.shape.isTree,a.shape.root,mappedChords a.ends p.chords,p.valid.map a.ends,a.fresh⟩
  have hd := a.admitted.graph_domination_exact a.ends a.names
  rw [a.terminal.2.2.2] at hd
  exact ⟨c.domain.1,c.domain.2,hd⟩

theorem TerminalShape.score_exact {p : PatternTag} {n gamma : ℕ} (a : TerminalShape p n gamma) :
    graphScore a.graph = a.score := by
  classical
  exact a.admitted.graph_score_exact a.terminal.2.2.1 a.ends a.names p.valid.sound.2 a.fresh

theorem graphSlice_iso {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (r gamma : ℕ) : G ∈ graphSlice r gamma ↔ H ∈ graphSlice r gamma := by
  have hOrder := Fintype.card_congr e.toEquiv
  have hEdges := Nat.card_congr e.mapEdgeSet
  have hDom := dominatingSizes_iso e
  change (G.Connected ∧ _ ∧ IsLeast (dominatingSizes G) gamma) ↔
    H.Connected ∧ _ ∧ IsLeast (dominatingSizes H) gamma
  rw [hOrder,hEdges,hDom]
  exact and_congr_left' ⟨e.connected_iff.mp,e.connected_iff.mpr⟩

/-- Every graph in a target slice admits a terminal ordered construction for
    one of the canonical chord patterns, with the same labeling-independent objective. -/
theorem terminal_complete (n r gamma : ℕ) (hr : r = 1 ∨ r = 2) (G : SimpleGraph (Fin n))
    (hG : G ∈ graphSlice r gamma) :
    ∃ p : PatternTag, p.excess = r ∧ ∃ a : TerminalShape p n gamma, Nonempty (a.graph ≃g G) := by
  classical
  obtain ⟨c,hc⟩ := graphCode_complete G r hr hG.1 hG.2.1
  obtain ⟨p,hpr,e₀,hp⟩ := c.pattern.hasLabels
  obtain ⟨shape,f,_,hmark⟩ := ordered_tree_iso c.tree c.tree_ok c.root (markOfEmbedding e₀)
  let e := e₀.trans f.symm.toEquiv.toEmbedding
  have ecomp : e.trans f.toEquiv.toEmbedding = e₀ := by
    apply Function.Embedding.ext
    intro m
    change f (f.symm (e₀ m)) = e₀ m
    exact f.apply_symm_apply (e₀ m)
  have name (m : Fin p.arity) : shape.markAt (e m) = some m := by
    rw [hmark,markOfEmbedding_some]
    exact (f.apply_symm_apply (e₀ m)).symm
  have unique : InjectiveMarks shape.markAt := by
    intro v w m hv hw
    apply f.injective
    rw [hmark,markOfEmbedding_some] at hv hw
    exact hv.symm.trans hw
  have fresh : Disjoint shape.graph.edgeSet (mappedChords e p.chords : Set (Sym2 shape.Vertex)) := by
    rw [Set.disjoint_left]
    intro a htree hchord
    have hreal := (mappedChords_trans_iff e f.toEquiv p.chords a).2 hchord
    rw [ecomp,hp] at hreal
    exact (Set.disjoint_left.mp c.fresh) (f.map_mem_edgeSet_iff.2 htree) hreal
  let H := shape.graph ⊔ SimpleGraph.fromEdgeSet (mappedChords e p.chords : Set (Sym2 shape.Vertex))
  have iso : H ≃g G := by
    have he := completedIso f e p.chords
    rw [ecomp,hp] at he
    exact hc ▸ he
  have legal : ChordFree (labelNeighbors p.chords) shape.parent shape.markAt := by
    intro v w a b hpar ha hb hbad
    have hv : v = e b := unique v (e b) b hb (name b)
    have hw : w = e a := unique w (e a) a ha (name a)
    subst v
    subst w
    have extra := (mappedChords_adj_iff e p.chords a b).2 ((mem_labelNeighbors p.chords a b).1 hbad)
    exact (Set.disjoint_left.mp fresh) (Or.inr hpar) extra.1
  have order : Fintype.card shape.Vertex = n := by simpa using Fintype.card_congr f.toEquiv
  have degree (v : shape.Vertex) : shape.degAt (labelNeighbors p.chords) false v ≤ n := by
    rw [← shape.graph_degree_exact e p.chords name unique fresh]
    change Nat.card (H.neighborSet v) ≤ n
    rw [Nat.card_eq_fintype_card,← order]
    exact Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  obtain ⟨k,z,hkb,hflag,hbuild⟩ :=
    shape.admitted (labelNeighbors p.chords) n false unique legal order.le degree
  have hm := hbuild.size_marks
  change k.size = Fintype.card shape.Vertex ∧ RecordsMarks k.marks shape.markAt at hm
  have marks : k.marks = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro m
    exact (hm.2.1 m).2 ⟨e m,name m⟩
  have hd := hbuild.graph_domination_exact e name
  change EncodesLeast k.domNumber (dominatingSizes H) at hd
  rw [dominatingSizes_iso iso] at hd
  have hnum : k.domNumber = some gamma := by
    cases hval : k.domNumber with
    | none =>
      rw [hval] at hd
      have hd' : dominatingSizes G = ∅ := hd
      have he : gamma ∈ dominatingSizes G := hG.2.2.1
      rw [hd'] at he
      exact he.elim
    | some m =>
      rw [hval] at hd
      exact congrArg some ((show IsLeast (dominatingSizes G) m from hd).unique hG.2.2)
  exact ⟨p,hpr,⟨shape,k,z,hkb,⟨hm.1.trans order,marks,hflag,hnum⟩,hbuild,e,name,fresh⟩,⟨iso⟩⟩

end EulerSomborGrammar

/- GlobalFamily -/
open SimpleGraph

namespace EulerSomborGrammar

def PatternTag.forExcess (r : ℕ) : List PatternTag :=
  [.single,.incident,.disjoint].filter (fun p : PatternTag => p.excess == r)

theorem PatternTag.mem_forExcess (p : PatternTag) (r : ℕ) :
    p ∈ PatternTag.forExcess r ↔ p.excess = r := by
  cases p <;> simp [PatternTag.forExcess]

noncomputable def PatternTag.best (p : PatternTag) (n gamma : ℕ) (maximize : Bool) : Option ℝ :=
  orderedBest (labelNeighbors p.chords) p.chords n gamma maximize

theorem PatternTag.best_exact (p : PatternTag) (n gamma : ℕ) (maximize : Bool) :
    MergeRule.ExactLeast (p.best n gamma maximize)
      {s | ∃ a : TerminalShape p n gamma, s = signed maximize a.score} := by
  have h := orderedBest_exact (labelNeighbors p.chords) p.chords n gamma maximize
  have he : {s | ∃ (k : TreeKey (Fin p.arity)), k.bounded n ∧ k.terminal n gamma ∧
      ∃ z shape, OrderedBuild (labelNeighbors p.chords) (boundedInventory (Fin p.arity) n)
        (.inl k) z (.inl shape) ∧ s = signed maximize (k.chordCost p.chords + z)} =
      {s | ∃ a : TerminalShape p n gamma, s = signed maximize a.score} := by
    ext s
    constructor
    · rintro ⟨k,hb,ht,z,t,ha,rfl⟩
      exact ⟨TerminalShape.ofOrdered ha hb ht,rfl⟩
    · rintro ⟨a,rfl⟩
      exact ⟨a.key,a.keyBound,a.terminal,a.treeCost,a.shape,a.admitted,rfl⟩
  rw [← he]
  exact h

/-- Solve the prescribed slice by comparing the pruned states for the three
    chord patterns. Maximization runs the same recurrence with negative charges. -/
noncomputable def extremalValue (n r gamma : ℕ) (maximize : Bool) : Option ℝ :=
  MergeRule.chooseValues ((PatternTag.forExcess r).map fun p => p.best n gamma maximize)

private def signedGraphValues (n r gamma : ℕ) (maximize : Bool) : Set ℝ :=
  {s | ∃ G : SimpleGraph (Fin n), G ∈ graphSlice r gamma ∧ s = signed maximize (graphScore G)}

/-- The pruned recurrence computes the exact extreme value on the original graph domain. -/
theorem extremalValue_exact (n r gamma : ℕ) (hr : r = 1 ∨ r = 2) (maximize : Bool) :
    MergeRule.ExactLeast (extremalValue n r gamma maximize) (signedGraphValues n r gamma maximize) := by
  let values (p : PatternTag) : Set ℝ := {s | ∃ a : TerminalShape p n gamma, s = signed maximize a.score}
  have h := MergeRule.chooseValues_exact (PatternTag.forExcess r) (fun p => p.best n gamma maximize)
    values (fun p _ => p.best_exact n gamma maximize)
  suffices he : {s | ∃ p ∈ PatternTag.forExcess r, s ∈ values p} = signedGraphValues n r gamma maximize by
    rw [← he]
    exact h
  ext s
  constructor
  · rintro ⟨p,hp,a,rfl⟩
    have same_r := (PatternTag.mem_forExcess p r).1 hp
    let e := Fintype.equivFinOfCardEq a.order
    let G := a.graph.map e.toEmbedding
    let iso : a.graph ≃g G := SimpleGraph.Iso.map e a.graph
    refine ⟨G,(graphSlice_iso iso r gamma).1 (same_r ▸ a.graph_feasible),?_⟩
    rw [← graphScore_iso iso,a.score_exact]
  · rintro ⟨G,hG,rfl⟩
    obtain ⟨p,hp,a,⟨e⟩⟩ := terminal_complete n r gamma hr G hG
    refine ⟨p,(PatternTag.mem_forExcess p r).2 hp,a,?_⟩
    rw [← graphScore_iso e,a.score_exact]

/-- Membership of the reconstructed family uses the optimized top value and
    an ordered construction obtained by equality-preserving backtracking. -/
def InExtremalFamily (n r gamma : ℕ) (maximize : Bool) (G : SimpleGraph (Fin n)) : Prop :=
  ∃ p : PatternTag, p.excess = r ∧ ∃ a : TerminalShape p n gamma,
    extremalValue n r gamma maximize = some (signed maximize a.score) ∧ Nonempty (a.graph ≃g G)

private theorem family_iff_signed (n r gamma : ℕ) (hr : r = 1 ∨ r = 2) (maximize : Bool) (G : SimpleGraph (Fin n)) :
    InExtremalFamily n r gamma maximize G ↔
      G ∈ graphSlice r gamma ∧
      ∀ H : SimpleGraph (Fin n), H ∈ graphSlice r gamma → signed maximize (graphScore G) ≤ signed maximize (graphScore H) := by
  have hExact := extremalValue_exact n r gamma hr maximize
  constructor
  · rintro ⟨p,hp,a,hbest,⟨e⟩⟩
    rw [hbest] at hExact
    refine ⟨(graphSlice_iso e r gamma).1 (hp ▸ a.graph_feasible),?_⟩
    intro H hH
    have hx : IsLeast (signedGraphValues n r gamma maximize) (signed maximize a.score) := hExact
    rw [← graphScore_iso e,a.score_exact]
    exact hx.2 ⟨H,hH,rfl⟩
  · rintro ⟨hG,hmin⟩
    obtain ⟨p,hp,a,⟨e⟩⟩ := terminal_complete n r gamma hr G hG
    have value : IsLeast (signedGraphValues n r gamma maximize) (signed maximize (graphScore G)) := by
      refine ⟨⟨G,hG,rfl⟩,?_⟩
      rintro _ ⟨H,hH,rfl⟩
      exact hmin H hH
    refine ⟨p,hp,a,?_,⟨e⟩⟩
    rw [← a.score_exact,graphScore_iso e]
    cases hnum : extremalValue n r gamma maximize with
    | none =>
      rw [hnum] at hExact
      have he : signedGraphValues n r gamma maximize = ∅ := hExact
      have hx := value.1
      rw [he] at hx
      exact hx.elim
    | some s =>
      rw [hnum] at hExact
      have hs : IsLeast (signedGraphValues n r gamma maximize) s := hExact
      exact congrArg some (hs.unique value)

/-- Problem 5.1, minimum case: every extremizer and only extremizers occur
    in the optimized reconstruction, up to graph isomorphism. -/
theorem problem5_1_minimizers (n r gamma : ℕ) (hr : r = 1 ∨ r = 2) (G : SimpleGraph (Fin n)) :
    IsMinimum (graphSlice r gamma) graphScore G ↔ InExtremalFamily n r gamma false G := by
  rw [family_iff_signed n r gamma hr]
  rfl

/-- Problem 5.1, maximum case: every extremizer and only extremizers occur
    in the optimized reconstruction, up to graph isomorphism. -/
theorem problem5_1_maximizers (n r gamma : ℕ) (hr : r = 1 ∨ r = 2) (G : SimpleGraph (Fin n)) :
    IsMaximum (graphSlice r gamma) graphScore G ↔ InExtremalFamily n r gamma true G := by
  rw [family_iff_signed n r gamma hr]
  simp [IsMaximum,signed]

end EulerSomborGrammar

/- FamilyBacktracking -/
open SimpleGraph

namespace EulerSomborGrammar

private theorem extremalValue_exact_patterns (n r gamma : ℕ) (maximize : Bool) :
    MergeRule.ExactLeast (extremalValue n r gamma maximize)
      {s | ∃ (p : PatternTag), p.excess = r ∧ ∃ a : TerminalShape p n gamma, s = signed maximize a.score} := by
  have h := MergeRule.chooseValues_exact (PatternTag.forExcess r) (fun p => p.best n gamma maximize)
    (fun p => {s | ∃ a : TerminalShape p n gamma, s = signed maximize a.score})
    (fun p _ => p.best_exact n gamma maximize)
  have he : {s | ∃ p ∈ PatternTag.forExcess r, ∃ a : TerminalShape p n gamma, s = signed maximize a.score} =
      {s | ∃ p : PatternTag, p.excess = r ∧ ∃ a : TerminalShape p n gamma, s = signed maximize a.score} := by
    ext s
    simp [PatternTag.mem_forExcess]
  rw [← he]
  exact h

/-- Every terminal graph tied at the global optimum is generated by local
    backtracking equalities at the stored states. -/
theorem TerminalShape.backtracks {p : PatternTag} {n r gamma : ℕ}
    (a : TerminalShape p n gamma) (hp : p.excess = r) (maximize : Bool)
    (optimum : extremalValue n r gamma maximize = some (signed maximize a.score)) :
    ∃ tr : MergeRule.Trace (keyRules (labelNeighbors p.chords) (boundedInventory (Fin p.arity) n) maximize) (.inl a.key),
      tr.Backtracked BuildKey.rank ∧ tr.cost = signed maximize a.treeCost ∧
        decodeTrace tr = some (.inl a.shape) := by
  obtain ⟨tr,cost,shape⟩ := a.admitted.toTrace maximize
  refine ⟨tr,?_,cost,shape⟩
  let rules := keyRules (labelNeighbors p.chords) (boundedInventory (Fin p.arity) n) maximize
  have valid : ∀ k rule, rule ∈ rules k → rule.Lower BuildKey.rank k :=
    keyRules_lower (labelNeighbors p.chords) (boundedInventory (Fin p.arity) n) maximize
  apply (tr.backtracked_iff BuildKey.rank valid).2
  apply (MergeRule.best_cost_iff BuildKey.rank valid tr).2
  intro other
  have hg := extremalValue_exact_patterns n r gamma maximize
  rw [optimum] at hg
  change IsLeast _ (signed maximize a.score) at hg
  obtain ⟨z,s,hBuild,hCost,_⟩ := trace_to_orderedBuild other
  obtain ⟨t,rfl⟩ := hBuild.shapeKind
  let a' := TerminalShape.ofOrdered hBuild a.keyBound a.terminal
  have hcmp := hg.2 (show signed maximize a'.score ∈ _ from ⟨p,hp,a',rfl⟩)
  change signed maximize (a.key.chordCost p.chords + a.treeCost) ≤
    signed maximize (a.key.chordCost p.chords + z) at hcmp
  rw [cost,hCost]
  cases maximize <;> simp [signed] at hcmp ⊢ <;> linarith only [hcmp]

/-- The exact graph-family criterion supports reconstruction using only
    optimal state costs and equality tests on transitions. -/
theorem extremal_family_backtracking (n r gamma : ℕ) (maximize : Bool) (G : SimpleGraph (Fin n)) :
    InExtremalFamily n r gamma maximize G ↔
      ∃ p : PatternTag, p.excess = r ∧ ∃ a : TerminalShape p n gamma,
        Nonempty (a.graph ≃g G) ∧
        extremalValue n r gamma maximize = some (signed maximize a.score) ∧
        ∃ tr : MergeRule.Trace (keyRules (labelNeighbors p.chords) (boundedInventory (Fin p.arity) n) maximize)
          (.inl a.key), tr.Backtracked BuildKey.rank ∧ tr.cost = signed maximize a.treeCost ∧
            decodeTrace tr = some (.inl a.shape) := by
  constructor
  · rintro ⟨p,hp,a,he,hi⟩
    exact ⟨p,hp,a,hi,he,a.backtracks hp maximize he⟩
  · rintro ⟨p,hp,a,hi,he,_⟩
    exact ⟨p,hp,a,he,hi⟩

end EulerSomborGrammar
