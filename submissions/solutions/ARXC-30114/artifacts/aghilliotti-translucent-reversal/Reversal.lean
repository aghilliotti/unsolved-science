import Mathlib.Data.List.Chain
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

namespace TranslucentReversal

inductive Letter where
  | a | c | marker
  deriving DecidableEq

open Letter

/-- Inspect and delete the first visible letter, retaining the skipped prefix. -/
def read (v : Letter → Bool) : List Letter → Option (Letter × List Letter)
  | [] => none
  | x :: rest =>
      if v x then some (x, rest)
      else (read v rest).map fun (y, tail) => (y, x :: tail)

structure Automaton (State : Type) where
  visible : State → Letter → Bool
  edge : State → Letter → State → Prop
  final : State → Prop

inductive Accepts {State : Type} (M : Automaton State) :
    State → List Letter → Prop
  | stop {q w} : read (M.visible q) w = none → M.final q → Accepts M q w
  | step {q r w x w'} :
      read (M.visible q) w = some (x, w') →
      M.edge q x r → Accepts M r w' → Accepts M q w

theorem accepts_none {M : Automaton State} {q w}
    (h : read (M.visible q) w = none) : Accepts M q w ↔ M.final q := by
  constructor
  · intro hw
    cases hw with
    | stop _ hf => exact hf
    | step hs => simp [h] at hs
  · exact Accepts.stop h

theorem accepts_some {M : Automaton State} {q w x w'}
    (h : read (M.visible q) w = some (x, w')) :
    Accepts M q w ↔ ∃ r, M.edge q x r ∧ Accepts M r w' := by
  constructor
  · intro hw
    cases hw with
    | stop hs => simp [h] at hs
    | step hs he hr =>
      rw [h] at hs
      cases hs
      exact ⟨_, he, hr⟩
  · rintro ⟨r, he, hr⟩
    exact Accepts.step h he hr

private def base (p t : Nat) :=
  List.replicate p c ++ marker :: c :: List.replicate t a

private def swapped (p t : Nat) :=
  List.replicate p c ++ c :: marker :: List.replicate t a

private def moved (p t : Nat) :=
  List.replicate p c ++ a :: marker :: c :: List.replicate t a

private theorem read_skip_prefix (v : Letter → Bool) (h : v c = false)
    (p : Nat) (w : List Letter) :
    read v (List.replicate p c ++ w) =
      (read v w).map fun (x, rest) => (x, List.replicate p c ++ rest) := by
  induction p with
  | zero => simp
  | succ p ih =>
    simp only [List.replicate_succ, List.cons_append, read, h, Bool.false_eq_true,
      ite_false, ih]
    cases read v w <;> simp

def unaryEdge (M : Automaton State) (q r : State) :=
  M.visible q c = true ∧ M.edge q c r

/-- Excluding the two rearrangements forces a path reading the entire c prefix. -/
theorem forced_chain (M : Automaton State) (q : State) (p t : Nat)
    (h : Accepts M q (base p (t+1)))
    (hs : ¬ Accepts M q (swapped p (t+1)))
    (hm : ¬ Accepts M q (moved p t)) :
    ∃ l r, l.length = p ∧ List.IsChain (unaryEdge M) (q :: l) ∧
      (q :: l).getLast? = some r ∧ Accepts M r (base 0 (t+1)) := by
  induction p generalizing q with
  | zero => exact ⟨[], q, rfl, .singleton q, rfl, h⟩
  | succ p ih =>
    cases hv : M.visible q c with
    | true =>
      have obs : read (M.visible q) (base (p+1) (t+1)) =
          some (c, base p (t+1)) := by
        simp [base, List.replicate_succ, read, hv]
      obtain ⟨next, hed, ht⟩ := (accepts_some obs).1 h
      have hns : ¬ Accepts M next (swapped p (t+1)) := by
        intro hn
        apply hs
        exact Accepts.step (by simp [swapped, List.replicate_succ, read, hv]) hed hn
      have hnm : ¬ Accepts M next (moved p t) := by
        intro hn
        apply hm
        exact Accepts.step (by simp [moved, List.replicate_succ, read, hv]) hed hn
      obtain ⟨l, r, hlen, hchain, hlast, hr⟩ := ih next ht hns hnm
      exact ⟨next :: l, r, by simp [hlen], .cons_cons ⟨hv, hed⟩ hchain,
        by simpa using hlast, hr⟩
    | false =>
      cases hh : M.visible q marker with
      | true =>
        have hobs : read (M.visible q) (base (p+1) (t+1)) =
            read (M.visible q) (swapped (p+1) (t+1)) := by
          simp [base, swapped, read_skip_prefix _ hv, read, hv, hh]
        cases ho : read (M.visible q) (swapped (p+1) (t+1)) with
        | none =>
          exact (hs ((accepts_none ho).2 ((accepts_none (hobs.trans ho)).1 h))).elim
        | some pair =>
          exact (hs ((accepts_some ho).2 ((accepts_some (hobs.trans ho)).1 h))).elim
      | false =>
        cases ha : M.visible q a with
        | true =>
          have hobs : read (M.visible q) (base (p+1) (t+1)) =
              read (M.visible q) (moved (p+1) t) := by
            simp [base, moved, read_skip_prefix _ hv, read, hv, hh, ha,
              (show List.replicate (t+1) a = a :: List.replicate t a from List.replicate_succ)]
          cases ho : read (M.visible q) (moved (p+1) t) with
          | none =>
            exact (hm ((accepts_none ho).2 ((accepts_none (hobs.trans ho)).1 h))).elim
          | some pair =>
            exact (hm ((accepts_some ho).2 ((accepts_some (hobs.trans ho)).1 h))).elim
        | false =>
          have hra (k : Nat) : read (M.visible q) (List.replicate k a) = none := by
            induction k with
            | zero => rfl
            | succ k ih => simp [List.replicate_succ, read, ha, ih]
          have ho (w : List Letter) (hw : read (M.visible q) w = none) :
              read (M.visible q) (List.replicate (p+1) c ++ w) = none := by
            simp [read_skip_prefix _ hv, hw]
          have hb : read (M.visible q) (base (p+1) (t+1)) = none :=
            ho _ (by simp [read, hh, hv, hra])
          have hu : read (M.visible q) (swapped (p+1) (t+1)) = none :=
            ho _ (by simp [read, hh, hv, hra])
          exact (hs ((accepts_none hu).2 ((accepts_none hb).1 h))).elim

/-- A finite path can be shortened to a simple path with the same endpoints. -/
private theorem compact_chain {E : State → State → Prop} {q : State} {l : List State}
    (h : List.IsChain E (q :: l)) :
    ∃ l', List.IsChain E (q :: l') ∧ (q :: l').Nodup ∧
      (q :: l').getLast? = (q :: l).getLast? := by
  classical
  induction l generalizing q with
  | nil => exact ⟨[], h, by simp, rfl⟩
  | cons next rest ih =>
    obtain ⟨part, hpart, hnodup, hlast⟩ := ih h.tail
    by_cases hm : q ∈ next :: part
    · obtain ⟨before, after, heq⟩ := List.mem_iff_append.1 hm
      have htail : (q :: after).IsChain E := by
        rw [heq] at hpart
        exact hpart.right_of_append
      have hnd : (q :: after).Nodup := by
        rw [heq] at hnodup
        exact hnodup.of_append_right
      have he : (next :: part).getLast? = (q :: after).getLast? := by
        rw [heq, List.getLast?_append, List.getLast?_eq_some_getLast (by simp)]
        rfl
      exact ⟨after, htail, hnd, by simpa using he.symm.trans hlast⟩
    · exact ⟨next :: part, .cons_cons h.rel hpart, List.nodup_cons.2 ⟨hm, hnodup⟩,
        by simpa using hlast⟩

private theorem replay_chain {M : Automaton State} {q r : State} {l : List State}
    (h : List.IsChain (unaryEdge M) (q :: l)) (last : (q :: l).getLast? = some r)
    {t : Nat} (hr : Accepts M r (base 0 t)) : Accepts M q (base l.length t) := by
  induction l generalizing q with
  | nil =>
    have he : q = r := by simpa using last
    simpa [he] using hr
  | cons next rest ih =>
    have ht := ih h.tail (by simpa using last)
    have hv := h.rel.1
    apply Accepts.step _ h.rel.2 ht
    simp [base, List.replicate_succ, read, hv]

/-- Acceptance of the balanced witness forces an imbalanced witness once the
two illegal rearrangements are excluded and the first block is long enough. -/
theorem accepts_shorter [Fintype State] (M : Automaton State) (q : State) (p : Nat)
    (large : Fintype.card State ≤ p)
    (h : Accepts M q (base p (p+1)))
    (hs : ¬ Accepts M q (swapped p (p+1)))
    (hm : ¬ Accepts M q (moved p p)) :
    ∃ shorter < p, Accepts M q (base shorter (p+1)) := by
  obtain ⟨path, endpoint, _, hchain, hlast, haccept⟩ := forced_chain M q p p h hs hm
  obtain ⟨simple, hsimple, hnodup, hsame⟩ := compact_chain hchain
  have bound := hnodup.length_le_card
  have short : simple.length < p := by simp only [List.length_cons] at bound; omega
  exact ⟨simple.length, short, replay_chain hsimple (hsame.trans hlast) haccept⟩

/-- The reversed witness language, with the marker included in dropWhile. -/
def reverseLanguage (w : List Letter) : Prop :=
  w.count marker = 1 ∧ w.count a = w.count c ∧
    (w.takeWhile (· != marker)).all (· == c) = true ∧
    c ∈ w.dropWhile (· != marker)

theorem no_returning_recognizer [Fintype State] (M : Automaton State) (q : State) :
    ¬ ∀ w, Accepts M q w ↔ reverseLanguage w := by
  intro recognizes
  let p := Fintype.card State
  have hb : reverseLanguage (base p (p+1)) := by
    simp [base, reverseLanguage, List.count_replicate]
  have hs : ¬ reverseLanguage (swapped p (p+1)) := by
    simp [swapped, reverseLanguage]
  have hm : ¬ reverseLanguage (moved p p) := by
    simp [moved, reverseLanguage]
  obtain ⟨k, hk, haccept⟩ := accepts_shorter M q p le_rfl
    ((recognizes _).2 hb) (fun h => hs ((recognizes _).1 h))
    (fun h => hm ((recognizes _).1 h))
  have hc := ((recognizes _).1 haccept).2.1
  simp [base, List.count_replicate] at hc
  omega

end TranslucentReversal

#print axioms TranslucentReversal.forced_chain

#print axioms TranslucentReversal.accepts_shorter

#print axioms TranslucentReversal.no_returning_recognizer
