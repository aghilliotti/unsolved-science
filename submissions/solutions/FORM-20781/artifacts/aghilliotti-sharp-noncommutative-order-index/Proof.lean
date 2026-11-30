import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic

namespace InclineIndex

abbrev Edge (V : Type) := V × V

/-- An edge list can be followed between its specified endpoints. -/
inductive Walk {V : Type} : V → List (Edge V) → V → Prop
  | nil (v : V) : Walk v [] v
  | cons {u v w : V} {p : List (Edge V)} :
      Walk v p w → Walk u ((u,v) :: p) w

variable {V : Type}

theorem Walk.append {a b c : V} {p q : List (Edge V)}
    (hp : Walk a p b) (hq : Walk b q c) : Walk a (p ++ q) c := by
  induction hp with
  | nil _ => simpa using hq
  | cons hp ih => exact Walk.cons (ih hq)

/-- After moving along a prefix, its endpoint is the end of its last edge. -/
def atStep (a : V) (p : List (Edge V)) (i : Nat) : V :=
  (p.take i).foldl (fun _ e => e.2) a

theorem Walk.foldl_end {a b : V} {p : List (Edge V)}
    (h : Walk a p b) :
    p.foldl (fun _ e => e.2) a = b := by
  induction h with
  | nil => rfl
  | cons _ ih => exact ih

theorem Walk.split {a b : V} {p : List (Edge V)}
    (h : Walk a p b) (i : Nat) :
    Walk a (p.take i) (atStep a p i) ∧ Walk (atStep a p i) (p.drop i) b := by
  induction h generalizing i with
  | nil v => simpa [atStep] using And.intro (Walk.nil v) (Walk.nil v)
  | cons h ih =>
      cases i with
      | zero => exact ⟨Walk.nil _, Walk.cons h⟩
      | succ i =>
          obtain ⟨h₁, h₂⟩ := ih i
          exact ⟨Walk.cons h₁, h₂⟩

theorem atStep_zero {a : V} {p : List (Edge V)} : atStep a p 0 = a := rfl

theorem Walk.atStep_length {a b : V} {p : List (Edge V)}
    (h : Walk a p b) : atStep a p p.length = b := by
  simp [atStep, h.foldl_end]

theorem List.skipMiddle {V : Type} (p : List V) {i j : Nat} (h : i ≤ j) :
    (p.take i ++ p.drop j).Sublist p := by
  have hd : (p.drop j).Sublist (p.drop i) := by
    simpa [List.drop_drop, Nat.add_sub_of_le h] using (List.drop_sublist (j-i) (p.drop i))
  simpa only [List.take_append_drop] using hd.append_left (p.take i)

theorem shorter_modEq {l m i j : Nat} (h : i ≤ j) (hj : j ≤ m)
    (hm : i ≡ j [MOD l]) : m - j + i ≡ m [MOD l] := by
  have h₁ : m-j ≡ m-i [MOD l] := Nat.ModEq.sub_left hj (h.trans hj) hm.symm
  simpa [Nat.sub_add_cancel (h.trans hj)] using h₁.add (Nat.ModEq.refl i)

def Feasible {a b : V} (C : Finset V) (l L : Nat)
    (left right p q : List (Edge V)) (v : V) : Prop :=
  v ∈ C ∧ p.Sublist left ∧ q.Sublist right ∧
    Walk a p v ∧ Walk v q b ∧ p.length + q.length ≡ L [MOD l]

theorem exists_minimum_pair {a b : V} {C : Finset V} {l L : Nat}
    {left right : List (Edge V)}
    (h : ∃ p q v, @Feasible V a b C l L left right p q v) :
    ∃ p q v, @Feasible V a b C l L left right p q v ∧
      ∀ p' q' v', @Feasible V a b C l L left right p' q' v' →
        p.length + q.length ≤ p'.length + q'.length := by
  classical
  let ok (r : Nat) := ∃ p q v, @Feasible V a b C l L left right p q v ∧
                            p.length + q.length = r
  have he : ∃ r, ok r := by
    obtain ⟨p,q,v,hv⟩ := h
    exact ⟨_,p,q,v,hv,rfl⟩
  obtain ⟨p,q,v,hv,hl⟩ := Nat.find_spec he
  refine ⟨p,q,v,hv,?_⟩
  intro p' q' v' hv'
  rw [hl]
  exact Nat.find_min' he ⟨_,_,_,hv',rfl⟩

theorem no_prefix_repeat {a b : V} {C : Finset V} {l L : Nat}
    {left right p q : List (Edge V)} {v : V}
    (hpq : @Feasible V a b C l L left right p q v)
    (minimal : ∀ p' q' v', @Feasible V a b C l L left right p' q' v' →
                    p.length + q.length ≤ p'.length + q'.length)
    {i j : Nat} (hi : i < j) (hj : j ≤ p.length)
    (hv : atStep a p i = atStep a p j)
    (hm : i ≡ j [MOD l]) : False := by
  obtain ⟨vC,hp,hq,pWalk,qWalk,hLen⟩ := hpq
  obtain ⟨hiWalk,_⟩ := pWalk.split i
  obtain ⟨_,hjWalk⟩ := pWalk.split j
  have hjoin : Walk a (p.take i ++ p.drop j) v :=
    hiWalk.append (hv.symm ▸ hjWalk)
  have hmod : (p.take i ++ p.drop j).length + q.length ≡ L [MOD l] := by
    simp only [List.length_append, List.length_take, List.length_drop,
                 min_eq_left (hi.le.trans hj)]
    have hcomm : i + (p.length-j) = p.length-j+i := Nat.add_comm _ _
    rw [hcomm]
    exact ((shorter_modEq hi.le hj hm).add (Nat.ModEq.refl q.length)).trans hLen
  have hb := minimal _ _ _ ⟨vC,(List.skipMiddle p hi.le).trans hp,hq,hjoin,qWalk,hmod⟩
  simp only [List.length_append, List.length_take, List.length_drop,
    min_eq_left (hi.le.trans hj)] at hb
  omega

theorem no_suffix_repeat {a b : V} {C : Finset V} {l L : Nat}
    {left right p q : List (Edge V)} {v : V}
    (hpq : @Feasible V a b C l L left right p q v)
    (minimal : ∀ p' q' v', @Feasible V a b C l L left right p' q' v' →
                    p.length + q.length ≤ p'.length + q'.length)
    {i j : Nat} (hi : i < j) (hj : j ≤ q.length)
    (hv : atStep v q i = atStep v q j)
    (hm : p.length + i ≡ p.length + j [MOD l]) : False := by
  obtain ⟨vC,hp,hq,pWalk,qWalk,hLen⟩ := hpq
  obtain ⟨hiWalk,_⟩ := qWalk.split i
  obtain ⟨_,hjWalk⟩ := qWalk.split j
  have hjoin : Walk v (q.take i ++ q.drop j) b :=
    hiWalk.append (hv.symm ▸ hjWalk)
  have hmod : p.length + (q.take i ++ q.drop j).length ≡ L [MOD l] := by
    have hf := Nat.ModEq.add_left_cancel' p.length hm
    simp only [List.length_append, List.length_take, List.length_drop,
                 min_eq_left (hi.le.trans hj)]
    rw [Nat.add_comm i (q.length-j)]
    exact ((Nat.ModEq.refl p.length).add (shorter_modEq hi.le hj hf)).trans hLen
  have hb := minimal _ _ _ ⟨vC,hp,(List.skipMiddle q hi.le).trans hq,pWalk,hjoin,hmod⟩
  simp only [List.length_append, List.length_take, List.length_drop,
    min_eq_left (hi.le.trans hj)] at hb
  omega

theorem no_cross_repeat {a b : V} {C : Finset V} {l L : Nat}
    {left right p q : List (Edge V)} {v : V}
    (hpq : @Feasible V a b C l L left right p q v)
    (minimal : ∀ p' q' v', @Feasible V a b C l L left right p' q' v' →
                    p.length + q.length ≤ p'.length + q'.length)
    {i j : Nat} (hi : i ≤ p.length) (hj : j ≤ q.length) (hstrict : i < p.length+j)
    (hv : atStep a p i = atStep v q j)
    (hC : atStep a p i ∈ C)
    (hm : i ≡ p.length + j [MOD l]) : False := by
  obtain ⟨_,hp,hq,pWalk,qWalk,hLen⟩ := hpq
  obtain ⟨hiWalk,_⟩ := pWalk.split i
  obtain ⟨_,hjWalk⟩ := qWalk.split j
  have hmod : (p.take i).length + (q.drop j).length ≡ L [MOD l] := by
    simp only [List.length_take, List.length_drop, min_eq_left hi]
    have h₂ := hm.add (Nat.ModEq.refl (q.length-j))
    have h₃ : p.length + j + (q.length-j) = p.length + q.length := by omega
    rw [h₃] at h₂
    exact h₂.trans hLen
  have hb := minimal _ _ _ ⟨hC,(List.take_sublist _ _).trans hp,
    (List.drop_sublist _ _).trans hq,hiWalk,hv.symm ▸ hjWalk,hmod⟩
  simp only [List.length_take, List.length_drop, min_eq_left hi] at hb
  omega


theorem minimum_pair_bound {n : Nat} {a b : Fin n} {C : Finset (Fin n)} {l L : Nat}
    {left right p q : List (Edge (Fin n))} {v : Fin n}
    (hl : 0 < l) (hC : C.card = l)
    (hpq : @Feasible (Fin n) a b C l L left right p q v)
    (minimal : ∀ p' q' v', @Feasible (Fin n) a b C l L left right p' q' v' →
                    p.length + q.length ≤ p'.length + q'.length) :
    p.length + q.length + 1 ≤ l*l + 2*(n-l)*l := by
  classical
  let time := Fin (p.length + q.length + 1)
  let vert (t : time) := if t.val ≤ p.length then atStep a p t.val
                          else atStep v q (t.val-p.length)
  let phase (t : time) : Fin l := ⟨t.val % l, Nat.mod_lt _ hl⟩
  let side (t : time) : Bool := decide (p.length < t.val ∧ vert t ∉ C)
  let tag (t : time) := ((vert t, phase t), side t)
  let inside := (C.product (Finset.univ : Finset (Fin l))).product ({false} : Finset Bool)
  let outside := ((Finset.univ \ C).product (Finset.univ : Finset (Fin l))).product
                      (Finset.univ : Finset Bool)
  have htag (t : time) : tag t ∈ inside ∪ outside := by
    by_cases hc : vert t ∈ C
    · simp [tag, inside, side, hc]
    · simp [tag, outside, hc]
  have inj_lt (i j : time) (hij : i.val < j.val) (he : tag i = tag j) : False := by
    have hv : vert i = vert j := congrArg (fun x => x.1.1) he
    have hm : i.val ≡ j.val [MOD l] := by
      unfold Nat.ModEq
      exact congrArg (fun x : (Fin n × Fin l) × Bool => x.1.2.val) he
    by_cases hj : j.val ≤ p.length
    · have hi := hij.le.trans hj
      exact no_prefix_repeat hpq minimal hij hj (by simpa [vert,hi,hj] using hv) hm
    · by_cases hi : i.val ≤ p.length
      · have hmod : i.val ≡ p.length+(j.val-p.length) [MOD l] := by
          have e : p.length+(j.val-p.length) = j.val := by omega
          rwa [e]
        have hStrict : i.val < p.length+(j.val-p.length) := by omega
        have hjQ : j.val-p.length ≤ q.length := by have := j.isLt; omega
        by_cases hc : vert i ∈ C
        · exact no_cross_repeat hpq minimal hi hjQ hStrict
              (by simpa [vert,hi,hj] using hv) (by simpa [vert,hi] using hc) hmod
        · have hOther : vert j ∉ C := hv ▸ hc
          have hs : side i = side j := congrArg Prod.snd he
          have hn : ¬ p.length < i.val := Nat.not_lt_of_ge hi
          have hy : p.length < j.val := Nat.lt_of_not_ge hj
          simp [side, hn, hy, hOther] at hs
      · have hjQ : j.val-p.length ≤ q.length := by have := j.isLt; omega
        have hlt : i.val-p.length < j.val-p.length := by omega
        have ei : p.length+(i.val-p.length) = i.val := by omega
        have ej : p.length+(j.val-p.length) = j.val := by omega
        exact no_suffix_repeat hpq minimal hlt hjQ
            (by simpa [vert,hi,hj] using hv) (by simpa [ei,ej] using hm)
  have hinj : Function.Injective tag := by
    intro i j he
    by_contra hn
    have hv : i.val ≠ j.val := by
      intro hv
      exact hn (Fin.ext hv)
    rcases lt_or_gt_of_ne hv with h | h
    · exact inj_lt i j h he
    · exact inj_lt j i h he.symm
  have hcard : (Finset.univ : Finset time).card ≤ (inside ∪ outside).card :=
    Finset.card_le_card_of_injOn tag (fun t _ => htag t) hinj.injOn
  have hcomp : (Finset.univ \ C).card = n-l := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), hC]
    simp
  have hi : inside.card = l*l := by simp [inside,hC]
  have ho : outside.card = 2*(n-l)*l := by
    simp [outside,hcomp]
    ring
  have hc := Finset.card_union_le inside outside
  simp [hi,ho,time] at hcard hc
  omega

theorem bound_phase {n l r : Nat} (hl : 0 < l) (hln : l ≤ n)
    (hr : r+1 ≤ l*l + 2*(n-l)*l) (hm : r ≡ n*(n-1) [MOD l]) :
    r ≤ n*(n-1) := by
  let t := n-l
  have he : n = l+t := by dsimp [t]; omega
  have hn : 0 < n := by omega
  have hgap : l*l + 2*(n-l)*l ≤ n*(n-1)+l := by
    rw [show n-l=t from rfl]
    apply Int.ofNat_le.mp
    push_cast [Nat.cast_sub (Nat.succ_le_of_lt hn)]
    have hte : (n : Int) = l+t := by exact_mod_cast he
    by_cases ht : t = 0
    · simp [ht] at hte ⊢
      nlinarith
    · have htI : (1 : Int) ≤ (t : Int) := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr ht)
      nlinarith [mul_nonneg (by linarith : (0 : Int) ≤ (t : Int)) (by linarith : (0 : Int) ≤ (t : Int)-1)]
  by_contra hb
  have hpos : 0 < r-n*(n-1) := by omega
  have hsmall : r-n*(n-1) < l := by omega
  have hmod : r-n*(n-1) ≡ 0 [MOD l] := by
    simpa using (hm.sub (by omega) (Nat.le_refl _) (Nat.ModEq.refl (n*(n-1))))
  have hz : (r-n*(n-1)) % l = 0 := by simpa [Nat.ModEq] using hmod
  rw [Nat.mod_eq_of_lt hsmall] at hz
  omega


def blockRepeat {X : Type} (b : List X) : Nat → List X
  | 0 => []
  | n+1 => b ++ blockRepeat b n

theorem blockRepeat_length {X : Type} (b : List X) (m : Nat) :
    (blockRepeat b m).length = m*b.length := by
  induction m with
  | zero => simp [blockRepeat]
  | succ m ih => rw [blockRepeat,List.length_append,ih,Nat.succ_mul,Nat.add_comm]

theorem blockRepeat_sublist {X : Type} (b : List X) {i j : Nat} (h : i ≤ j) :
    (blockRepeat b i).Sublist (blockRepeat b j) := by
  induction j generalizing i with
  | zero => simp_all
  | succ j ih =>
      by_cases he : i=j+1
      · subst i
        exact List.Sublist.refl _
      · exact (ih (by omega)).trans (List.sublist_append_right _ _)

theorem repeatRotation_of_repeat {X : Type} (c : List X) (t m : Nat) :
    (blockRepeat (c.drop t ++ c.take t) m).Sublist (blockRepeat c (2*m)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
      have e : 2*(m+1)=2*m+1+1 := by omega
      rw [e]
      simp only [blockRepeat]
      simpa only [List.append_assoc] using
        (((List.drop_sublist t c).append (List.take_sublist t c)).append ih)

theorem repeat_walk {c : List (Edge V)} {v : V} (h : Walk v c v) (m : Nat) :
    Walk v (blockRepeat c m) v := by
  induction m with
  | zero => exact Walk.nil _
  | succ m ih => exact h.append ih

theorem splice_and_pad {n l L : Nat} {a b anchor : Fin n} {C : Finset (Fin n)}
    {left middle right cycle : List (Edge (Fin n))}
    (hl : 0 < l) (hln : l ≤ n) (hClen : C.card = l)
    (hLen : L ≡ n*(n-1) [MOD l])
    (hcycle : Walk anchor cycle anchor)
    (hsize : cycle.length = l)
    (hC : ∀ v ∈ C, ∃ t, v = atStep anchor cycle t)
    (hCopies : (blockRepeat cycle (2*(n*(n-1)))).Sublist middle)
    (hSplice : ∃ p q v, @Feasible (Fin n) a b C l L left right p q v) :
    ∃ w, Walk a w b ∧ w.length = n*(n-1) ∧ w.Sublist (left ++ middle ++ right) := by
  obtain ⟨p,q,v,hFeas,hMin⟩ := exists_minimum_pair hSplice
  have hb := minimum_pair_bound hl hClen hFeas hMin
  obtain ⟨hMem,hP,hQ,hWP,hWQ,hMod⟩ := hFeas
  have hk := bound_phase hl hln hb (hMod.trans hLen)
  have dvd : l ∣ n*(n-1) - (p.length+q.length) :=
    (Nat.modEq_iff_dvd' hk).mp (hMod.trans hLen)
  obtain ⟨m,hm⟩ := dvd
  have hml : m ≤ l*m := by
    simpa using Nat.mul_le_mul_right m hl
  have hmK : m ≤ n*(n-1) := by omega
  obtain ⟨t,ht⟩ := hC v hMem
  let rot := cycle.drop t ++ cycle.take t
  obtain ⟨hcL,hcR⟩ := hcycle.split t
  have hrot : Walk v rot v := by
    subst v
    exact hcR.append hcL
  have hrLen : rot.length = l := by
    simp [rot,List.length_append,List.length_drop,List.length_take]
    omega
  let w := p ++ blockRepeat rot m ++ q
  refine ⟨w,(hWP.append (repeat_walk hrot m)).append hWQ,?_,?_⟩
  · dsimp [w]
    rw [List.length_append,List.length_append,blockRepeat_length,hrLen]
    rw [Nat.mul_comm l m] at hm
    omega
  · have hh := (repeatRotation_of_repeat cycle t m).trans
        ((blockRepeat_sublist cycle (by omega : 2*m ≤ 2*(n*(n-1)))).trans hCopies)
    exact (hP.append hh).append hQ


def segment {X : Type} (p : List X) (start len : Nat) : List X :=
  (p.drop start).take len

theorem segment_length {X : Type} (p : List X) {start len : Nat}
    (h : start+len ≤ p.length) : (segment p start len).length = len := by
  simp only [segment,List.length_take,List.length_drop]
  exact min_eq_left (by omega)

theorem atStep_drop (a : V) (p : List (Edge V)) (i j : Nat) :
    atStep (atStep a p i) (p.drop i) j = atStep a p (i+j) := by
  simp [atStep,List.take_add,List.foldl_append]

theorem Walk.segment {a b : V} {p : List (Edge V)} (h : Walk a p b) (s l : Nat) :
    Walk (atStep a p s) (segment p s l) (atStep a p (s+l)) := by
  simpa only [InclineIndex.segment, atStep_drop] using ((h.split s).2.split l).1

theorem atStep_segment {a : V} {p : List (Edge V)} (s l t : Nat) (ht : t ≤ l) :
    atStep (atStep a p s) (segment p s l) t = atStep a p (s+t) := by
  have h : (segment p s l).take t = (p.drop s).take t := by
    simp [segment,List.take_take,min_eq_left ht]
  exact (congrArg (fun xs => xs.foldl (fun (_ : V) (e : Edge V) => e.2) (atStep a p s)) h).trans
    (atStep_drop a p s t)

structure BlockCycle {n : Nat} (a : Fin n) (p : List (Edge (Fin n))) (s : Nat) where
  i : Nat
  l : Nat
  pos : 0 < l
  lower : s ≤ i
  upper : i + l ≤ s + n
  closed : atStep a p i = atStep a p (i+l)
  simple : Function.Injective (fun t : Fin l => atStep a p (i+t.val))

theorem find_block_cycle {n : Nat} (a : Fin n) (p : List (Edge (Fin n))) (s : Nat) :
    Nonempty (BlockCycle a p s) := by
  classical
  let mark (j : Fin (n+1)) := atStep a p (s+j.val)
  obtain ⟨x,y,hn,he⟩ := Fintype.exists_ne_map_eq_of_card_lt mark (by simp)
  have hvne : x.val ≠ y.val := by
    intro hv
    exact hn (Fin.ext hv)
  let admissible (l : Nat) := 0 < l ∧ ∃ i, s ≤ i ∧ i+l ≤ s+n ∧
                                    atStep a p i = atStep a p (i+l)
  have hex : ∃ l, admissible l := by
    rcases lt_or_gt_of_ne hvne with hxy | hyx
    · refine ⟨y.val-x.val, by omega,s+x.val, by omega, ?_, ?_⟩
      · have := y.isLt
        omega
      · have hxy' : s+x.val+(y.val-x.val) = s+y.val := by omega
        rwa [hxy']
    · refine ⟨x.val-y.val, by omega,s+y.val, by omega, ?_, ?_⟩
      · have := x.isLt
        omega
      · have hyx' : s+y.val+(x.val-y.val) = s+x.val := by omega
        rw [hyx']
        exact he.symm
  obtain ⟨hpos,i,hi,hup,hclosed⟩ := Nat.find_spec hex
  refine ⟨⟨i,Nat.find hex,hpos,hi,hup,hclosed,?_⟩⟩
  intro u v huv
  by_contra hne
  have hval : u.val ≠ v.val := by
    intro h
    exact hne (Fin.ext h)
  have huv_lt (u v : Fin (Nat.find hex)) (hh : u.val < v.val)
      (he : atStep a p (i+u.val) = atStep a p (i+v.val)) : False := by
    have hOK : admissible (v.val-u.val) := by
      refine ⟨by omega,i+u.val,by omega,?_,?_⟩
      · have := v.isLt
        omega
      · have he' : i+u.val+(v.val-u.val) = i+v.val := by omega
        rwa [he']
    have hmin := Nat.find_min' hex hOK
    have := v.isLt
    omega
  rcases lt_or_gt_of_ne hval with h | h
  · exact huv_lt u v h huv
  · exact huv_lt v u h huv.symm


theorem Walk.edge_at {a b : V} {p : List (Edge V)} (h : Walk a p b)
    (i : Nat) (hi : i < p.length) :
    p[i] = (atStep a p i, atStep a p (i+1)) := by
  induction h generalizing i with
  | nil => simp at hi
  | cons hp ih =>
      cases i with
      | zero => rfl
      | succ i =>
          have hh := ih i (by simpa using hi)
          exact hh

theorem segment_agrees {n : Nat} {a b : V} {p : List (Edge V)} (h : Walk a p b)
    {s t : Nat} (hs : s+n ≤ p.length) (ht : t+n ≤ p.length)
    (hsame : ∀ j ≤ n, atStep a p (s+j) = atStep a p (t+j)) :
    segment p s n = segment p t n := by
  apply List.ext_getElem
  · rw [segment_length p hs, segment_length p ht]
  · intro i hi hj
    have hn : i < n := by rw [segment_length p hs] at hi; exact hi
    simp only [segment,List.getElem_take,List.getElem_drop]
    rw [h.edge_at (s+i) (by omega), h.edge_at (t+i) (by omega)]
    rw [show s+i+1=s+(i+1) by omega, show t+i+1=t+(i+1) by omega,
      hsame i (by omega),hsame (i+1) (by omega)]

theorem same_segment_before {X : Type} (p : List X) {s l t : Nat}
    (h : s+l ≤ t) : segment (p.take t) s l = segment p s l := by
  simp [segment,List.drop_take,List.take_take,min_eq_left (by omega : l ≤ t-s)]

theorem repeat_sublist_of_intervals {X : Type} (p c : List X) (starts : List Nat)
    (base : Nat)
    (ord : starts.Pairwise (fun i j => i+c.length ≤ j))
    (fits : ∀ s ∈ starts, base ≤ s ∧ segment p s c.length = c) :
    (blockRepeat c starts.length).Sublist (p.drop base) := by
  induction starts generalizing base with
  | nil => exact List.nil_sublist _
  | cons s tail ih =>
      obtain ⟨horder,htail⟩ := List.pairwise_cons.mp ord
      obtain ⟨hbase,hseg⟩ := fits s (by simp)
      have herd : (blockRepeat c tail.length).Sublist (p.drop (s+c.length)) :=
        ih _ htail fun i hi => ⟨horder i hi,(fits i (by simp [hi])).2⟩
      have hdrop : (p.drop (s+c.length)) = (p.drop s).drop c.length := by
        rw [List.drop_drop]
      rw [hdrop] at herd
      have hfull : (c ++ blockRepeat c tail.length).Sublist (p.drop s) := by
        have hh := herd.append_left ((p.drop s).take c.length)
        rwa [List.take_append_drop, ←show c = (p.drop s).take c.length from hseg.symm] at hh
      have hsmall : (p.drop s).Sublist (p.drop base) := by
        simpa [List.drop_drop, Nat.add_sub_of_le hbase] using
          (List.drop_sublist (s-base) (p.drop base))
      exact hfull.trans hsmall


abbrev CycleTag (n : Nat) := Fin (n+1) × (Fin (n+1) → Fin n) × Fin n

theorem ordered_walk_upper (n : Nat) (hn : 2 ≤ n) :
    ∃ d > 0, ∀ (a b : Fin n) (p : List (Edge (Fin n))),
      p.length = n*(n-1)+d → Walk a p b →
      ∃ w, Walk a w b ∧ w.length = n*(n-1) ∧ w.Sublist p := by
  classical
  let k := n*(n-1)
  let B := Fintype.card (CycleTag n) * (2*k+1) + 1
  let d := (B*n)*n.factorial
  have hN : 0 < n := by omega
  have hk : 0 < k := Nat.mul_pos hN (by omega)
  have hB : 0 < B := by simp [B]
  refine ⟨d, Nat.mul_pos (Nat.mul_pos hB hN) (Nat.factorial_pos n),?_⟩
  intro a b p hLen hWalk
  have hBound : B*n ≤ p.length := by
    have hD : B*n ≤ d := by
      dsimp [d]
      simpa using (Nat.mul_le_mul_left (B*n) (Nat.factorial_pos n))
    rw [hLen]
    omega
  let cycleOf (i : Fin B) := Classical.choice (find_block_cycle a p (i.val*n))
  have lBound (i : Fin B) : (cycleOf i).l ≤ n := by
    have h₁ := (cycleOf i).lower
    have h₂ := (cycleOf i).upper
    omega
  let tag (i : Fin B) : CycleTag n :=
    (⟨(cycleOf i).l, by have := lBound i; omega⟩,
      (fun j => atStep a p ((cycleOf i).i+j.val)),
      ⟨(cycleOf i).i % (cycleOf i).l,
       (Nat.mod_lt _ (cycleOf i).pos).trans_le (lBound i)⟩)
  obtain ⟨chosen,hChosen⟩ :=
    Fintype.exists_lt_card_fiber_of_mul_lt_card tag
      (n := 2*k+1) (by simp [B])
  let members := Finset.univ.filter fun i : Fin B => tag i = chosen
  have hMembers : 2*k+1 < members.card := hChosen
  let ith (i : Fin (2*k+2)) : Fin B :=
    members.orderEmbOfFin rfl ⟨i.val, i.isLt.trans_le (by omega : 2*k+2 ≤ members.card)⟩
  have hTag (i : Fin (2*k+2)) : tag (ith i) = chosen := by
    have hh := members.orderEmbOfFin_mem rfl
        ⟨i.val, i.isLt.trans_le (by omega : 2*k+2 ≤ members.card)⟩
    exact (Finset.mem_filter.mp hh).2
  let idx0 : Fin (2*k+2) := ⟨0, by omega⟩
  let idxLast : Fin (2*k+2) := ⟨2*k+1, by omega⟩
  let start (i : Fin (2*k+2)) := (cycleOf (ith i)).i
  let ell := (cycleOf (ith idx0)).l
  have lPos : 0 < ell := (cycleOf (ith idx0)).pos
  have lLe : ell ≤ n := lBound _
  have hMatch (i : Fin (2*k+2)) : tag (ith idx0) = tag (ith i) :=
    (hTag idx0).trans (hTag i).symm
  have ell_same (i : Fin (2*k+2)) : (cycleOf (ith i)).l = ell :=
    (congrArg (fun t : CycleTag n => t.1.val) (hMatch i)).symm
  have hSame (i : Fin (2*k+2)) (u : Nat) (hu : u ≤ n) :
      atStep a p (start idx0+u) = atStep a p (start i+u) :=
    congrArg (fun t : CycleTag n => t.2.1 ⟨u, by omega⟩) (hMatch i)
  have hPhase (i : Fin (2*k+2)) : start idx0 ≡ start i [MOD ell] := by
    have e := congrArg (fun t : CycleTag n => t.2.2.val) (hMatch i)
    change start idx0 % ell = start i % (cycleOf (ith i)).l at e
    simpa only [Nat.ModEq,ell_same i] using e
  have hStarts (i : Fin (2*k+2)) : start i + ell ≤ p.length := by
    have hUp := (cycleOf (ith i)).upper
    rw [ell_same i] at hUp
    have hmul := Nat.mul_le_mul_right n (Nat.succ_le_of_lt (ith i).isLt)
    rw [Nat.succ_mul] at hmul
    exact (hUp.trans hmul).trans hBound
  have hSep (i j : Fin (2*k+2)) (hij : i.val < j.val) : start i+ell ≤ start j := by
    have ht : ith i < ith j := (members.orderEmbOfFin rfl).strictMono hij
    have hUp := (cycleOf (ith i)).upper
    rw [ell_same i] at hUp
    have hmul := Nat.mul_le_mul_right n (Nat.succ_le_of_lt ht)
    rw [Nat.succ_mul] at hmul
    exact hUp.trans (hmul.trans (cycleOf (ith j)).lower)
  let first := start idx0
  let last := start idxLast
  let anchor := atStep a p first
  let C := Finset.univ.image fun j : Fin ell => atStep a p (first+j.val)
  have hClen : C.card = ell := by
    unfold C
    rw [Finset.card_image_of_injective _
      (cycleOf (ith idx0)).simple]
    simp only [Finset.card_univ,Fintype.card_fin]
    rfl
  let c := segment p first ell
  have hCsize : c.length = ell := segment_length p (hStarts idx0)
  have hcWalk : Walk anchor c anchor := by
    have hh := hWalk.segment first ell
    have he : atStep a p first = atStep a p (first+ell) := (cycleOf (ith idx0)).closed
    change Walk (atStep a p first) (segment p first ell) (atStep a p first)
    simpa only [←he] using hh
  have hCrot (v : Fin n) (hv : v ∈ C) : ∃ t, v = atStep anchor c t := by
    obtain ⟨t,_,he⟩ := Finset.mem_image.mp hv
    refine ⟨t.val,he.symm.trans ?_⟩
    exact (atStep_segment first ell t.val (Nat.le_of_lt t.isLt)).symm
  have hSameWord (i : Fin (2*k+2)) : segment p (start i) ell = c :=
    (segment_agrees hWalk (hStarts idx0) (hStarts i)
      (fun u hu => hSame i u (hu.trans lLe))).symm
  let left := p.take (first+ell)
  let mid := segment p (first+ell) (last-(first+ell))
  let right := p.drop last
  have hsep : first+ell ≤ last := hSep idx0 idxLast (by dsimp [idx0,idxLast]; omega)
  have hpp : left ++ mid ++ right = p := by
    change p.take (first+ell) ++ segment p (first+ell) (last-(first+ell)) ++ p.drop last = p
    simp only [segment, ←List.take_add, Nat.add_sub_of_le hsep, List.take_append_drop]
  have hSplice : ∃ x y v, @Feasible (Fin n) a b C ell p.length left right x y v := by
    have hMem : anchor ∈ C := by
      apply Finset.mem_image.mpr
      refine ⟨⟨0,lPos⟩,Finset.mem_univ _,?_⟩
      simp [anchor]
    have hPref : (p.take first).Sublist left := by
      have hhh := List.take_sublist first left
      simpa [left,List.take_take,min_eq_left (by omega : first ≤ first+ell)] using hhh
    have hLast : atStep a p last = anchor := by
      simpa [last,anchor] using (hSame idxLast 0 (by omega)).symm
    have hh := hWalk.split last
    have hMod : (p.take first).length + right.length ≡ p.length [MOD ell] := by
      have hb : last ≤ p.length := by have := hStarts idxLast; dsimp [last]; omega
      simp only [right,List.length_drop,List.length_take,min_eq_left (Nat.le_trans (by omega : first ≤ last) hb)]
      rw [Nat.add_comm first]
      exact shorter_modEq (by omega) hb (hPhase idxLast)
    exact ⟨p.take first,right,anchor,hMem,hPref,List.Sublist.refl _,
      (hWalk.split first).1,hLast ▸ hh.2,hMod⟩
  let inner (j : Fin (2*k)) : Fin (2*k+2) := ⟨j.val+1, by have := j.isLt; omega⟩
  let listStarts := List.ofFn fun j : Fin (2*k) => start (inner j)
  have hOrd : listStarts.Pairwise (fun i j => i+c.length ≤ j) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [listStarts,List.length_ofFn] at hi hj
    simpa [listStarts,hCsize] using hSep (inner ⟨i,hi⟩) (inner ⟨j,hj⟩) (by
      dsimp [inner]
      omega)
  have hFit : ∀ s ∈ listStarts, first+ell ≤ s ∧ segment (p.take last) s c.length = c := by
    intro s hs
    obtain ⟨i,hi⟩ := List.mem_ofFn.mp hs
    subst s
    have hleft := hSep idx0 (inner i) (by dsimp [idx0,inner]; omega)
    have hright := hSep (inner i) idxLast (by dsimp [inner,idxLast]; have := i.isLt; omega)
    exact ⟨hleft, by rw [hCsize, same_segment_before p hright, hSameWord]⟩
  have hCopies : (blockRepeat c (2*k)).Sublist mid := by
    have hh := repeat_sublist_of_intervals (p.take last) c listStarts (first+ell) hOrd hFit
    simpa [listStarts,mid,segment,List.drop_take] using hh
  have hLMod : p.length ≡ k [MOD ell] := by
    have hdvd : ell ∣ d := dvd_mul_of_dvd_right (Nat.dvd_factorial lPos lLe) _
    have hDm : d ≡ 0 [MOD ell] := by simp [Nat.ModEq,Nat.mod_eq_zero_of_dvd hdvd]
    rw [hLen]
    simpa [k] using (Nat.ModEq.refl k).add hDm
  obtain ⟨w,hw1,hw2,hw3⟩ :=
    splice_and_pad lPos lLe hClen hLMod hcWalk hCsize hCrot hCopies hSplice
  exact ⟨w,hw1,hw2,hpp ▸ hw3⟩


open scoped BigOperators

section InclineAlgebra

variable {R : Type} [Semiring R]

def Below (x y : R) : Prop := x+y=y

theorem below_refl (idem : ∀ x : R, x+x=x) (x : R) : Below x x := idem x

theorem below_trans {x y z : R} (hxy : Below x y) (hyz : Below y z) :
    Below x z := by
  unfold Below at *
  rw [←hyz, ←add_assoc, hxy]

theorem below_mul_left (a : R) {x y : R} (h : Below x y) :
    Below (a*x) (a*y) := by
  unfold Below at *
  rw [←mul_add,h]

theorem below_mul_right (a : R) {x y : R} (h : Below x y) :
    Below (x*a) (y*a) := by
  unfold Below at *
  rw [←add_mul,h]

theorem below_zero (x : R) : Below 0 x := zero_add x

theorem below_add_of_idem (idem : ∀ x : R, x+x=x) (x y : R) :
    Below x (x+y) := by
  unfold Below
  rw [←add_assoc, idem]

theorem sum_below {α : Type} (f : α → R) (S : Finset α) (z : R)
    (h : ∀ a ∈ S, Below (f a) z) :
    Below (∑ a ∈ S, f a) z := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using below_zero z
  | insert a S ha ih =>
      rw [Finset.sum_insert ha]
      unfold Below
      rw [add_assoc, ih (fun i hi => h i (Finset.mem_insert_of_mem hi))]
      exact h a (Finset.mem_insert_self a S)

theorem single_below_sum {α : Type} (idem : ∀ x : R, x+x=x)
    (f : α → R) (S : Finset α) {x : α} (hx : x ∈ S) :
    Below (f x) (∑ y ∈ S, f y) := by
  classical
  rw [←Finset.insert_erase hx,Finset.sum_insert (Finset.notMem_erase x S)]
  exact below_add_of_idem idem _ _

def weight (A : V → V → R) (p : List (Edge V)) : R :=
  (p.map fun e => A e.1 e.2).prod

theorem weight_sublist (top : ∀ x : R, Below x 1)
    (idem : ∀ x : R, x+x=x) (A : V → V → R) {p q : List (Edge V)}
    (h : p.Sublist q) : Below (weight A q) (weight A p) := by
  induction h with
  | slnil => exact below_refl idem _
  | cons e h ih =>
      simp only [weight,List.map_cons,List.prod_cons] at *
      exact below_trans (by simpa using below_mul_right _ (top (A e.1 e.2))) ih
  | cons_cons e h ih =>
      simp only [weight,List.map_cons,List.prod_cons] at *
      exact below_mul_left _ ih

variable [Fintype V] [DecidableEq V]

def matrixPower (A : V → V → R) : Nat → V → V → R
  | 0, a, b => if a=b then 1 else 0
  | t+1, a, b => ∑ v, A a v * matrixPower A t v b

theorem weight_below_power (idem : ∀ x : R, x+x=x)
    (A : V → V → R) {a b : V} {p : List (Edge V)} (h : Walk a p b) :
    Below (weight A p) (matrixPower A p.length a b) := by
  induction h with
  | nil v => simpa [weight,matrixPower] using below_refl idem (1:R)
  | @cons u v w p hh ih =>
      simp only [weight,List.map_cons,List.prod_cons,List.length_cons,matrixPower]
      exact below_trans (below_mul_left _ ih)
        (single_below_sum idem (fun j => A u j * matrixPower A p.length j w) Finset.univ (Finset.mem_univ v))

theorem mul_power_below (A : V → V → R) (t : Nat) (a b : V) (z target : R)
    (h : ∀ p, Walk a p b → p.length = t → Below (z*weight A p) target) :
    Below (z*matrixPower A t a b) target := by
  induction t generalizing a z with
  | zero =>
      by_cases hb : a=b
      · subst b
        simpa [matrixPower,weight] using h [] (Walk.nil _) rfl
      · simp [matrixPower,hb,below_zero]
  | succ t ih =>
      simp only [matrixPower,Finset.mul_sum]
      apply sum_below
      intro v _
      rw [←mul_assoc]
      apply ih
      intro p hp hl
      have hh := h ((a,v)::p) (Walk.cons hp) (by simp [hl])
      simpa [weight,mul_assoc] using hh

theorem all_incline_upper {n : Nat} (hn : 2 ≤ n) (idem : ∀ x : R, x+x=x)
    (top : ∀ x : R, Below x 1) :
    ∃ d > 0, ∀ (A : Fin n → Fin n → R) (a b : Fin n),
      Below (matrixPower A (n*(n-1)+d) a b) (matrixPower A (n*(n-1)) a b) := by
  obtain ⟨d,hd,hAll⟩ := ordered_walk_upper n hn
  refine ⟨d,hd,?_⟩
  intro A a b
  have hh := mul_power_below A (n*(n-1)+d) a b 1 (matrixPower A (n*(n-1)) a b) (by
    intro p hp hl
    obtain ⟨w,hw,hlen,hsub⟩ := hAll a b p hl hp
    have hnext := weight_below_power idem A hw
    rw [hlen] at hnext
    simpa using below_trans (weight_sublist top idem A hsub) hnext)
  simpa using hh

end InclineAlgebra


section SharpnessWords

variable {n : Nat}

def advance (x : Fin n) : Fin n :=
  if h : x.val+1<n then ⟨x.val+1,h⟩ else ⟨0,Nat.zero_lt_of_lt x.isLt⟩

def distance (x y : Fin n) : Nat :=
  if x.val ≤ y.val then y.val-x.val else n-x.val+y.val

theorem advance_ne (hn : 2 ≤ n) (x : Fin n) : advance x ≠ x := by
  intro he
  have hh := congrArg Fin.val he
  unfold advance at hh
  split at hh <;> simp at hh
  omega

theorem distance_self (x : Fin n) : distance x x = 0 := by simp [distance]

theorem distance_forward (x y : Fin n) :
    distance x y ≤ distance (advance x) y + 1 := by
  unfold advance
  split <;> unfold distance <;> simp only <;> split_ifs <;> omega

theorem advance_mod (x : Fin n) : x.val+1 ≡ (advance x).val [MOD n] := by
  unfold advance
  split
  · exact Nat.ModEq.refl _
  · have he : x.val+1=n := by have := x.isLt; omega
    simp [Nat.ModEq,he]

theorem distance_mod (x y : Fin n) : x.val+distance x y ≡ y.val [MOD n] := by
  unfold distance
  split
  · rw [Nat.add_sub_of_le (by assumption)]
  · have he : x.val+(n-x.val+y.val) = n+y.val := by have := x.isLt; omega
    rw [he]
    simp [Nat.ModEq]

def followsCycle (p : List (Edge (Fin n))) : Prop :=
  ∀ e ∈ p, e.2=e.1 ∨ e.2=advance e.1

def marks (p : List (Edge (Fin n))) : List (Fin n) :=
  (p.filter fun e => e.1 == e.2).map Prod.fst

def advancing (p : List (Edge (Fin n))) : Nat :=
  p.length - (marks p).length

theorem followsCycle_sublist {p q : List (Edge (Fin n))}
    (hs : q.Sublist p) (hp : followsCycle p) : followsCycle q :=
  fun e he => hp e (hs.subset he)

theorem marks_sublist {p q : List (Edge (Fin n))} (h : q.Sublist p) :
    (marks q).Sublist (marks p) := by
  exact (h.filter _).map _

theorem advancing_add_marks (p : List (Edge (Fin n))) :
    advancing p + (marks p).length = p.length := by
  have h : (marks p).length ≤ p.length := by
    simpa [marks] using (List.length_filter_le (p := fun e : Edge (Fin n) => e.1 == e.2) (l := p))
  unfold advancing
  omega

theorem advancing_cons (a b : Fin n) (p : List (Edge (Fin n))) :
    advancing ((a,b)::p) = advancing p + (if a=b then 0 else 1) := by
  have h := advancing_add_marks p
  by_cases he : a=b
  · subst b
    simp [advancing,marks]
  · simp [advancing,marks,he] at h ⊢
    omega

theorem Walk.cycle_mod {a b : Fin n} {p : List (Edge (Fin n))}
    (h : Walk a p b) (hgood : followsCycle p) :
    a.val + advancing p ≡ b.val [MOD n] := by
  induction h with
  | nil v => simpa [advancing,marks] using Nat.ModEq.refl v.val
  | @cons u v w p htail ih =>
      have hs := ih (fun e he => hgood e (by simp [he]))
      have hstep := hgood (u,v) (by simp)
      by_cases he : u=v
      · subst v
        simpa [advancing_cons] using hs
      · obtain h | hv := hstep
        · exact False.elim (he h.symm)
        · rw [advancing_cons,ite_eq_right he]
          change v = advance u at hv
          have hh : u.val + 1 ≡ v.val [MOD n] := by rw [hv]; exact advance_mod u
          have hj := (hh.add (Nat.ModEq.refl (advancing p))).trans hs
          simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hj

def necessary (a b : Fin n) : List (Fin n) → Nat
  | [] => distance a b
  | v::tail => distance a v + necessary v b tail

theorem necessary_forward (a b : Fin n) (ls : List (Fin n)) :
    necessary a b ls ≤ necessary (advance a) b ls + 1 := by
  cases ls with
  | nil => exact distance_forward a b
  | cons v ls =>
    have h := distance_forward a v
    simp [necessary]
    omega

theorem Walk.necessary_steps {a b : Fin n} {p : List (Edge (Fin n))}
    (h : Walk a p b) (hgood : followsCycle p) :
    necessary a b (marks p) ≤ advancing p := by
  induction h with
  | nil v => simp [necessary,marks,advancing,distance]
  | @cons u v w p ht ih =>
      have hs := ih (fun e he => hgood e (by simp [he]))
      have hstep := hgood (u,v) (by simp)
      rw [advancing_cons]
      by_cases he : u=v
      · subst v
        simp [marks,necessary,distance] at hs ⊢
        exact hs
      · simp only [ite_eq_right he]
        have hv : v=advance u := hstep.resolve_left (Ne.symm he)
        have hmarks : marks ((u,v)::p) = marks p := by simp [marks,he]
        rw [hmarks]
        exact (necessary_forward u w (marks p)).trans (by rw [←hv]; omega)

def travel (a : Fin n) : Nat → List (Edge (Fin n))
  | 0 => []
  | t+1 => (a,advance a) :: travel (advance a) t

def arrive (a : Fin n) : Nat → Fin n
  | 0 => a
  | t+1 => arrive (advance a) t

theorem travel_walk (a : Fin n) (t : Nat) : Walk a (travel a t) (arrive a t) := by
  induction t generalizing a with
  | zero => exact Walk.nil _
  | succ t ih => exact Walk.cons (ih _)

theorem travel_length (a : Fin n) (t : Nat) : (travel a t).length = t := by
  induction t generalizing a with
  | zero => rfl
  | succ t ih => simp [travel,ih]

theorem travel_good (a : Fin n) (t : Nat) : followsCycle (travel a t) := by
  induction t generalizing a with
  | zero => simp [travel,followsCycle]
  | succ t ih =>
      intro e he
      simp only [travel,List.mem_cons] at he
      rcases he with he | he
      · subst e
        exact Or.inr rfl
      · exact ih _ e he

theorem travel_marks (hn : 2 ≤ n) (a : Fin n) (t : Nat) : marks (travel a t) = [] := by
  induction t generalizing a with
  | zero => rfl
  | succ t ih =>
    have he := Ne.symm (advance_ne hn a)
    have hh : marks (travel a (t+1)) = marks (travel (advance a) t) := by
      simp [travel,marks,he]
    exact hh.trans (ih _)

theorem arrive_dist (hn : 2 ≤ n) (a b : Fin n) : arrive a (distance a b) = b := by
  have hm := (travel_walk a (distance a b)).cycle_mod (travel_good a (distance a b))
  have hcnt : advancing (travel a (distance a b)) = distance a b := by
    simp [advancing,travel_marks hn,travel_length]
  rw [hcnt] at hm
  have he := (distance_mod a b).symm.trans hm
  apply Fin.ext
  unfold Nat.ModEq at he
  rw [Nat.mod_eq_of_lt b.isLt,Nat.mod_eq_of_lt (arrive a (distance a b)).isLt] at he
  exact he.symm

theorem marks_append (p q : List (Edge (Fin n))) : marks (p++q)=marks p++marks q := by
  simp [marks]

def itinerary (a b : Fin n) : List (Fin n) → List (Edge (Fin n))
  | [] => travel a (distance a b)
  | v::tail => travel a (distance a v) ++ (v,v) :: itinerary v b tail

theorem itinerary_walk (hn : 2 ≤ n) (a b : Fin n) (ls : List (Fin n)) :
    Walk a (itinerary a b ls) b := by
  induction ls generalizing a with
  | nil =>
    have hh := travel_walk a (distance a b)
    rw [arrive_dist hn a b] at hh
    exact hh
  | cons v ls ih =>
    have hx := travel_walk a (distance a v)
    rw [arrive_dist hn a v] at hx
    exact hx.append (Walk.cons (ih v))

theorem itinerary_length (a b : Fin n) (ls : List (Fin n)) :
    (itinerary a b ls).length = necessary a b ls + ls.length := by
  induction ls generalizing a with
  | nil => simp [itinerary,necessary,travel_length]
  | cons v ls ih =>
      simp [itinerary,necessary,travel_length,ih]
      omega

theorem itinerary_marks (hn : 2 ≤ n) (a b : Fin n) (ls : List (Fin n)) :
    marks (itinerary a b ls) = ls := by
  induction ls generalizing a with
  | nil => simp [itinerary,travel_marks hn]
  | cons v ls ih =>
    rw [itinerary,marks_append,travel_marks hn,List.nil_append]
    have hh : marks ((v,v)::itinerary v b ls) = v::marks (itinerary v b ls) := by
      simp [marks]
    rw [hh,ih]

theorem itinerary_good (a b : Fin n) (ls : List (Fin n)) : followsCycle (itinerary a b ls) := by
  induction ls generalizing a with
  | nil => exact travel_good _ _
  | cons v ls ih =>
    intro e he
    simp only [itinerary,List.mem_append,List.mem_cons] at he
    rcases he with he | he | he
    · exact travel_good _ _ e he
    · subst e
      exact Or.inl rfl
    · exact ih _ e he


def origin (hn : 2 ≤ n) : Fin n := ⟨0,by omega⟩

def descending : (m : Nat) → m < n → List (Fin n)
  | 0,_ => []
  | m+1,h => ⟨m+1,h⟩ :: descending m (by omega)

theorem descending_length (m : Nat) (h : m < n) :
    (descending m h).length = m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [descending,ih]

theorem descending_cost_aux (hn : 2 ≤ n) (m : Nat) (hm : m+1 < n) :
    necessary (⟨m+1,hm⟩ : Fin n) (origin hn) (descending m (by omega : m<n)) =
      (m+1)*(n-1) := by
  induction m with
  | zero => simp [descending,necessary,distance,origin]
  | succ m ih =>
    have he : distance (⟨m+1+1,hm⟩ : Fin n) ⟨m+1,by omega⟩ = n-1 := by
      simp [distance]
      omega
    change distance (⟨m+1+1,hm⟩ : Fin n) ⟨m+1,by omega⟩ +
      necessary ⟨m+1,by omega⟩ (origin hn) (descending m (by omega : m<n)) =
      (m+1+1)*(n-1)
    rw [he,ih (by omega)]
    simp only [Nat.add_mul,one_mul]
    omega

theorem descending_cost (hn : 2 ≤ n) :
    necessary (origin hn) (origin hn) (descending (n-1) (by omega : n-1<n)) =
      n*(n-1) := by
  have h₁ : n-1 = n-2+1 := by omega
  conv_lhs => enter [3,1]; rw [h₁]
  change distance (origin hn) ⟨n-2+1,by omega⟩ +
    necessary (⟨n-2+1,by omega⟩ : Fin n) (origin hn)
      (descending (n-2) (by omega : n-2<n)) = n*(n-1)
  rw [descending_cost_aux hn (n-2) (by omega)]
  have hd : distance (origin hn) ⟨n-2+1,by omega⟩ = n-1 := by
    simp [distance,origin]
    omega
  rw [hd, Nat.add_comm (n-1), ←Nat.succ_mul]
  congr 1
  omega

theorem sharp_residue (hn : 2 ≤ n) :
    (n*(n-1)-1)%n = n-1 := by
  have he : n*(n-1)-1 = (n-1)+n*(n-2) := by
    have h : n-1 = (n-2)+1 := by omega
    have ht : n*(n-1) = n*(n-2)+n := by
      conv_lhs => rw [h,Nat.mul_succ]
    omega
  rw [he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

theorem ordered_walk_lower (n : Nat) (hn : 2 ≤ n) (d : Nat) (hd : 0 < d) :
    ∃ (a b : Fin n) (p : List (Edge (Fin n))),
      Walk a p b ∧ p.length = n*(n-1)-1+d ∧
      ∀ q, Walk a q b → q.length = n*(n-1)-1 → q.Sublist p → False := by
  let h := n*(n-1)-1
  let z := origin hn
  by_cases hdvd : n ∣ d
  · have hdn : n ≤ d := Nat.le_of_dvd hd hdvd
    let ls := descending (n-1) (by omega : n-1<n)
    let base := itinerary z z ls
    let tail := travel z (d-n)
    have htm : d-n ≡ 0 [MOD n] := by
      have hdM := Nat.modEq_zero_iff_dvd.mpr hdvd
      have hnM := Nat.modEq_zero_iff_dvd.mpr (dvd_refl n)
      simpa using hdM.sub hdn (Nat.le_refl 0) hnM
    have hBase := itinerary_walk hn z z ls
    have hTail : Walk z tail z := by
      have hh := travel_walk z (d-n)
      have hm := hh.cycle_mod (travel_good z (d-n))
      have hadv : advancing tail = d-n := by simp [advancing,tail,travel_marks hn,travel_length]
      change z.val + advancing tail ≡ (arrive z (d-n)).val [MOD n] at hm
      rw [hadv] at hm
      have ep : arrive z (d-n) = z := by
        apply Fin.ext
        have e : (arrive z (d-n)).val ≡ 0 [MOD n] :=
          (by simpa [z,origin] using hm.symm : (arrive z (d-n)).val ≡ d-n [MOD n]).trans htm
        unfold Nat.ModEq at e
        rw [Nat.mod_eq_of_lt (arrive z (d-n)).isLt,Nat.zero_mod] at e
        exact e
      rwa [ep] at hh
    let p := base++tail
    have hls : ls.length = n-1 := descending_length _ _
    have hcost : necessary z z ls = n*(n-1) := descending_cost hn
    have hv := itinerary_length z z ls
    have hlen : p.length = h+d := by
      simp only [p,List.length_append,base,hv,hls,hcost,tail,travel_length]
      have hk : 0 < n*(n-1) := Nat.mul_pos (by omega) (by omega)
      dsimp [h]
      omega
    refine ⟨z,z,p,hBase.append hTail,hlen,?_⟩
    intro q hq hqL hqSub
    change q.length=h at hqL
    have hgood : followsCycle p := by
      intro e he
      rcases List.mem_append.mp he with he | he
      · exact itinerary_good z z ls e he
      · exact travel_good z (d-n) e he
    have hqGood := followsCycle_sublist hqSub hgood
    have hv := hq.cycle_mod hqGood
    have hAdv0 : advancing q % n = 0 := by simpa [Nat.ModEq,z,origin] using hv
    have hlsEq : marks p = ls := by
      simp [p,base,tail,marks_append,itinerary_marks hn,travel_marks hn]
    have hMarkSub := marks_sublist hqSub
    rw [hlsEq] at hMarkSub
    have hMarkLe := hMarkSub.length_le
    rw [hls] at hMarkLe
    have hMarkExact : (marks q).length = n-1 := by
      have hmod := congrArg (fun x : Nat => x%n) (advancing_add_marks q)
      rw [hqL,sharp_residue hn] at hmod
      rw [Nat.add_mod,hAdv0,zero_add,Nat.mod_mod,
        Nat.mod_eq_of_lt (by omega : (marks q).length < n)] at hmod
      exact hmod
    have hMarkEq := hMarkSub.eq_of_length (hMarkExact.trans hls.symm)
    have hmin := hq.necessary_steps hqGood
    rw [hMarkEq,hcost] at hmin
    have hl := advancing_add_marks q
    dsimp [h] at hqL
    omega
  · let p := travel z (h+d)
    let b := arrive z (h+d)
    have hW := travel_walk z (h+d)
    have hGood := travel_good z (h+d)
    have hMarks : marks p = [] := travel_marks hn _ _
    refine ⟨z,b,p,hW,travel_length _ _,?_⟩
    intro q hq hqL hs
    change q.length=h at hqL
    have hms := marks_sublist hs
    rw [hMarks] at hms
    have hqm : marks q = [] := by simpa using hms
    have hc₁ : advancing p = h+d := by simp [advancing,hMarks,p,travel_length]
    have hc₂ : advancing q = h := by simp [advancing,hqm,hqL]
    have hm₁ := hW.cycle_mod hGood
    have hm₂ := hq.cycle_mod (followsCycle_sublist hs hGood)
    rw [hc₁] at hm₁
    rw [hc₂] at hm₂
    have he : h + d ≡ h+0 [MOD n] := by
      simpa [z,origin] using hm₁.trans hm₂.symm
    exact hdvd (Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_left_cancel' h he))

end SharpnessWords


/-- Upward closed languages for ordered subsequence containment. -/
structure UpLanguage (E : Type) where
  accepts : List E → Prop
  upward : ∀ {w w'}, w.Sublist w' → accepts w → accepts w'

namespace UpLanguage

variable {E : Type}

@[ext] theorem ext {X Y : UpLanguage E} (h : ∀ w, X.accepts w ↔ Y.accepts w) :
    X=Y := by
  cases X
  cases Y
  congr
  funext w
  exact propext (h w)

def empty : UpLanguage E := ⟨fun _ => False,by aesop⟩
def full : UpLanguage E := ⟨fun _ => True,by aesop⟩

def union (X Y : UpLanguage E) : UpLanguage E where
  accepts w := X.accepts w ∨ Y.accepts w
  upward h := fun r => r.elim (fun hr => Or.inl (X.upward h hr))
                             (fun hr => Or.inr (Y.upward h hr))

def concatenate (X Y : UpLanguage E) : UpLanguage E where
  accepts w := ∃ p q, w=p++q ∧ X.accepts p ∧ Y.accepts q
  upward h := by
    rintro ⟨p,q,rfl,hp,hq⟩
    obtain ⟨a,b,hab,ha,hb⟩ := List.append_sublist_iff.mp h
    exact ⟨a,b,hab,X.upward ha hp,Y.upward hb hq⟩

instance : Zero (UpLanguage E) := ⟨empty⟩
instance : One (UpLanguage E) := ⟨full⟩
instance : Add (UpLanguage E) := ⟨union⟩
instance : Mul (UpLanguage E) := ⟨concatenate⟩

instance : Semiring (UpLanguage E) where
  zero := 0
  one := 1
  add := (·+·)
  mul := (·*·)
  add_assoc X Y Z := by
    apply ext
    intro w
    change ((X.accepts w ∨ Y.accepts w) ∨ Z.accepts w) ↔ (X.accepts w ∨ (Y.accepts w ∨ Z.accepts w))
    exact or_assoc
  zero_add X := by
    apply ext
    intro w
    change (False ∨ X.accepts w) ↔ X.accepts w
    simp
  add_zero X := by
    apply ext
    intro w
    change (X.accepts w ∨ False) ↔ X.accepts w
    simp
  add_comm X Y := by apply ext; intro w; exact or_comm
  mul_assoc X Y Z := by
    apply ext
    intro w
    change (∃ p q, w=p++q ∧ (∃ a b, p=a++b ∧ X.accepts a ∧ Y.accepts b) ∧ Z.accepts q) ↔
      (∃ p q, w=p++q ∧ X.accepts p ∧ (∃ a b, q=a++b ∧ Y.accepts a ∧ Z.accepts b))
    constructor
    · rintro ⟨_,c,rfl,⟨a,b,rfl,ha,hb⟩,hc⟩
      exact ⟨a,b++c,List.append_assoc _ _ _,ha,b,c,rfl,hb,hc⟩
    · rintro ⟨a,_,rfl,ha,⟨b,c,rfl,hb,hc⟩⟩
      exact ⟨a++b,c,(List.append_assoc _ _ _).symm,⟨a,b,rfl,ha,hb⟩,hc⟩
  one_mul X := by
    apply ext
    intro w
    change (∃ p q, w=p++q ∧ True ∧ X.accepts q) ↔ X.accepts w
    constructor
    · rintro ⟨p,q,rfl,_,hq⟩
      exact X.upward (List.sublist_append_right _ _) hq
    · exact fun hw => ⟨[],w,rfl,True.intro,hw⟩
  mul_one X := by
    apply ext
    intro w
    change (∃ p q, w=p++q ∧ X.accepts p ∧ True) ↔ X.accepts w
    constructor
    · rintro ⟨p,q,rfl,hp,_⟩
      exact X.upward (List.sublist_append_left _ _) hp
    · exact fun hw => ⟨w,[],(List.append_nil _).symm,hw,True.intro⟩
  zero_mul X := by
    apply ext
    intro w
    change (∃ p q, w=p++q ∧ False ∧ X.accepts q) ↔ False
    simp
  mul_zero X := by
    apply ext
    intro w
    change (∃ p q, w=p++q ∧ X.accepts p ∧ False) ↔ False
    simp
  left_distrib X Y Z := by
    apply ext
    intro w
    change (∃ p q, w=p++q ∧ X.accepts p ∧ (Y.accepts q ∨ Z.accepts q)) ↔
      (∃ p q, w=p++q ∧ X.accepts p ∧ Y.accepts q) ∨
      (∃ p q, w=p++q ∧ X.accepts p ∧ Z.accepts q)
    aesop
  right_distrib X Y Z := by
    apply ext
    intro w
    change (∃ p q, w=p++q ∧ (X.accepts p ∨ Y.accepts p) ∧ Z.accepts q) ↔
      (∃ p q, w=p++q ∧ X.accepts p ∧ Z.accepts q) ∨
      (∃ p q, w=p++q ∧ Y.accepts p ∧ Z.accepts q)
    aesop
  nsmul := nsmulRec
  nsmul_zero := by intro; rfl
  nsmul_succ := by intros; rfl
  natCast t := if t=0 then empty else full
  natCast_zero := rfl
  natCast_succ t := by
    apply ext
    intro w
    change (if t+1=0 then empty else full).accepts w ↔
        ((if t=0 then empty else full).accepts w ∨ True)
    simp [full]

theorem idem (X : UpLanguage E) : X+X=X := by
  apply ext
  intro w
  change X.accepts w ∨ X.accepts w ↔ X.accepts w
  exact or_self_iff

theorem top (X : UpLanguage E) : Below X 1 := by
  apply ext
  intro w
  change X.accepts w ∨ True ↔ True
  simp

theorem nontrivial : (0 : UpLanguage E) ≠ 1 := by
  intro he
  have h := congrArg (fun X : UpLanguage E => X.accepts []) he
  change False = True at h
  simp at h

theorem accepts_mono {X Y : UpLanguage E} (h : Below X Y) {w : List E}
    (hu : X.accepts w) : Y.accepts w := by
  have he := congrArg (fun L : UpLanguage E => L.accepts w) h
  change (X.accepts w ∨ Y.accepts w) = Y.accepts w at he
  exact he ▸ Or.inl hu

def letter (e : E) : UpLanguage E :=
  ⟨fun w => [e].Sublist w,fun h hx => hx.trans h⟩

theorem two_letters (e f : E) (w : List E) :
    ((letter e)*(letter f)).accepts w ↔ [e,f].Sublist w := by
  change (∃ p q, w=p++q ∧ [e].Sublist p ∧ [f].Sublist q) ↔
    ([e]++[f]).Sublist w
  exact List.append_sublist_iff.symm

theorem not_comm {e f : E} (hne : e ≠ f) :
    letter e * letter f ≠ letter f * letter e := by
  intro he
  have hx : (letter e * letter f).accepts [e,f] :=
    (two_letters _ _ _).mpr (List.Sublist.refl _)
  rw [he] at hx
  have h := ((two_letters _ _ _).mp hx).eq_of_length (by rfl)
  exact hne (List.cons.inj h).1.symm

theorem sum_accepts {α : Type} (f : α → UpLanguage E) (s : Finset α) (w : List E) :
    (∑ a ∈ s, f a).accepts w ↔ ∃ a ∈ s, (f a).accepts w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [show (0 : UpLanguage E).accepts w = False from rfl]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    change (f a).accepts w ∨ (∑ j ∈ s, f j).accepts w ↔ _
    rw [ih]
    simp only [Finset.mem_insert]
    aesop

end UpLanguage

section LanguageMatrix

variable {V : Type} [Fintype V] [DecidableEq V]

def letterMatrix (a b : V) : UpLanguage (Edge V) :=
  UpLanguage.letter (a,b)

theorem coefficient_words (t : Nat) (a b : V) (w : List (Edge V)) :
    (matrixPower letterMatrix t a b).accepts w ↔
    ∃ p, Walk a p b ∧ p.length=t ∧ p.Sublist w := by
  induction t generalizing a w with
  | zero =>
    rw [matrixPower]
    split
    · rename_i he
      subst b
      change True ↔ _
      exact ⟨fun _ => ⟨[],Walk.nil _,rfl,List.nil_sublist _⟩,fun _ => trivial⟩
    · rename_i hn
      change False ↔ _
      constructor
      · exact False.elim
      · rintro ⟨p,hp,hl,_⟩
        have hpz : p=[] := List.length_eq_zero_iff.mp hl
        subst p
        cases hp
        exact hn rfl
  | succ t ih =>
    rw [matrixPower,UpLanguage.sum_accepts]
    simp only [Finset.mem_univ,true_and]
    constructor
    · rintro ⟨c,h⟩
      change ∃ u v, w=u++v ∧ [(a,c)].Sublist u ∧
        (matrixPower letterMatrix t c b).accepts v at h
      obtain ⟨u,v,rfl,hu,hv⟩ := h
      obtain ⟨p,hp,hl,hsub⟩ := (ih c v).mp hv
      exact ⟨(a,c)::p,Walk.cons hp,by simp [hl],hu.append hsub⟩
    · rintro ⟨p,hp,hl,hsub⟩
      cases hp with
      | nil v => simp at hl
      | @cons a c b p hp =>
        have he : ([(a,c)]++p).Sublist w := hsub
        obtain ⟨u,v,rfl,hu,hv⟩ := List.append_sublist_iff.mp he
        have hlen : p.length=t := Nat.succ.inj hl
        refine ⟨c,?_⟩
        exact ⟨u,v,rfl,hu,(ih c v).mpr ⟨p,hp,hlen,hv⟩⟩

end LanguageMatrix


section OrderIndex

variable {R V : Type} [Semiring R] [Fintype V] [DecidableEq V]

def Comparison (A : V → V → R) (t d : Nat) : Prop :=
  ∀ a b, Below (matrixPower A (t+d) a b) (matrixPower A t a b)

def HasOrderIndex (A : V → V → R) (k : Nat) : Prop :=
  0 < k ∧ (∃ d > 0, Comparison A k d) ∧ ∀ t, 0 < t → t < k → ∀ d, 0 < d → ¬ Comparison A t d

theorem below_add {p q r s : R} (h₁ : Below p q) (h₂ : Below r s) :
    Below (p+r) (q+s) := by
  unfold Below at *
  calc
    p+r+(q+s) = (p+q)+(r+s) := by ac_rfl
    _ = q+s := congrArg₂ (·+·) h₁ h₂

theorem sum_mono_below {I : Type} (S : Finset I) (f g : I→R)
    (h : ∀ i ∈ S, Below (f i) (g i)) : Below (∑ i ∈ S, f i) (∑ i ∈ S, g i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [Below]
  | insert i S hi ih =>
      simp only [Finset.sum_insert hi]
      exact below_add (h i (Finset.mem_insert_self _ _))
        (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem comparison_succ {A : V→V→R} {t d : Nat} (h : Comparison A t d) :
    Comparison A (t+1) d := by
  intro a b
  have he : t+1+d=(t+d)+1 := by omega
  rw [he]
  simp only [matrixPower]
  exact sum_mono_below _ _ _ (fun i _ => below_mul_left _ (h i b))

theorem comparison_shift {A : V→V→R} {t d : Nat} (h : Comparison A t d) (u : Nat) :
    Comparison A (t+u) d := by
  induction u with
  | zero => exact h
  | succ u ih => exact comparison_succ ih

end OrderIndex

theorem letter_matrix_bad {n : Nat} (hn : 2 ≤ n) (d : Nat) (hd : 0 < d) :
    ¬ Comparison (letterMatrix : Fin n→Fin n→UpLanguage (Edge (Fin n))) (n*(n-1)-1) d := by
  intro h
  obtain ⟨a,b,p,hp,hlen,hbad⟩ := ordered_walk_lower n hn d hd
  have hh := (coefficient_words (n*(n-1)-1+d) a b p).mpr ⟨p,hp,hlen,List.Sublist.refl _⟩
  have hshort := UpLanguage.accepts_mono (h a b) hh
  obtain ⟨q,hq,hl,hs⟩ := (coefficient_words (n*(n-1)-1) a b p).mp hshort
  exact hbad q hq hl hs

theorem order_index_letter_matrix {n : Nat} (hn : 2 ≤ n) :
    HasOrderIndex (letterMatrix : Fin n→Fin n→UpLanguage (Edge (Fin n))) (n*(n-1)) := by
  have hK : 0 < n*(n-1) := Nat.mul_pos (by omega) (by omega)
  refine ⟨hK, ?_, ?_⟩
  · obtain ⟨d,hd,hu⟩ := all_incline_upper hn UpLanguage.idem UpLanguage.top
    exact ⟨d,hd,hu _⟩
  · intro t ht htk d hd h
    have hshift := comparison_shift h (n*(n-1)-1-t)
    have he : t+(n*(n-1)-1-t) = n*(n-1)-1 := by omega
    rw [he] at hshift
    exact letter_matrix_bad hn d hd hshift

/-- With an identity, the two contraction laws are equivalent to having a top unit. -/
theorem two_contractions_iff_top {R : Type} [Semiring R] :
    (∀ x y : R, Below (x*y) x ∧ Below (x*y) y) ↔ (∀ x : R, Below x 1) := by
  constructor
  · intro h x
    simpa using (h x 1).2
  · intro h x y
    exact ⟨by simpa using below_mul_left x (h y),by simpa using below_mul_right y (h x)⟩

theorem order_index_one {R : Type} [Semiring R] (top : ∀ x : R, Below x 1)
    (A : Fin 1 → Fin 1 → R) :
    HasOrderIndex A 1 := by
  refine ⟨by decide, ⟨1,by decide,?_⟩,?_⟩
  · intro a b
    rw [Subsingleton.elim a (0:Fin 1),Subsingleton.elim b (0:Fin 1)]
    simpa [matrixPower,Fin.sum_univ_succ] using
      (two_contractions_iff_top.mpr top (A 0 0) (A 0 0)).1
  · intro t ht hlt
    omega

def IsNoncommutativeIncline (R : Type) [Semiring R] : Prop :=
  (0:R) ≠ 1 ∧ (∀ x : R, x+x=x) ∧ (∀ x : R, Below x 1) ∧ ∃ x y : R, x*y ≠ y*x

theorem sharp_noncommutative_order_index (n : Nat) (hn : 2 ≤ n) :
    (∀ (R : Type) [Semiring R], IsNoncommutativeIncline R →
      ∃ d > 0, ∀ A : Fin n→Fin n→R, Comparison A (n*(n-1)) d) ∧
    (∃ (R : Type) (_ : Semiring R), IsNoncommutativeIncline R ∧
      ∃ A : Fin n→Fin n→R, HasOrderIndex A (n*(n-1))) := by
  constructor
  · intro R _ h
    obtain ⟨d,hd,hh⟩ := all_incline_upper hn h.2.1 h.2.2.1
    exact ⟨d,hd,hh⟩
  · refine ⟨UpLanguage (Edge (Fin n)),inferInstance,
      ⟨UpLanguage.nontrivial,UpLanguage.idem,UpLanguage.top,?_⟩,
      letterMatrix,order_index_letter_matrix hn⟩
    let v₀ : Fin n := ⟨0,by omega⟩
    let v₁ : Fin n := ⟨1,by omega⟩
    have he : (v₀,v₀) ≠ (v₀,v₁) := by
      intro h
      have hh := congrArg (fun e : Edge (Fin n) => e.2.val) h
      simp [v₀,v₁] at hh
    exact ⟨UpLanguage.letter (v₀,v₀),UpLanguage.letter (v₀,v₁),UpLanguage.not_comm he⟩

#print axioms sharp_noncommutative_order_index
end InclineIndex
