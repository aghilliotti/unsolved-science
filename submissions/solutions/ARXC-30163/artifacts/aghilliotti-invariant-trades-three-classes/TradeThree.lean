import Mathlib.Tactic

namespace TradeThree

def total (l : List α) (f : α → ℕ) : ℕ := (l.map f).sum

theorem total_const (l : List α) (c : ℕ) : total l (fun _ => c) = l.length * c := by
  induction l with
  | nil => simp [total]
  | cons x xs ih =>
    simp only [total, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    rw [ih]
    ring

theorem total_congr (l : List α) (f g : α → ℕ)
    (h : ∀ x ∈ l, f x = g x) : total l f = total l g := by
  unfold total
  rw [List.map_congr_left h]

theorem total_le (l : List α) (f g : α → ℕ)
    (h : ∀ x ∈ l, f x ≤ g x) : total l f ≤ total l g := by
  induction l with
  | nil => simp [total]
  | cons x xs ih =>
    simp only [total, List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h _ (by simp)) (ih (fun y hy => h y (by simp [hy])))

theorem eq_of_total_eq (l : List α) (f g : α → ℕ)
    (h : ∀ x ∈ l, f x ≤ g x) (eq : total l f = total l g) :
    ∀ x ∈ l, f x = g x := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hhead := h x (by simp)
    have htail : ∀ y ∈ xs, f y ≤ g y := fun y hy => h y (by simp [hy])
    have hsum := total_le xs f g htail
    change f x + total xs f = g x + total xs g at eq
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · omega
    · exact ih htail (by omega) y hy

theorem threshold_balance (w l : List α) (f : α → ℕ) (q : ℕ)
    (length_eq : w.length = l.length)
    (balanced : total w f = total l f)
    (w_bound : ∀ x ∈ w, q ≤ f x) (l_bound : ∀ x ∈ l, f x ≤ q) :
    (∀ x ∈ w, f x = q) ∧ (∀ x ∈ l, f x = q) := by
  have hw := total_le w (fun _ => q) f w_bound
  have hl := total_le l f (fun _ => q) l_bound
  rw [total_const] at hw hl
  have eqw : total w (fun _ => q) = total w f := by
    rw [total_const]
    rw [length_eq] at hw ⊢
    omega
  have eql : total l f = total l (fun _ => q) := by
    rw [total_const] at eqw ⊢
    rw [length_eq] at eqw
    omega
  exact ⟨fun x hx => (eq_of_total_eq w _ _ w_bound eqw x hx).symm,
    eq_of_total_eq l _ _ l_bound eql⟩

theorem total_linear (l : List α) (u v w : α → ℕ) (p q r : ℕ) :
    total l (fun x => p * u x + q * v x + r * w x) =
      p * total l u + q * total l v + r * total l w := by
  induction l with
  | nil => simp [total]
  | cons x xs ih =>
    change p*u x + q*v x + r*w x + total xs _ =
      p*(u x + total xs u) + q*(v x + total xs v) + r*(w x + total xs w)
    rw [ih]
    ring

theorem total_add_replicate (l : List α) (x : α) (f : α → ℕ) (n : ℕ) :
    total (l ++ List.replicate n x) f = total l f + n * f x := by
  simp [total, List.map_append, List.sum_append, List.map_replicate]

structure Coal where
  a : ℕ
  b : ℕ
  c : ℕ
deriving DecidableEq

def valid (S M : ℕ) (x : Coal) : Prop := x.a ≤ S+1 ∧ x.b ≤ S*M ∧ x.c ≤ M

def size (x : Coal) : ℕ := x.a + x.b + x.c

def lead (M : ℕ) (x : Coal) : ℕ := M*x.a + x.b + x.c

def quota (S M : ℕ) : ℕ := M*(S+1)

def win (S M : ℕ) (x : Coal) : Prop :=
  quota S M < lead M x ∨
  (lead M x = quota S M ∧ 1 ≤ x.a ∧ x.a ≤ S ∧ M*(S-x.a) < x.b)

def upper (S : ℕ) : Coal := ⟨S+1,0,1⟩

def tied (S M a : ℕ) : Coal := ⟨a,M*(S-a)+1,M-1⟩

def row (S M : ℕ) (x : Coal) : Prop :=
  x = upper S ∨ ∃ a, 1 ≤ a ∧ a ≤ S ∧ x = tied S M a

def dom (x y : Coal) : Prop := y.a ≤ x.a ∧ y.a+y.b ≤ x.a+x.b ∧ size y ≤ size x

theorem dom_refl (x : Coal) : dom x x := by simp [dom]

theorem dom_trans {x y z : Coal} (h₁ : dom x y) (h₂ : dom y z) : dom x z := by
  unfold dom at *
  omega

theorem lead_form (M : ℕ) (hm : 1 ≤ M) (x : Coal) : lead M x = (M-1)*x.a + size x := by
  have hp : M-1+1 = M := by omega
  unfold lead size
  calc
    M*x.a+x.b+x.c = (M-1+1)*x.a+x.b+x.c := by rw [hp]
    _ = (M-1)*x.a+(x.a+x.b+x.c) := by ring

theorem lead_monotone (M : ℕ) (hm : 1 ≤ M) {x y : Coal} (h : dom x y) :
    lead M y ≤ lead M x := by
  rw [lead_form M hm x,lead_form M hm y]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ h.1) h.2.2

theorem lead_dom_eq (M : ℕ) (hm : 2 ≤ M) {x y : Coal} (h : dom x y)
    (he : lead M x = lead M y) : x.a = y.a ∧ size x = size y := by
  rw [lead_form M (by omega) x,lead_form M (by omega) y] at he
  have h₁ := h.1
  have h₂ := h.2.2
  have ha : x.a = y.a := by
    by_contra hh
    have hp : y.a < x.a := by omega
    have ht := Nat.mul_lt_mul_of_pos_left hp (show 0 < M-1 by omega)
    omega
  rw [ha] at he
  exact ⟨ha,by omega⟩

theorem quota_split (S M a : ℕ) (ha : a ≤ S) :
    quota S M = M*a + M*(S-a) + M := by
  have hs : a+(S-a)=S := by omega
  unfold quota
  rw [← Nat.mul_add,hs, Nat.mul_succ]

theorem lead_tied (S M a : ℕ) (hm : 1 ≤ M) (ha : a ≤ S) :
    lead M (tied S M a) = quota S M := by
  rw [quota_split S M a ha]
  simp [lead,tied]
  omega

theorem lead_upper (S M : ℕ) : lead M (upper S) = quota S M + 1 := by
  simp [lead,upper,quota]

theorem row_wins (S M : ℕ) (_hS : 1 ≤ S) (hM : 3 ≤ M) (x : Coal) (hx : row S M x) :
    valid S M x ∧ win S M x := by
  rcases hx with rfl | ⟨a,ha,hs,rfl⟩
  · refine ⟨?_,Or.inl (by rw [lead_upper]; omega)⟩
    simp [valid,upper]
    omega
  · refine ⟨?_,Or.inr ⟨lead_tied S M a (by omega) hs,ha,hs,?_⟩⟩
    · have hp : S-a+1 ≤ S := by omega
      have hb := Nat.mul_le_mul_left M hp
      rw [Nat.mul_succ, Nat.mul_comm M S] at hb
      simp [valid,tied]
      omega
    · simp [tied]

theorem dominating_row (S M : ℕ) (hM : 3 ≤ M) (x : Coal) (hv : valid S M x) :
    win S M x ↔ ∃ y, row S M y ∧ dom x y := by
  constructor
  · rintro (h | ⟨he,ha,hs,hb⟩)
    · have ha : 1 ≤ x.a := by
        by_contra! hh
        have ha0 : x.a=0 := by omega
        have hcap := hv.2.1
        rw [Nat.mul_comm S M] at hcap
        simp [lead,quota,ha0,Nat.mul_succ] at h
        have hc := hv.2.2
        omega
      by_cases hs : x.a ≤ S
      · refine ⟨tied S M x.a,Or.inr ⟨x.a,ha,hs,rfl⟩,?_⟩
        rw [quota_split S M x.a hs] at h
        have hc := hv.2.2
        unfold dom tied size
        dsimp at *
        unfold lead at h
        omega
      · refine ⟨upper S,Or.inl rfl,?_⟩
        have haa := hv.1
        have he : x.a=S+1 := by omega
        simp [lead,quota,he] at h
        simp [dom,upper,size,he]
        omega
    · refine ⟨tied S M x.a,Or.inr ⟨x.a,ha,hs,rfl⟩,?_⟩
      rw [quota_split S M x.a hs] at he
      unfold lead at he
      simp [dom,tied,size]
      omega
  · rintro ⟨y,hy,hd⟩
    have ge := lead_monotone M (by omega) hd
    rcases hy with rfl | ⟨a,ha,hs,rfl⟩
    · rw [lead_upper] at ge
      exact Or.inl (by omega)
    · have he := lead_tied S M a (by omega) hs
      rw [he] at ge
      by_cases hg : quota S M < lead M x
      · exact Or.inl hg
      · have heq : lead M x = quota S M := by omega
        have hax : x.a=a := (lead_dom_eq M (by omega) hd (heq.trans he.symm)).1
        refine Or.inr ⟨heq,by omega,by omega,?_⟩
        have hb := hd.2.1
        simp [tied,hax] at hb ⊢
        omega

theorem rows_antichain (S M : ℕ) (hM : 3 ≤ M) (x y : Coal)
    (hx : row S M x) (hy : row S M y) (d : dom x y) : x = y := by
  rcases hx with rfl | ⟨a,ha,hs,rfl⟩ <;> rcases hy with rfl | ⟨b,hb,ht,rfl⟩
  · rfl
  · exfalso
    have hprod : S-b ≤ M*(S-b) := by
      have hp := Nat.mul_le_mul_right (S-b) (show 1 ≤ M by omega)
      simpa using hp
    have hsize := d.2.2
    simp [size,tied,upper] at hsize
    omega
  · exfalso
    have h := lead_monotone M (by omega) d
    rw [lead_upper,lead_tied S M a (by omega) hs] at h
    omega
  · have he : lead M (tied S M a) = lead M (tied S M b) := by
      rw [lead_tied S M a (by omega) hs,lead_tied S M b (by omega) ht]
    have hab : a=b := (lead_dom_eq M (by omega) d he).1
    rw [hab]

def shiftMinimal (S M : ℕ) (x : Coal) : Prop :=
  valid S M x ∧ win S M x ∧
  ∀ y, valid S M y → win S M y → dom x y → x=y

theorem exact_minimal_rows (S M : ℕ) (hS : 1 ≤ S) (hM : 3 ≤ M) (x : Coal) :
    shiftMinimal S M x ↔ row S M x := by
  constructor
  · rintro ⟨hv,hw,hm⟩
    obtain ⟨y,hy,hd⟩ := (dominating_row S M hM x hv).mp hw
    have hyw := row_wins S M hS hM y hy
    rwa [hm y hyw.1 hyw.2 hd]
  · intro h
    obtain ⟨hv,hw⟩ := row_wins S M hS hM x h
    refine ⟨hv,hw,fun y hyv hyw hd => ?_⟩
    obtain ⟨z,hz,hdy⟩ := (dominating_row S M hM y hyv).mp hyw
    have hxz : x = z := rows_antichain S M hM x z h hz (dom_trans hd hdy)
    subst z
    rcases x with ⟨a,b,c⟩
    rcases y with ⟨a',b',c'⟩
    simp [dom,size] at hd hdy
    have : a=a' ∧ b=b' ∧ c=c' := by omega
    rcases this with ⟨rfl,rfl,rfl⟩
    rfl

def allRows (S M : ℕ) : List Coal :=
  upper S :: (List.range S).map fun i => tied S M (i+1)

theorem row_list (S M : ℕ) (x : Coal) : x ∈ allRows S M ↔ row S M x := by
  simp only [allRows,List.mem_cons,List.mem_map,List.mem_range,row]
  apply or_congr_right
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact ⟨i+1,by omega,by omega,rfl⟩
  · rintro ⟨i,hi,hs,rfl⟩
    refine ⟨i-1,by omega,?_⟩
    have h : i-1+1 = i := by omega
    rw [h]

theorem rows_nodup (S M : ℕ) : (allRows S M).Nodup := by
  unfold allRows
  rw [List.nodup_cons]
  refine ⟨?_,?_⟩
  · intro h
    obtain ⟨i,hi,e⟩ := List.mem_map.mp h
    rw [List.mem_range] at hi
    have he := congrArg Coal.a e
    change i+1=S+1 at he
    omega
  · apply List.Nodup.map
    · intro i j e
      have he := congrArg Coal.a e
      change i+1=j+1 at he
      omega
    · exact List.nodup_range

theorem distinct_types (S M : ℕ) (hS : 1 ≤ S) (hM : 3 ≤ M) :
    (∃ x, row S M x ∧ 0 < x.a ∧ x.b < S*M) ∧
    (∃ x, row S M x ∧ 0 < x.b ∧ x.c < M) := by
  have hp : 0 < S*M := Nat.mul_pos (by omega) (by omega)
  refine ⟨⟨upper S,Or.inl rfl,?_⟩,
    ⟨tied S M S,Or.inr ⟨S,hS,le_rfl,rfl⟩,?_⟩⟩
  · simp [upper,hp]
  · simp [tied]
    omega

structure Trade (S M : ℕ) (w l : List Coal) : Prop where
  length_eq : w.length = l.length
  winners : ∀ x ∈ w, row S M x
  losers : ∀ x ∈ l, valid S M x ∧ ¬win S M x
  a_eq : total w Coal.a = total l Coal.a
  b_eq : total w Coal.b = total l Coal.b
  c_eq : total w Coal.c = total l Coal.c

theorem tied_loser_b (S M : ℕ) (x : Coal) (hv : valid S M x)
    (hl : ¬win S M x) (he : lead M x = quota S M) : ∃ j, x.b = j*M := by
  rcases hv with ⟨ha,hb,hc⟩
  by_cases hs : x.a ≤ S
  · refine ⟨S-x.a,?_⟩
    rw [quota_split S M x.a hs] at he
    have up : x.b ≤ M*(S-x.a) := by
      by_cases ha0 : x.a = 0
      · simpa [ha0,Nat.mul_comm] using hb
      · by_contra! hn
        exact hl (Or.inr ⟨by rw [quota_split S M x.a hs]; exact he,by omega,hs,hn⟩)
    rw [Nat.mul_comm]
    unfold lead at he
    omega
  · have hax : x.a=S+1 := by omega
    simp [lead,quota,hax] at he
    exact ⟨0,by simp; omega⟩

theorem total_residue (l : List Coal) (M c : ℕ)
    (h : ∀ x ∈ l, ∃ j, x.b = c+j*M) :
    ∃ q, total l Coal.b = l.length*c + q*M := by
  induction l with
  | nil => exact ⟨0,by simp [total]⟩
  | cons x xs ih =>
    obtain ⟨j,hj⟩ := h x (by simp)
    obtain ⟨q,hq⟩ := ih (fun y hy => h y (by simp [hy]))
    refine ⟨j+q,?_⟩
    change x.b + total xs Coal.b = (xs.length+1)*c + (j+q)*M
    rw [hj,hq]
    ring

theorem trade_multiple (S M : ℕ) (hS : 1 ≤ S) (hM : 3 ≤ M) (w l : List Coal)
    (h : Trade S M w l) : M ∣ w.length := by
  have sum_eq : total w (lead M) = total l (lead M) := by
    unfold lead
    have hw := total_linear w Coal.a Coal.b Coal.c M 1 1
    have hl := total_linear l Coal.a Coal.b Coal.c M 1 1
    simp only [one_mul] at hw hl
    rw [hw,hl,h.a_eq,h.b_eq,h.c_eq]
  have hwb : ∀ x ∈ w, quota S M ≤ lead M x := by
    intro x hx
    rcases (row_wins S M hS hM x (h.winners x hx)).2 with hgt | ⟨he,_⟩
    · exact hgt.le
    · rw [he]
  have hlb : ∀ x ∈ l, lead M x ≤ quota S M := fun x hx =>
    Nat.le_of_not_gt (fun hgt => (h.losers x hx).2 (Or.inl hgt))
  obtain ⟨hw,hl⟩ := threshold_balance w l (lead M) (quota S M) h.length_eq sum_eq hwb hlb
  have wb : ∀ x ∈ w, ∃ j, x.b=1+j*M := by
    intro x hx
    rcases h.winners x hx with rfl | ⟨a,_,_,rfl⟩
    · have hh := hw (upper S) hx
      rw [lead_upper] at hh
      omega
    · exact ⟨S-a, by simp [tied,Nat.mul_comm,Nat.add_comm]⟩
  have lb : ∀ x ∈ l, ∃ j, x.b=0+j*M := by
    intro x hx
    have he := h.losers x hx
    simpa using tied_loser_b S M x he.1 he.2 (hl x hx)
  obtain ⟨p,hp⟩ := total_residue w M 1 wb
  obtain ⟨q,hq⟩ := total_residue l M 0 lb
  have he := h.b_eq
  rw [hp,hq,mul_one,mul_zero,zero_add] at he
  have heq : w.length = q*M - p*M := by omega
  rw [heq]
  exact Nat.dvd_sub (Nat.dvd_mul_left M q) (Nat.dvd_mul_left M p)

theorem trade_minimum (S M : ℕ) (hS : 1 ≤ S) (hM : 3 ≤ M) (w l : List Coal)
    (h : Trade S M w l) (hn : 0 < w.length) : M ≤ w.length :=
  Nat.le_of_dvd hn (trade_multiple S M hS hM w l h)

theorem exact_trade_witness (S M : ℕ) (hS : 1 ≤ S) (hM : 3 ≤ M) :
    ∃ w l, w.length=M ∧ Trade S M w l := by
  let v := tied S M S
  let x : Coal := ⟨S+1,0,0⟩
  let y : Coal := ⟨S,0,M⟩
  let z : Coal := ⟨S-1,M,M⟩
  let w := List.replicate M v
  let l := [x,z] ++ List.replicate (M-2) y
  have hs : S-1+1=S := by omega
  have sm := Nat.mul_le_mul_right M hS
  have hz : lead M z = quota S M := by
    have hh : S-1+2=S+1 := by omega
    simp [lead,quota,z,← hh,Nat.mul_add]
    ring
  have hzs : S-(S-1)=1 := by omega
  have hml : M-2+2=M := by omega
  have hmc : M-2+1=M-1 := by omega
  refine ⟨w,l,by simp [w],?_⟩
  constructor
  · simp [w,l]; omega
  · intro u hu
    have he : u=v := (List.mem_replicate.mp hu).2
    rw [he]
    exact Or.inr ⟨S,hS,le_rfl,rfl⟩
  · intro u hu
    change u ∈ [x,z] ++ List.replicate (M-2) y at hu
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_replicate] at hu
    rcases hu with (rfl | rfl) | ⟨_,rfl⟩
    · simp [x,valid,win,lead,quota]
    · simp [z,valid,win,show lead M ⟨S-1,M,M⟩ = quota S M from hz,hzs]
      omega
    · simp [y,valid,win,lead,quota,Nat.mul_succ]
  · simp [w,l,v,x,y,z,total,tied]
    calc
      M*S = (M-2+2)*S := by rw [hml]
      _ = S+1+(S-1+(M-2)*S) := by rw [Nat.add_mul]; omega
  · simp [w,l,v,x,y,z,total,tied]
  · simp [w,l,v,x,y,z,total,tied]
    rw [← hmc]
    ring

theorem conjecture_six_three (r m : ℕ) (hr : 5 ≤ r) (hm : 3 ≤ m) :
    ∃ S, 1 ≤ S ∧
      (allRows S (m+1)).length = r ∧ (allRows S (m+1)).Nodup ∧
      (∀ x, shiftMinimal S (m+1) x ↔ x ∈ allRows S (m+1)) ∧
      (∃ x, row S (m+1) x ∧ 0 < x.a ∧ x.b < S*(m+1)) ∧
      (∃ x, row S (m+1) x ∧ 0 < x.b ∧ x.c < m+1) ∧
      (∀ w l, 0 < w.length → Trade S (m+1) w l → m+1 ≤ w.length) ∧
      ∃ w l, w.length = m+1 ∧ Trade S (m+1) w l := by
  let S := r-1
  have hS : 1 ≤ S := by omega
  have hm' : 3 ≤ m+1 := by omega
  have hlen : (allRows S (m+1)).length = r := by simp [allRows,S]; omega
  obtain ⟨ha,hb⟩ := distinct_types S (m+1) hS hm'
  refine ⟨S,hS,hlen,rows_nodup _ _,?_,ha,hb,?_,exact_trade_witness S _ hS hm'⟩
  · intro x
    rw [exact_minimal_rows S (m+1) hS hm',row_list]
  · intro w l hw ht
    exact trade_minimum S _ hS hm' w l ht hw

end TradeThree
