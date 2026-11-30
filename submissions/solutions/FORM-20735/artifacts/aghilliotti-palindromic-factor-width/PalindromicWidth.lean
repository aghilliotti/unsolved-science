import Mathlib.Tactic

/-! A sharp form of Saarela's prefix-to-factor bound for palindromic length. -/

namespace PalindromicWidth

variable {α : Type*}

/-- A factorization with at most n palindromes, allowing empty blocks. -/
def AtMost (n : ℕ) (w : List α) : Prop :=
  ∃ ps : List (List α), ps.flatten = w ∧
    (∀ p ∈ ps, p.reverse = p) ∧ ps.length ≤ n

/-- Every prefix, including the word itself, has palindromic length at most n. -/
def PrefixWidth (n : ℕ) (w : List α) : Prop :=
  ∀ x y : List α, w = x ++ y → AtMost n x

theorem AtMost.weaken {n m : ℕ} {w : List α} (h : AtMost n w) (hm : n ≤ m) :
    AtMost m w := by
  obtain ⟨ps, hflat, hpal, hlen⟩ := h
  exact ⟨ps, hflat, hpal, hlen.trans hm⟩

theorem atMost_nil (n : ℕ) : AtMost n ([] : List α) :=
  ⟨[], rfl, by simp, by simp⟩

theorem atMost_one {p : List α} (hp : p.reverse = p) : AtMost 1 p :=
  ⟨[p], by simp, by simpa, by simp⟩

theorem AtMost.append {n m : ℕ} {u v : List α} (hu : AtMost n u) (hv : AtMost m v) :
    AtMost (n + m) (u ++ v) := by
  obtain ⟨a, ha, hap, hal⟩ := hu
  obtain ⟨b, hb, hbp, hbl⟩ := hv
  refine ⟨a ++ b, by simp [ha, hb], ?_, by simpa using Nat.add_le_add hal hbl⟩
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · exact hap p hp
  · exact hbp p hp

theorem AtMost.reverse {n : ℕ} {w : List α} (h : AtMost n w) : AtMost n w.reverse := by
  obtain ⟨ps, rfl, hpal, hlen⟩ := h
  have hreverse : ps.reverse.flatten = ps.flatten.reverse := by
    clear hlen
    induction ps with
    | nil => simp
    | cons p ps ih =>
      simp [hpal p (List.mem_cons_self), ih (fun v hv => hpal v (List.mem_cons_of_mem _ hv))]
  refine ⟨ps.reverse, hreverse, ?_, by simpa⟩
  intro p hp
  exact hpal p (by simpa using hp)

theorem AtMost.flatten {ps : List (List α)} (hp : ∀ p ∈ ps, p.reverse = p) :
    AtMost ps.length ps.flatten :=
  ⟨ps, rfl, hp, le_rfl⟩

/-- A word conjugate to its reversal splits into two palindromes. -/
theorem two_after_rotation {x y : List α} (h : y.reverse ++ x = x ++ y) :
    AtMost 2 y := by
  by_cases hy : y = []
  · subst y
    exact atMost_nil 2
  rcases List.append_eq_append_iff.mp h with ⟨r, hr₁, hr₂⟩ | ⟨r, hr₁, hr₂⟩
  · have hstep : y.reverse ++ r = r ++ y := by
      have he : (y.reverse ++ r) ++ y = (r ++ y) ++ y := by
        simpa only [hr₂, List.append_assoc] using h
      exact List.append_cancel_right he
    exact two_after_rotation hstep
  · have heq : x ++ r = x.reverse ++ r.reverse := by
      rw [← hr₁, hr₂, List.reverse_append]
    obtain ⟨hx, hr⟩ := List.append_inj heq (by simp)
    rw [hr₂]
    exact (atMost_one hr.symm).append (atMost_one hx.symm)
termination_by x.length
decreasing_by
  have hlen : x.length = r.length + y.length := by simpa using congrArg List.length hr₂
  have hp : 0 < y.length := List.length_pos_iff.mpr hy
  omega

/-- Saarela's Lemma 5, for a palindromic prefix of a palindrome. -/
theorem two_after_palindromic_prefix {x y : List α}
    (hx : x.reverse = x) (hxy : (x ++ y).reverse = x ++ y) : AtMost 2 y :=
  two_after_rotation (by simpa [hx] using hxy)

/-- Saarela's Lemma 6, in the direction used by the sharp bound. -/
theorem cut_blocks (a b : List (List α)) (y : List α)
    (hap : ∀ p ∈ a, p.reverse = p) (hbp : ∀ p ∈ b, p.reverse = p)
    (h : a.flatten ++ y = b.flatten) : AtMost (a.length + b.length) y := by
  cases a with
  | nil =>
    simp at h ⊢
    subst y
    exact AtMost.flatten hbp
  | cons p a =>
    cases b with
    | nil =>
      have hy : y = [] := by simpa using (List.append_eq_nil_iff.mp h).2
      subst y
      exact atMost_nil _
    | cons q b =>
      have hp := hap p List.mem_cons_self
      have hq := hbp q List.mem_cons_self
      have ha' : ∀ s ∈ a, s.reverse = s := fun s hs => hap s (List.mem_cons_of_mem _ hs)
      have hb' : ∀ s ∈ b, s.reverse = s := fun s hs => hbp s (List.mem_cons_of_mem _ hs)
      by_cases hp0 : p = []
      · subst p
        have h' : a.flatten ++ y = (q :: b).flatten := by simpa using h
        exact (cut_blocks a (q :: b) y ha' hbp h').weaken (by simp)
      by_cases hq0 : q = []
      · subst q
        have h' : (p :: a).flatten ++ y = b.flatten := by simpa using h
        exact (cut_blocks (p :: a) b y hap hb' h').weaken (by simp)
      have h' : p ++ (a.flatten ++ y) = q ++ b.flatten := by
        simpa [List.append_assoc] using h
      rcases List.append_eq_append_iff.mp h' with ⟨r, hr, ha⟩ | ⟨r, hr, hb⟩
      · obtain ⟨c, hc, hcp, hcl⟩ := two_after_palindromic_prefix (y := r) hp (by rw [← hr]; exact hq)
        have he : a.flatten ++ y = (c ++ b).flatten := by simpa [hc] using ha
        have hb'' : ∀ s ∈ c ++ b, s.reverse = s := by
          intro s hs
          exact (List.mem_append.mp hs).elim (hcp s) (hb' s)
        exact (cut_blocks a (c ++ b) y ha' hb'' he).weaken (by simp; omega)
      · obtain ⟨c, hc, hcp, hcl⟩ := two_after_palindromic_prefix (y := r) hq (by rw [← hr]; exact hp)
        have he : (c ++ a).flatten ++ y = b.flatten := by simpa [hc, List.append_assoc] using hb.symm
        have ha'' : ∀ s ∈ c ++ a, s.reverse = s := by
          intro s hs
          exact (List.mem_append.mp hs).elim (hcp s) (ha' s)
        exact (cut_blocks (c ++ a) b y ha'' hb' he).weaken (by simp; omega)
termination_by a.flatten.length + a.length + b.length
decreasing_by
  · subst_vars
    simp
  · subst_vars
    simp
  · subst_vars
    have hp' : 0 < p.length := List.length_pos_iff.mpr hp0
    simp
    omega
  · have hqr : p.length = q.length + r.length := by simpa using congrArg List.length hr
    have hq' : 0 < q.length := List.length_pos_iff.mpr hq0
    subst_vars
    simp_all
    omega

theorem AtMost.cut {n m : ℕ} {x y : List α} (hx : AtMost n x) (hxy : AtMost m (x ++ y)) :
    AtMost (n + m) y := by
  obtain ⟨a, rfl, hap, hal⟩ := hx
  obtain ⟨b, hb, hbp, hbl⟩ := hxy
  exact (cut_blocks a b y hap hbp hb.symm).weaken (Nat.add_le_add hal hbl)

theorem suffix_bound (n : ℕ) (ps : List (List α)) (k : ℕ) (a x y : List α)
    (hp : ∀ p ∈ ps, p.reverse = p) (ha : AtMost k a)
    (hw : PrefixWidth n (a ++ ps.flatten)) (hxy : x ++ y = ps.flatten) :
    AtMost (n + k + ps.length - 1) y := by
  induction ps generalizing k a x with
  | nil =>
    have hy : y = [] := (List.append_eq_nil_iff.mp hxy).2
    subst y
    exact atMost_nil _
  | cons p ps ih =>
    have hpal := hp p List.mem_cons_self
    have hp' : ∀ q ∈ ps, q.reverse = q := fun q hq => hp q (List.mem_cons_of_mem _ hq)
    have he : x ++ y = p ++ ps.flatten := hxy
    rcases List.append_eq_append_iff.mp he with ⟨r, hr, hy⟩ | ⟨r, hx, hy⟩
    · have hreflect : p = r.reverse ++ x.reverse := by
        calc
          p = p.reverse := hpal.symm
          _ = r.reverse ++ x.reverse := by rw [hr, List.reverse_append]
      have ht : AtMost n (a ++ r.reverse) := hw
        (a ++ r.reverse) (x.reverse ++ ps.flatten) (by
          change a ++ (p ++ ps.flatten) = (a ++ r.reverse) ++ (x.reverse ++ ps.flatten)
          simp [hreflect, List.append_assoc])
      have hmid : AtMost (k + n) r := by simpa using (ha.cut ht).reverse
      rw [hy]
      exact (hmid.append (AtMost.flatten hp')).weaken (by simp; omega)
    · have ha' := ha.append (atMost_one hpal)
      have hw' : PrefixWidth n ((a ++ p) ++ ps.flatten) := by
        simpa only [List.append_assoc, List.flatten_cons] using hw
      exact (ih (k+1) (a ++ p) r hp' ha' hw' hy.symm).weaken (by simp; omega)

/-- The answer is negative: every factor has palindromic length at most 2n−1. -/
theorem factor_width_lt_twice {n : ℕ} {w x y z : List α}
    (hw : PrefixWidth n w) (he : w = x ++ y ++ z) :
    AtMost (2 * n - 1) y := by
  obtain ⟨ps, hps, hp, hlen⟩ := hw (x ++ y) z he
  have hw' : PrefixWidth n (([] : List α) ++ ps.flatten) := by
    intro u v huv
    simp only [List.nil_append] at huv
    exact hw u (v ++ z) (by rw [he, ← hps, huv, List.append_assoc])
  exact (suffix_bound n ps 0 [] x y hp (atMost_nil 0) hw' hps.symm).weaken (by omega)

/-- A finite interval of a one-sided infinite word. -/
def segment (w : ℕ → α) (start len : ℕ) : List α :=
  List.ofFn (fun i : Fin len => w (start + i.val))

@[simp] theorem length_segment (w : ℕ → α) (start len : ℕ) :
    (segment w start len).length = len := by simp [segment]

theorem segment_add (w : ℕ → α) (start a b : ℕ) :
    segment w start (a + b) = segment w start a ++ segment w (start + a) b := by
  simp [segment, List.ofFn_add, Nat.add_assoc]

/-- The same sharp upper bound for every finite factor of an infinite word. -/
theorem infinite_factor_width_lt_twice (w : ℕ → α) (n start len : ℕ)
    (hp : ∀ k, AtMost n (segment w 0 k)) :
    AtMost (2 * n - 1) (segment w start len) := by
  have hwidth : PrefixWidth n (segment w 0 (start + len)) := by
    intro x y hxy
    have hsize : start + len = x.length + y.length := by
      simpa using congrArg List.length hxy
    have he : segment w 0 x.length ++ segment w (0 + x.length) y.length = x ++ y := by
      rw [← segment_add, ← hsize, hxy]
    have hx := List.append_inj_left he (length_segment ..)
    rw [← hx]
    exact hp x.length
  exact factor_width_lt_twice (x := segment w 0 start) (z := []) hwidth
    (by simpa using segment_add w 0 start len)

end PalindromicWidth

#print axioms PalindromicWidth.factor_width_lt_twice
#print axioms PalindromicWidth.infinite_factor_width_lt_twice
