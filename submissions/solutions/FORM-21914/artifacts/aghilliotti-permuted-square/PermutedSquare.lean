import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.List.Sort
import Mathlib.Tactic

namespace PermutedSquare

def signedValue : List ℤ → ℤ
  | [] => 0
  | x :: xs => x + 10 * signedValue xs

def borrow (x : ℤ) (b : ℕ) : ℕ :=
  if x - (b : ℤ) < 0 then 1 else 0

def normalize : List ℤ → ℕ → List ℕ × ℕ × ℕ
  | [], b => ([], 0, b)
  | x :: xs, b =>
    let c := borrow x b
    let (ds, count, last) := normalize xs c
    ((x - (b : ℤ) + 10 * (c : ℤ)).toNat :: ds, count + c, last)

lemma borrow_le (x : ℤ) (b : ℕ) : borrow x b ≤ 1 := by
  unfold borrow
  split <;> omega

lemma normalize_facts (xs : List ℤ) (b : ℕ) (hb : b ≤ 1)
    (hx : ∀ x ∈ xs, -9 ≤ x ∧ x ≤ 9) :
    let (ds, count, last) := normalize xs b
    (∀ d ∈ ds, d < 10) ∧ ds.length = xs.length ∧ count ≤ xs.length ∧
    (↑(Nat.ofDigits (10 : ℕ) ds) : ℤ) =
      signedValue xs - (b : ℤ) + 10 ^ xs.length * (last : ℤ) ∧
    (ds.sum : ℤ) = xs.sum - (b : ℤ) + 9 * (count : ℤ) + (last : ℤ) := by
  induction xs generalizing b with
  | nil => simp [normalize, signedValue]
  | cons x xs ih =>
    have hr := hx x (by simp)
    have ht := ih (borrow x b) (borrow_le x b) (by
      intro y hy
      exact hx y (by simp [hy]))
    generalize hrec : normalize xs (borrow x b) = res at ht ⊢
    obtain ⟨ds, count, last⟩ := res
    have hc : borrow x b ≤ 1 := borrow_le x b
    have hd₀ : 0 ≤ x - (b : ℤ) + 10 * (borrow x b : ℤ) := by
      unfold borrow
      split <;> omega
    have hd₁ : x - (b : ℤ) + 10 * (borrow x b : ℤ) < 10 := by
      unfold borrow
      split <;> omega
    simp only [normalize, hrec] at ⊢
    have hcast : (↑(x - (b : ℤ) + 10 * (borrow x b : ℤ)).toNat : ℤ) =
        x - (b : ℤ) + 10 * (borrow x b : ℤ) := Int.toNat_of_nonneg hd₀
    simp only [List.length_cons, Nat.ofDigits_cons, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat, List.sum_cons, signedValue, pow_succ] at ⊢
    rcases ht with ⟨hvalid, hl, hn, hv, hs⟩
    refine ⟨?_, by omega, by omega, ?_, ?_⟩
    · intro d hd
      simp only [List.mem_cons] at hd
      rcases hd with rfl | hd
      · omega
      · exact hvalid d hd
    · rw [hcast, hv]
      ring
    · rw [hcast, hs]
      ring

lemma normalize_last (xs : List ℤ) (b : ℕ) (h : 0 < xs.getLastD 0) :
    (normalize xs b).2.2 = 0 ∨ 1 < b := by
  induction xs generalizing b with
  | nil => simp at h
  | cons x xs ih =>
    cases xs with
    | nil =>
      change 0 < x at h
      by_cases hb : b ≤ 1
      · left
        change borrow x b = 0
        simp [borrow, show ¬ x - (b : ℤ) < 0 by omega]
      · exact Or.inr (by omega)
    | cons y ys =>
      have hn : 0 < (y :: ys).getLastD 0 := by simpa using h
      have hrec := ih (borrow x b) hn
      exact Or.inl (hrec.resolve_right (by have := borrow_le x b; omega))

lemma normalize_two (x y : ℤ) (xs : List ℤ) (hx : x < 0) (hy : y ≤ 0) :
    2 ≤ (normalize (x :: y :: xs) 0).2.1 := by
  have h₁ : borrow x 0 = 1 := by simp [borrow, hx]
  have h₂ : borrow y 1 = 1 := by simp [borrow, show y - 1 < 0 by omega]
  simp [normalize, h₁, h₂]

def signedDiff (xs ys : List ℕ) : List ℤ :=
  List.zipWith (fun x y : ℕ => (x : ℤ) - (y : ℤ)) xs ys

lemma signedDiff_value (xs ys : List ℕ) (h : xs.length = ys.length) :
    signedValue (signedDiff xs ys) =
      (↑(Nat.ofDigits (10 : ℕ) xs) : ℤ) - (↑(Nat.ofDigits (10 : ℕ) ys) : ℤ) := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [signedDiff, signedValue]
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      change (x : ℤ) - (y : ℤ) + 10 * signedValue (signedDiff xs ys) = _
      rw [ih ys h, Nat.ofDigits_cons, Nat.ofDigits_cons]
      push_cast
      ring

lemma signedDiff_sum (xs ys : List ℕ) (h : xs.length = ys.length) :
    (signedDiff xs ys).sum = (xs.sum : ℤ) - (ys.sum : ℤ) := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [signedDiff]
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      change (x : ℤ) - (y : ℤ) + (signedDiff xs ys).sum = _
      rw [ih ys h]
      simp only [List.sum_cons, Nat.cast_add]
      ring


lemma diff_len (xs : List ℕ) :
    (signedDiff xs xs.reverse).length = xs.length := by
  simp [signedDiff]

lemma diff_get (xs : List ℕ) (i : ℕ) (hi : i < xs.length) :
    (signedDiff xs xs.reverse)[i]'(by simpa [diff_len] using hi) =
      (xs[i] : ℤ) - (xs[xs.length - 1 - i] : ℤ) := by
  unfold signedDiff
  rw [List.getElem_zipWith, List.getElem_reverse]

lemma getLastD_get (xs : List ℤ) (hx : 0 < xs.length) :
    xs.getLastD 0 = xs[xs.length - 1]'(by omega) := by
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
  rfl

lemma diff_two (xs : List ℕ) (h : 3 ≤ xs.length)
    (hs : xs.Pairwise (· ≤ ·))
    (hne : ¬ ∃ d, ∀ a ∈ xs, a = d) :
    2 ≤ (normalize (signedDiff xs xs.reverse) 0).2.1 ∧
      (normalize (signedDiff xs xs.reverse) 0).2.2 = 0 := by
  have hb : xs[0]'(by omega) < xs[xs.length - 1]'(by omega) := by
    have hr := List.pairwise_iff_getElem.mp hs
    have hh := hr 0 (xs.length - 1) (by omega) (by omega) (by omega)
    by_contra! hy
    have he : xs[0]'(by omega) = xs[xs.length - 1]'(by omega) := by omega
    apply hne
    refine ⟨xs[0]'(by omega), ?_⟩
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    have hlo : xs[0]'(by omega) ≤ xs[i] := by
      by_cases hz : i = 0
      · subst i; rfl
      · exact hr 0 i (by omega) hi (by omega)
    have hhi : xs[i] ≤ xs[xs.length - 1]'(by omega) := by
      by_cases hz : i = xs.length - 1
      · subst i; rfl
      · exact hr i (xs.length - 1) hi (by omega) (by omega)
    omega
  have hmid : xs[1]'(by omega) ≤ xs[xs.length - 1 - 1]'(by omega) := by
    by_cases he : 1 = xs.length - 1 - 1
    · simpa only [← he] using (le_refl xs[1])
    · exact List.pairwise_iff_getElem.mp hs 1 (xs.length - 1 - 1) (by omega)
        (by omega) (by omega)
  have hp : 0 < (signedDiff xs xs.reverse).getLastD 0 := by
    rw [getLastD_get _ (by rw [diff_len]; omega)]
    simp only [diff_len]
    rw [diff_get xs (xs.length - 1) (by omega)]
    have he : xs.length - 1 - (xs.length - 1) = 0 := by omega
    simp only [he]
    omega
  refine ⟨?_, (normalize_last _ _ hp).resolve_right (by omega)⟩
  have aux (zs : List ℤ) (hz : 2 ≤ zs.length)
      (h₀ : zs[0]'(by omega) < 0) (h₁ : zs[1]'(by omega) ≤ 0) :
      2 ≤ (normalize zs 0).2.1 := by
    cases zs with
    | nil => simp at hz
    | cons x zs =>
      cases zs with
      | nil => simp at hz
      | cons y ys => exact normalize_two x y ys h₀ h₁
  refine aux _ (by rw [diff_len]; omega) ?_ ?_
  · rw [diff_get xs 0 (by omega)]
    simp only [Nat.sub_zero]
    omega
  · rw [diff_get xs 1 (by omega)]
    omega

lemma diff_bound (xs : List ℕ) (h : ∀ x ∈ xs, x < 10) :
    ∀ x ∈ signedDiff xs xs.reverse, -9 ≤ x ∧ x ≤ 9 := by
  intro x hx
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem hx
  have hi' : i < xs.length := by simpa only [diff_len] using hi
  rw [← he, diff_get xs i hi']
  have h₁ := h (xs[i]'hi') (List.getElem_mem _)
  have h₂ := h (xs[xs.length - 1 - i]'(by omega)) (List.getElem_mem _)
  omega

def sortDigits (xs : List ℕ) : List ℕ := xs.mergeSort (fun a b => a ≤ b)

def digitSumDiff (xs : List ℕ) : ℕ :=
  (Nat.digits 10 (Nat.ofDigits (10 : ℕ) xs - Nat.ofDigits (10 : ℕ) xs.reverse)).sum

lemma diffBounds (xs : List ℕ) (hx : ∀ x ∈ xs, x < 10) (hl : 3 ≤ xs.length)
    (hs : xs.Pairwise (· ≤ ·)) (hne : ¬ ∃ d, ∀ a ∈ xs, a = d) :
    18 ≤ digitSumDiff xs ∧ 9 ∣ digitSumDiff xs ∧ digitSumDiff xs ≤ 9 * xs.length := by
  have ht := diff_two xs hl hs hne
  have hf := normalize_facts (signedDiff xs xs.reverse) 0 (by omega) (diff_bound xs hx)
  generalize he : normalize (signedDiff xs xs.reverse) 0 = res at ht hf
  obtain ⟨ds, count, last⟩ := res
  simp only [diff_len] at hf
  rcases ht with ⟨hcount, hlast⟩
  rcases hf with ⟨hvalid, hlen, hcap, hvalue, hsum⟩
  change last = 0 at hlast
  change 2 ≤ count at hcount
  have hdlen : xs.length = xs.reverse.length := by simp
  rw [signedDiff_value _ _ hdlen, hlast] at hvalue
  rw [signedDiff_sum _ _ hdlen, List.sum_reverse, hlast] at hsum
  have hn : Nat.ofDigits (10 : ℕ) ds =
      Nat.ofDigits (10 : ℕ) xs - Nat.ofDigits (10 : ℕ) xs.reverse := by omega
  have hsds := Nat.sum_digits_ofDigits_eq_sum (b := 10) (by omega) (l := ds.length)
    (L := ds) ⟨rfl, hvalid⟩
  unfold digitSumDiff
  rw [← hn, hsds]
  have hw : ds.sum = 9 * count := by omega
  exact ⟨by omega, ⟨count, hw⟩, by omega⟩


lemma square_mod16 (n : ℕ) :
    n ^ 2 % 16 = 0 ∨ n ^ 2 % 16 = 1 ∨ n ^ 2 % 16 = 4 ∨ n ^ 2 % 16 = 9 := by
  simp only [Nat.pow_mod n 2 16]
  have h := Nat.mod_lt n (by decide : 0 < 16)
  interval_cases (n % 16) <;> decide

lemma square_not_end_seven (n : ℕ) : n ^ 2 % 5 ≠ 2 := by
  rw [Nat.pow_mod]
  have h := Nat.mod_lt n (by decide : 0 < 5)
  interval_cases (n % 5) <;> decide

lemma square_len (n : ℕ) (h : 10 ≤ n) :
    3 ≤ (Nat.digits 10 (n ^ 2)).length := by
  apply Nat.succ_le_of_lt
  rw [Nat.lt_digits_length_iff (by decide : 1 < 10)]
  norm_num
  nlinarith

lemma square_nonconstant (n : ℕ) (h : 10 ≤ n) :
    ¬ ∃ d, ∀ a ∈ Nat.digits 10 (n ^ 2), a = d := by
  rintro ⟨d, hd⟩
  have hl := square_len n h
  have he := Nat.ofDigits_digits 10 (n ^ 2)
  rw [List.eq_replicate_of_mem hd] at he
  obtain ⟨t, ht⟩ : ∃ t, (Nat.digits 10 (n ^ 2)).length = t + 3 :=
    ⟨(Nat.digits 10 (n ^ 2)).length - 3, by omega⟩
  rw [ht] at he
  have hmem : d ∈ Nat.digits 10 (n ^ 2) := by
    rw [List.eq_replicate_of_mem hd, ht]
    simp
  have hlt : d < 10 := Nat.digits_lt_base (by decide) hmem
  have hdpos : 0 < d := by
    by_contra! hnz
    have hd0 : d = 0 := by omega
    rw [hd0, Nat.ofDigits_replicate_zero] at he
    nlinarith
  have hres := square_mod16 n
  have hshort (hh : n ^ 2 % 16 = (111 * d) % 16) : d = 7 := by
    rw [hh] at hres
    interval_cases d <;> norm_num at hres
    rfl
  have hlong (hh : n ^ 2 % 16 = (1111 * d) % 16) : d = 7 := by
    rw [hh] at hres
    interval_cases d <;> norm_num at hres
    rfl
  have he₇ : d = 7 := by
    cases t with
    | zero =>
      have hh : n ^ 2 = 111 * d := by
        norm_num [List.replicate_succ, Nat.ofDigits] at he
        omega
      exact hshort (by rw [hh])
    | succ t =>
      have hh : n ^ 2 = 1111 * d + 10000 * Nat.ofDigits 10 (List.replicate t d) := by
        simp only [Nat.succ_add, List.replicate_succ, Nat.ofDigits_cons] at he
        omega
      exact hlong (by omega)
  have hr : n ^ 2 % 5 = 2 := by
    rw [he₇, List.replicate_succ, Nat.ofDigits_cons] at he
    omega
  exact square_not_end_seven n hr

def qp (n : ℕ) : ℕ := digitSumDiff (sortDigits (Nat.digits 10 (n ^ 2)))

lemma qp_bounds (n : ℕ) (h : 10 ≤ n) :
    18 ≤ qp n ∧ 9 ∣ qp n ∧ qp n ≤ 9 * (Nat.digits 10 (n ^ 2)).length := by
  have hsort := List.pairwise_mergeSort
    (le := fun a b : ℕ => decide (a ≤ b))
    (by simp; exact fun _ _ _ => le_trans)
    (by intro a b; simp [le_total])
    (Nat.digits 10 (n ^ 2))
  have hperm := List.mergeSort_perm (Nat.digits 10 (n ^ 2)) (fun a b => decide (a ≤ b))
  have hlen : (sortDigits (Nat.digits 10 (n ^ 2))).length = _ := hperm.length_eq
  have hinner : ¬ ∃ d, ∀ a ∈ sortDigits (Nat.digits 10 (n ^ 2)), a = d := by
    simpa [sortDigits, List.mem_mergeSort] using square_nonconstant n h
  unfold qp
  rw [← hlen]
  apply diffBounds
  · intro a ha
    exact Nat.digits_lt_base (by decide) (hperm.mem_iff.mp ha)
  · simpa only [hlen] using square_len n h
  · simpa only [sortDigits, decide_eq_true_eq] using hsort
  · exact hinner

lemma decimal_descent_bound (j : ℕ) (hj : 3 ≤ j) :
    18 * j < 10 ^ (j - 1) := by
  obtain ⟨t, rfl⟩ : ∃ t, j = t + 3 := ⟨j - 3, by omega⟩
  clear hj
  induction t with
  | zero => decide
  | succ t ih =>
    have hexp : t.succ + 3 - 1 = (t + 3 - 1) + 1 := by omega
    rw [hexp, pow_succ]
    omega

lemma qp_descent (n : ℕ) (h : 100 ≤ n) : qp n < n := by
  let j := (Nat.digits 10 n).length
  have hj : 3 ≤ j := by
    apply Nat.succ_le_of_lt
    exact (Nat.lt_digits_length_iff (by decide : 1 < 10) n).2 h
  have hs := Nat.lt_base_pow_length_digits (m := n) (by decide : 1 < 10)
  change n < 10 ^ j at hs
  have hk : (Nat.digits 10 (n ^ 2)).length ≤ 2 * j := by
    apply (Nat.digits_length_le_iff (by decide : 1 < 10) _).2
    rw [Nat.mul_comm, pow_mul]
    exact Nat.pow_lt_pow_left hs (by decide)
  have hn := Nat.base_pow_length_digits_le 10 n (by decide) (show n ≠ 0 by omega)
  change 10 ^ j ≤ 10 * n at hn
  have hj' : j = (j - 1) + 1 := by omega
  have hlow : 10 ^ (j - 1) ≤ n := by
    rw [show 10 ^ j = 10 ^ (j - 1) * 10 by rw [← pow_succ, ← hj']] at hn
    omega
  have hu := (qp_bounds n (by omega)).2.2
  have hd := decimal_descent_bound j hj
  omega

private lemma verify_transition (n : ℕ) (squared diff : List ℕ) (out : ℕ)
    (hsq : Nat.ofDigits (10 : ℕ) squared = n ^ 2)
    (hvalid : ∀ d ∈ squared, d < 10)
    (hlast : ∀ h : squared ≠ [], squared.getLast h ≠ 0)
    (hdiff : Nat.ofDigits (10 : ℕ) (sortDigits squared) -
        Nat.ofDigits (10 : ℕ) (sortDigits squared).reverse = Nat.ofDigits (10 : ℕ) diff)
    (hbound : ∀ d ∈ diff, d < 10)
    (hout : diff.sum = out) : qp n = out := by
  have hs := Nat.digits_ofDigits 10 (by decide) squared hvalid hlast
  rw [hsq] at hs
  unfold qp digitSumDiff
  rw [hs, hdiff, Nat.sum_digits_ofDigits_eq_sum (l := diff.length)
    (by decide : 1 < 10) ⟨rfl, hbound⟩, hout]

private lemma qp_18 : qp 18 = 18 := by
  apply verify_transition 18 [4, 2, 3] [8, 9, 1] 18
  · decide
  · simp
  · simp
  · simp only [sortDigits, List.mergeSort_eq_insertionSort (· ≤ ·)]
    decide +kernel
  · simp
  · decide

private lemma qp_27 : qp 27 = 18 := by
  apply verify_transition 27 [9, 2, 7] [3, 9, 6] 18
  · decide
  · simp
  · simp
  · simp only [sortDigits, List.mergeSort_eq_insertionSort (· ≤ ·)]
    decide +kernel
  · simp
  · decide

private lemma qp_36 : qp 36 = 18 := by
  apply verify_transition 36 [6, 9, 2, 1] [2, 5, 3, 8] 18
  · decide
  · simp
  · simp
  · simp only [sortDigits, List.mergeSort_eq_insertionSort (· ≤ ·)]
    decide +kernel
  · simp
  · decide

private lemma qp_45 : qp 45 = 27 := by
  apply verify_transition 45 [5, 2, 0, 2] [5, 9, 9, 4] 27
  · decide
  · simp
  · simp
  · simp only [sortDigits, List.mergeSort_eq_insertionSort (· ≤ ·)]
    decide +kernel
  · simp
  · decide

private lemma qp_54 : qp 54 = 18 := by
  apply verify_transition 54 [6, 1, 9, 2] [2, 5, 3, 8] 18
  · decide
  · simp
  · simp
  · simp only [sortDigits, List.mergeSort_eq_insertionSort (· ≤ ·)]
    decide +kernel
  · simp
  · decide

private lemma qp_63 : qp 63 = 18 := by
  apply verify_transition 63 [9, 6, 9, 3] [4, 6, 2, 6] 18
  · decide
  · simp
  · simp
  · simp only [sortDigits, List.mergeSort_eq_insertionSort (· ≤ ·)]
    decide +kernel
  · simp
  · decide

private lemma qp_72 : qp 72 = 18 := by
  apply verify_transition 72 [4, 8, 1, 5] [3, 8, 0, 7] 18
  · decide
  · simp
  · simp
  · simp only [sortDigits, List.mergeSort_eq_insertionSort (· ≤ ·)]
    decide +kernel
  · simp
  · decide

private lemma qp_81 : qp 81 = 18 := by
  apply verify_transition 81 [1, 6, 5, 6] [5, 8, 0, 5] 18
  · decide
  · simp
  · simp
  · simp only [sortDigits, List.mergeSort_eq_insertionSort (· ≤ ·)]
    decide +kernel
  · simp
  · decide

private lemma qp_90 : qp 90 = 18 := by
  apply verify_transition 90 [0, 0, 1, 8] [2, 8, 0, 8] 18
  · decide
  · simp
  · simp
  · simp only [sortDigits, List.mergeSort_eq_insertionSort (· ≤ ·)]
    decide +kernel
  · simp
  · decide

private lemma qp_99 : qp 99 = 18 := by
  apply verify_transition 99 [1, 0, 8, 9] [1, 2, 6, 9] 18
  · decide
  · simp
  · simp
  · simp only [sortDigits, List.mergeSort_eq_insertionSort (· ≤ ·)]
    decide +kernel
  · simp
  · decide

lemma qp_fixed : qp 18 = 18 := qp_18

lemma qp_two_steps (n : ℕ) (hl : 18 ≤ n) (hu : n < 100) (hm : 9 ∣ n) :
    qp (qp n) = 18 := by
  obtain ⟨m, rfl⟩ := hm
  have h₂ : 2 ≤ m := by omega
  have h₁₁ : m ≤ 11 := by omega
  interval_cases m <;> norm_num [qp_18, qp_27, qp_36, qp_45, qp_54,
    qp_63, qp_72, qp_81, qp_90, qp_99]

theorem fortes_conjectures : qp 18 = 18 ∧
    ∀ n : ℕ, 10 ≤ n → ∃ k, qp^[k] n = 18 := by
  refine ⟨qp_fixed, ?_⟩
  have aux : ∀ n : ℕ, 18 ≤ n → 9 ∣ n → ∃ k, qp^[k] n = 18 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hl hm
      by_cases hn : n < 100
      · exact ⟨2, qp_two_steps n hl hn hm⟩
      · have hbounds := qp_bounds n (by omega)
        obtain ⟨k, hk⟩ := ih (qp n) (qp_descent n (by omega)) hbounds.1 hbounds.2.1
        exact ⟨k + 1, by simpa only [Function.iterate_succ_apply] using hk⟩
  intro n hn
  have hbounds := qp_bounds n hn
  obtain ⟨k, hk⟩ := aux (qp n) hbounds.1 hbounds.2.1
  exact ⟨k + 1, by simpa only [Function.iterate_succ_apply] using hk⟩

theorem eventual_constancy (n : ℕ) (hn : 10 ≤ n) :
    ∃ k, ∀ t, qp^[t + k] n = 18 := by
  obtain ⟨k, hk⟩ := fortes_conjectures.2 n hn
  exact ⟨k, fun t => by rw [Function.iterate_add_apply, hk, Function.iterate_fixed qp_fixed]⟩

theorem unique_fixed_point (n : ℕ) (hn : 10 ≤ n) :
    qp n = n ↔ n = 18 := by
  constructor
  · intro hp
    obtain ⟨k, hk⟩ := fortes_conjectures.2 n hn
    exact (Function.iterate_fixed hp k).symm.trans hk
  · rintro rfl
    exact qp_fixed

#print axioms fortes_conjectures
#print axioms eventual_constancy
#print axioms unique_fixed_point

end PermutedSquare
