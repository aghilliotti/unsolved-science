import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

open Filter Finset

namespace GeometricPartition

/-- The exponent in the `j`-th position of row `i`, both indexed from zero. -/
def position (i j : ℕ) : ℕ := 2 ^ i * (2 * j + 1)

lemma position_pos (i j : ℕ) : 0 < position i j := by
  unfold position
  positivity

lemma position_factorization (i j : ℕ) : (position i j).factorization 2 = i := by
  have hn : ¬ 2 ∣ (2 * j + 1) := by omega
  unfold position
  rw [Nat.factorization_mul (by positivity) (by omega), Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hn, add_zero, Nat.prime_two.factorization_pow]
  simp

lemma position_injective (i j k l : ℕ) (h : position i j = position k l) :
    i = k ∧ j = l := by
  have he : i = k := by
    simpa only [position_factorization] using congrArg (fun n : ℕ => n.factorization 2) h
  subst k
  have hf : 2 * j + 1 = 2 * l + 1 := Nat.eq_of_mul_eq_mul_left (by positivity) h
  omega

lemma position_surjective {p : ℕ} (hp : 0 < p) : ∃ i j, position i j = p := by
  obtain ⟨i, _, ⟨j, rfl⟩, h⟩ := Nat.exists_eq_two_pow_mul_odd hp.ne'
  exact ⟨i, j, h.symm⟩

/-- All positive exponents occur in exactly one of the geometric rows. -/
theorem unique_geometric_row {p : ℕ} (hp : 0 < p) :
    ∃! row : ℕ × ℕ, position row.1 row.2 = p := by
  obtain ⟨i, j, h⟩ := position_surjective hp
  refine ⟨(i, j), h, ?_⟩
  rintro ⟨k, l⟩ hk
  obtain ⟨rfl, rfl⟩ := position_injective k l i j (hk.trans h.symm)
  rfl

/-- The total of weight values below a given strict cutoff. -/
noncomputable def smallMass (a : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑' i, if a i < t then a i else 0

/-- Genuine gaps in the ordered subsum set, including ties at the cutoff. -/
theorem subsum_cutoff_gap (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hs : Summable a) (t : ℝ) (choose : ℕ → Bool) :
    (∑' i, if choose i then a i else 0) ≤ smallMass a t ∨
      t ≤ ∑' i, if choose i then a i else 0 := by
  let chosen : ℕ → ℝ := fun i => if choose i then a i else 0
  have hc₀ : ∀ i, 0 ≤ chosen i := by intro i; exact ite_nonneg (ha i) le_rfl
  have hc : Summable chosen := Summable.of_nonneg_of_le hc₀ (by
    intro i
    unfold chosen
    split <;> first | rfl | exact ha i) hs
  by_cases hbig : ∃ i, choose i = true ∧ t ≤ a i
  · obtain ⟨i, hi, hit⟩ := hbig
    right
    have hle := hc.le_tsum i (fun j _ => hc₀ j)
    simpa [chosen, hi] using hit.trans (by simpa [chosen, hi] using hle)
  · left
    unfold smallMass
    have hsmall : Summable (fun i => if a i < t then a i else 0) :=
      Summable.of_nonneg_of_le (fun i => ite_nonneg (ha i) le_rfl)
        (by intro i; split <;> first | rfl | exact ha i) hs
    refine hc.tsum_le_tsum (fun i => ?_) hsmall
    cases hi : choose i
    · simp only [Bool.false_eq_true, ite_false]
      exact ite_nonneg (ha i) le_rfl
    · have hlt : a i < t := lt_of_not_ge (fun hle => hbig ⟨i, hi, hle⟩)
      simp [hlt]

private noncomputable def remainder (a : ℕ → ℝ) (x : ℝ) : ℕ → ℝ
  | 0 => x
  | n + 1 =>
    if a n ≤ remainder a x n then remainder a x n - a n else remainder a x n

/-- If every digit is at most its succeeding tail, all targets in the total interval occur. -/
theorem greedy_subsum_interval (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i) (hs : Summable a)
    (htail : ∀ n, a n ≤ ∑' k : ℕ, a (k + (n + 1)))
    (x : ℝ) (hx₀ : 0 ≤ x) (hx : x ≤ ∑' k, a k) :
    ∃ choose : ℕ → Bool, (∑' i, if choose i then a i else 0) = x := by
  let R : ℕ → ℝ := fun n => ∑' k : ℕ, a (k + n)
  have hsplit (n : ℕ) : R n = a n + R (n + 1) := by
    have hinj : Function.Injective (fun k : ℕ => k + n) := fun _ _ h => Nat.add_right_cancel h
    simpa [R, Function.comp_def, Nat.add_comm 1 n, Nat.add_assoc] using
      (hs.comp_injective hinj).tsum_eq_zero_add
  have hbound : ∀ n, 0 ≤ remainder a x n ∧ remainder a x n ≤ R n := by
    intro n
    induction n with
    | zero => simpa [remainder, R] using And.intro hx₀ hx
    | succ n ih =>
      have hsplit' := hsplit n
      have htail' : a n ≤ R (n + 1) := htail n
      simp only [remainder]
      split <;> constructor <;> linarith [ih.1, ih.2]
  let choose : ℕ → Bool := fun n => decide (a n ≤ remainder a x n)
  let selected : ℕ → ℝ := fun n => if choose n then a n else 0
  have hselected : Summable selected := Summable.of_nonneg_of_le
    (fun n => ite_nonneg (ha n) le_rfl)
    (by intro n; unfold selected; split <;> first | rfl | exact ha n) hs
  have hpartial : ∀ n, (∑ k ∈ Finset.range n, selected k) = x - remainder a x n := by
    intro n
    induction n with
    | zero => simp [remainder]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      simp only [remainder, selected, choose, decide_eq_true_eq]
      split <;> ring
  have hR : Tendsto R atTop (nhds 0) := tendsto_sum_nat_add a
  have hrem : Tendsto (remainder a x) atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hR
      (fun n => (hbound n).1) (fun n => (hbound n).2)
  have hlim : Tendsto (fun n => ∑ k ∈ Finset.range n, selected k) atTop (nhds x) := by
    simpa only [hpartial, sub_zero] using tendsto_const_nhds.sub hrem (a := x)
  exact ⟨choose, tendsto_nhds_unique hselected.hasSum.tendsto_sum_nat hlim⟩

/-- For sorted nonnegative summable digits, the whole interval occurs exactly under tail dominance. -/
theorem every_target_iff_tail_dominance (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hs : Summable a) (hsorted : Antitone a) :
    (∀ x : ℝ, 0 ≤ x → x ≤ (∑' i, a i) →
      ∃ choose : ℕ → Bool, (∑' i, if choose i then a i else 0) = x) ↔
      ∀ n, a n ≤ ∑' k : ℕ, a (k + (n + 1)) := by
  constructor
  · intro hall n
    by_contra! hgap
    let R : ℝ := ∑' k : ℕ, a (k + (n + 1))
    let x : ℝ := (R + a n) / 2
    have hR₀ : 0 ≤ R := tsum_nonneg fun _ => ha _
    have hxlo : R < x := by dsimp [R, x] at *; linarith
    have hxhi : x < a n := by dsimp [R, x] at *; linarith
    have hx₀ : 0 ≤ x := hR₀.trans hxlo.le
    have hx : x ≤ ∑' i, a i := hxhi.le.trans (hs.le_tsum n fun i _ => ha i)
    obtain ⟨choose, hchoose⟩ := hall x hx₀ hx
    let chosen : ℕ → ℝ := fun i => if choose i then a i else 0
    have hc₀ : ∀ i, 0 ≤ chosen i := fun i => ite_nonneg (ha i) le_rfl
    have hca : ∀ i, chosen i ≤ a i := by
      intro i
      unfold chosen
      split <;> first | rfl | exact ha i
    have hc := Summable.of_nonneg_of_le hc₀ hca hs
    have hno : ∀ i ≤ n, choose i = false := by
      intro i hin
      cases hv : choose i
      · rfl
      · have hval : chosen i = a i := by simp [chosen, hv]
        have htsum : ∑' j, chosen j = x := hchoose
        have hbound := hc.le_tsum i (fun j _ => hc₀ j)
        rw [hval, htsum] at hbound
        exact False.elim (not_le_of_gt hxhi ((hsorted hin).trans hbound))
    have hpref : (∑ i ∈ Finset.range (n+1), chosen i) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hin : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      simp [chosen, hno i hin]
    have htsum : ∑' i, chosen i = x := hchoose
    have htail := hc.sum_add_tsum_nat_add (n+1)
    rw [hpref, zero_add, htsum] at htail
    have hinj : Function.Injective (fun k : ℕ => k + (n + 1)) :=
      fun _ _ he => Nat.add_right_cancel he
    have hbound : (∑' k : ℕ, chosen (k + (n+1))) ≤ R :=
      (hc.comp_injective hinj).tsum_le_tsum (fun k => hca _) (hs.comp_injective hinj)
    exact (not_le_of_gt hxlo) (htail ▸ hbound)
  · intro htail x hx₀ hx
    exact greedy_subsum_interval a ha hs htail x hx₀ hx

end GeometricPartition
