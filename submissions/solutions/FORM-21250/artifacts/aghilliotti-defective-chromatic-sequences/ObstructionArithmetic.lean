import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The source sequence's admissibility and the exact local-lemma arithmetic.
The general probability bound, neighborhood count, and recoloring theorem are in SOLUTION.md. -/

namespace DefectiveChromaticSequence

/-- The `(4, r)`-basic sequence. -/
def level (r d : ℕ) : ℕ :=
  if d < r then 4 else if d < 3 * r then 2 else 1

/-- The Frick–Henning ratio is written as `ceil((j+1)/(i+1)) = (j+i+1)/(i+1)`
with natural-number division on the right. -/
theorem admissible (r i j : ℕ) (hij : i < j) :
    level r j ≤ level r i ∧ level r i ≤ level r j * ((j + i + 1) / (i + 1)) := by
  have quotient_bound (n : ℕ) (h : n * (i + 1) ≤ j + i + 1) :
      n ≤ (j + i + 1) / (i + 1) :=
    (Nat.le_div_iff_mul_le (by omega)).2 h
  have one_le := quotient_bound 1 (by omega)
  have two_le := quotient_bound 2 (by omega)
  by_cases h₁ : i < r
  · by_cases h₂ : j < r
    · simp [level, h₁, h₂]
      omega
    · by_cases h₃ : j < 3 * r
      · simp [level, h₁, h₂, h₃]
        omega
      · have four_le := quotient_bound 4 (by omega)
        simp [level, h₁, h₂, h₃]
        omega
  · by_cases h₂ : i < 3 * r
    · have hj : ¬ j < r := by omega
      by_cases h₃ : j < 3 * r
      · simp [level, h₁, hj, h₂, h₃]
        omega
      · simp [level, h₁, hj, h₂, h₃]
        omega
    · have hj : ¬ j < r := by omega
      have h₃ : ¬ j < 3 * r := by omega
      simp [level, h₁, h₂, hj, h₃, one_le]

theorem levels (r : ℕ) (hr : 0 < r) :
    level r (r - 1) = 4 ∧ level r r = 2 ∧ level r (3 * r) = 1 ∧
      ∀ d < 3 * r, 1 < level r d := by
  have h₁ : r - 1 < r := by omega
  have h₂ : r < 3 * r := by omega
  have h₃ : ¬ 3 * r < r := by omega
  refine ⟨by simp [level, h₁], by simp [level, h₂], by simp [level, h₃], ?_⟩
  intro d hd
  by_cases h : d < r <;> simp [level, h, hd]

/-- Transfer the recoloring implication to nonrealizability of this sequence. -/
theorem excluded_by_recoloring (r maxDegree : ℕ) (r_pos : 0 < r) (profile : ℕ → ℕ)
    (one_iff : ∀ d, profile d = 1 ↔ maxDegree ≤ d)
    (recoloring : maxDegree ≤ 3 * r → profile r ≤ 2 → profile (r - 1) ≤ 3) :
    profile ≠ level r := by
  intro heq
  have predicted := levels r r_pos
  have h_degree : maxDegree ≤ 3 * r := (one_iff _).1 (heq ▸ predicted.2.2.1)
  have h_two : profile r ≤ 2 := by rw [heq, predicted.2.1]
  have h_three := recoloring h_degree h_two
  rw [heq, predicted.1] at h_three
  omega

theorem moment_ratio : ((5 / 6 + (1 / 6) * (5 / 2) : ℚ) ^ 3) / (5 / 2) =
    25 / 32 := by norm_num

def eventBound (r : ℕ) : ℚ := (5 / 6) ^ (r + 1) + (1 / 6) * (25 / 32) ^ r

def dependencyPlusOne (r : ℕ) : ℚ := 9 * (r : ℚ) ^ 2 + 1

private theorem event_nonneg (r : ℕ) : 0 ≤ eventBound r := by
  unfold eventBound
  positivity

private theorem dependency_nonneg (r : ℕ) : 0 ≤ dependencyPlusOne r := by
  unfold dependencyPlusOne
  positivity

private theorem event_step (r : ℕ) : eventBound (r + 1) ≤ (5 / 6 : ℚ) * eventBound r := by
  have ht : 0 ≤ (25 / 32 : ℚ) ^ r := by positivity
  have h : (1 / 6 : ℚ) * (25 / 32) ^ r * (25 / 32) ≤
      (5 / 6) * ((1 / 6) * (25 / 32) ^ r) := by linarith
  unfold eventBound
  rw [pow_succ (5 / 6 : ℚ) (r + 1), pow_succ (25 / 32 : ℚ) r]
  linarith [h]

private theorem dependency_step (r : ℕ) (hr : 64 ≤ r) :
    dependencyPlusOne (r + 1) ≤ (65 / 64 : ℚ) ^ 2 * dependencyPlusOne r := by
  have hr' : (64 : ℚ) ≤ (r : ℚ) := by exact_mod_cast hr
  have hu : (r : ℚ) + 1 ≤ (65 / 64) * (r : ℚ) := by linarith
  have hu0 : 0 ≤ (r : ℚ) + 1 := by positivity
  have hu' := pow_le_pow_left₀ hu0 hu 2
  unfold dependencyPlusOne
  push_cast
  nlinarith [hu']

/-- Clear denominators in the base case, then prove each step by rational bounds. -/
theorem localLemma_arithmetic (r : ℕ) (hr : 64 ≤ r) :
    3 * dependencyPlusOne r * eventBound r < 1 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hr
  clear hr
  induction n with
  | zero => norm_num [dependencyPlusOne, eventBound]
  | succ n ih =>
    rw [← Nat.add_assoc]
    let r := 64 + n
    change 3 * dependencyPlusOne (r + 1) * eventBound (r + 1) < 1
    change 3 * dependencyPlusOne r * eventBound r < 1 at ih
    have step := mul_le_mul (dependency_step r (by omega)) (event_step r)
      (event_nonneg (r + 1)) (mul_nonneg (by positivity) (dependency_nonneg r))
    have ratio : (65 / 64 : ℚ) ^ 2 * (5 / 6) = 21125 / 24576 := by norm_num
    calc
      3 * dependencyPlusOne (r + 1) * eventBound (r + 1)
        = 3 * (dependencyPlusOne (r + 1) * eventBound (r + 1)) := by ring
      _ ≤ 3 * ((65 / 64 : ℚ) ^ 2 * dependencyPlusOne r * ((5 / 6) * eventBound r)) :=
        mul_le_mul_of_nonneg_left step (by norm_num)
      _ = ((65 / 64 : ℚ) ^ 2 * (5 / 6)) * (3 * dependencyPlusOne r * eventBound r) := by ring
      _ < 1 := by rw [ratio]; linarith

end DefectiveChromaticSequence
