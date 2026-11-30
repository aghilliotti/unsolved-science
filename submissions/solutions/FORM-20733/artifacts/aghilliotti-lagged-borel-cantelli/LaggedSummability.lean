import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.Tactic

open Filter

namespace LaggedSummability

noncomputable def error (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ (n + 1)

noncomputable def prob (m n : ℕ) : ℝ :=
  if n % m = 0 then 1 - error n else error n

lemma error_pos (n : ℕ) : 0 < error n := by
  unfold error
  positivity

lemma error_le_half (n : ℕ) : error n ≤ 1 / 2 := by
  unfold error
  rw [pow_succ]
  have h : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  nlinarith

lemma error_summable : Summable error := by
  change Summable (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1))
  simpa only [pow_succ] using
    (summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_right (1 / 2)

lemma prob_range (m n : ℕ) : 0 < prob m n ∧ prob m n < 1 := by
  have hp := error_pos n
  have hl := error_le_half n
  unfold prob
  split <;> constructor <;> linarith

lemma products_summable (m : ℕ) : Summable (fun n => prob m n * (1 - prob m (n + m))) := by
  have hi : Function.Injective (fun n : ℕ => n + m) := fun _ _ h => Nat.add_right_cancel h
  have hs : Summable (fun n : ℕ => error n + error (n + m)) :=
    error_summable.add (error_summable.comp_injective hi)
  apply Summable.of_nonneg_of_le _ _ hs
  · intro n
    exact mul_nonneg (prob_range m n).1.le (sub_nonneg.mpr (prob_range m (n + m)).2.le)
  · intro n
    have hp := prob_range m n
    have hq := prob_range m (n + m)
    have e := error_pos n
    have f := error_pos (n + m)
    unfold prob at hp hq ⊢
    rw [Nat.add_mod_right] at hq ⊢
    by_cases h : n % m = 0
    · simp only [h, ite_true]
      nlinarith [mul_nonneg e.le f.le]
    · simp only [h, ite_false]
      nlinarith [mul_nonneg e.le f.le]

lemma not_summable_of_ge_half {f : ℕ → ℝ} (h : ∀ n, 1 / 2 ≤ f n) : ¬ Summable f := by
  intro hs
  have ht := hs.tendsto_atTop_zero
  have hm : (∀ᶠ n in atTop, f n < 1/2) := ht.eventually (gt_mem_nhds (by norm_num))
  obtain ⟨n, hn⟩ := hm.exists
  exact (not_lt_of_ge (h n)) hn

lemma left_diverges {m : ℕ} (hm : 1 < m) : ¬ Summable (prob m) := by
  intro hs
  have hi : Function.Injective (fun k : ℕ => k * m) := by
    intro x y h
    exact Nat.eq_of_mul_eq_mul_right (by omega) h
  apply not_summable_of_ge_half _ (hs.comp_injective hi)
  intro n
  change 1 / 2 ≤ prob m (n * m)
  simp only [prob, Nat.mul_mod_left, ite_true]
  linarith [error_le_half (n * m)]

lemma right_diverges {m : ℕ} (hm : 1 < m) : ¬ Summable (fun n => 1 - prob m n) := by
  intro hs
  have hi : Function.Injective (fun k : ℕ => k * m + 1) := by
    intro x y h
    exact Nat.eq_of_mul_eq_mul_right (by omega) (Nat.add_right_cancel h)
  apply not_summable_of_ge_half _ (hs.comp_injective hi)
  intro n
  have hmod : (n * m + 1) % m = 1 := by
    rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hm]
  change 1 / 2 ≤ 1 - prob m (n * m + 1)
  simp only [prob, hmod, Nat.one_ne_zero, ite_false]
  linarith [error_le_half (n * m + 1)]

/-- Index `n = 0` represents the first event in the printed statement. -/
theorem counterexample_every_lag {m : ℕ} (hm : 1 < m) :
    ∃ p : ℕ → ℝ, (∀ n, 0 < p n ∧ p n < 1) ∧
      Summable (fun n => p n * (1 - p (n + m))) ∧
      ¬ Summable p ∧ ¬ Summable (fun n => 1 - p n) :=
  ⟨prob m, prob_range m, products_summable m, left_diverges hm, right_diverges hm⟩

section Events

open MeasureTheory Set
open scoped unitInterval

noncomputable def endpoint (m n : ℕ) : I :=
  ⟨prob m n, (prob_range m n).1.le, (prob_range m n).2.le⟩

noncomputable def event (m n : ℕ) : Set I := Iio (endpoint m n)

lemma event_measure (m n : ℕ) :
    (volume (event m n)).toReal = prob m n := by
  rw [event, unitInterval.volume_Iio]
  exact ENNReal.toReal_ofReal (prob_range m n).1.le

lemma complement_measure (m n : ℕ) :
    (volume (event m n)ᶜ).toReal = 1 - prob m n := by
  rw [event, compl_Iio, unitInterval.volume_Ici]
  exact ENNReal.toReal_ofReal (sub_nonneg.mpr (prob_range m n).2.le)

/-- The lagged implication fails for measurable events on a probability space for each lag > 1. -/
theorem counterexample_events_every_lag {m : ℕ} (hm : 1 < m) :
    ∃ A : ℕ → Set I, (∀ n, MeasurableSet (A n)) ∧
      Summable (fun n => (volume (A n)).toReal * (volume (A (n + m))ᶜ).toReal) ∧
      ¬ Summable (fun n => (volume (A n)).toReal) ∧
      ¬ Summable (fun n => (volume (A n)ᶜ).toReal) := by
  refine ⟨event m, fun _ => measurableSet_Iio, ?_, ?_, ?_⟩
  · simpa only [event_measure, complement_measure] using products_summable m
  · simpa only [event_measure] using left_diverges hm
  · simpa only [complement_measure] using right_diverges hm

end Events

end LaggedSummability
