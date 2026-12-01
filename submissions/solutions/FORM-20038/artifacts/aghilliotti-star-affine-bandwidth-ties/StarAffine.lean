import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace StarAffineScheduling

noncomputable section

/-- Linear rates and fixed startup times in Beaumont et al.'s one-round model. -/
structure Worker where
  inverseBandwidth : ℝ
  computationTime : ℝ
  communicationStartup : ℝ
  computationStartup : ℝ
  bandwidth_pos : 0 < inverseBandwidth
  computation_pos : 0 < computationTime

def Worker.rate (i : Worker) : ℝ :=
  1 / (i.inverseBandwidth + i.computationTime)

def Worker.residualFactor (i : Worker) : ℝ :=
  i.computationTime / (i.inverseBandwidth + i.computationTime)

def Worker.tieScore (i : Worker) : ℝ :=
  i.computationStartup - i.computationTime * i.communicationStartup / i.inverseBandwidth

def Worker.chunk (i : Worker) (time : ℝ) : ℝ :=
  (time - i.communicationStartup - i.computationStartup) * i.rate

def Worker.remaining (i : Worker) (time : ℝ) : ℝ :=
  time - i.communicationStartup - i.inverseBandwidth * i.chunk time

theorem Worker.rate_pos (i : Worker) : 0 < i.rate :=
  one_div_pos.mpr (add_pos i.bandwidth_pos i.computation_pos)

theorem Worker.residualFactor_pos (i : Worker) : 0 < i.residualFactor :=
  div_pos i.computation_pos (add_pos i.bandwidth_pos i.computation_pos)

theorem Worker.residualFactor_lt_one (i : Worker) : i.residualFactor < 1 := by
  unfold residualFactor
  apply (div_lt_one (add_pos i.bandwidth_pos i.computation_pos)).mpr
  linarith only [i.bandwidth_pos]

theorem Worker.rate_factor (i : Worker) :
    i.inverseBandwidth * i.rate + i.residualFactor = 1 := by
  unfold rate residualFactor
  field_simp [ne_of_gt (add_pos i.bandwidth_pos i.computation_pos)]

theorem Worker.remaining_affine (i : Worker) (time : ℝ) :
    i.remaining time = i.residualFactor * time +
      (1 - i.residualFactor) * i.tieScore := by
  unfold remaining chunk rate residualFactor tieScore
  field_simp [ne_of_gt i.bandwidth_pos, ne_of_gt (add_pos i.bandwidth_pos i.computation_pos)]
  ring

def residualSlope : List Worker → ℝ
  | [] => 1
  | i :: rest => i.residualFactor * residualSlope rest

def capacitySlope : List Worker → ℝ
  | [] => 0
  | i :: rest => i.rate + i.residualFactor * capacitySlope rest

theorem residualSlope_pos (workers : List Worker) : 0 < residualSlope workers := by
  induction workers with
  | nil => norm_num [residualSlope]
  | cons i rest ih =>
      exact mul_pos i.residualFactor_pos ih

/-- The telescoping bound for every actual suffix with no faster link than the pair. -/
theorem suffix_bound (workers : List Worker) (g : ℝ)
    (h : ∀ i ∈ workers, g ≤ i.inverseBandwidth) :
    g * capacitySlope workers ≤ 1 - residualSlope workers := by
  induction workers with
  | nil => simp [capacitySlope, residualSlope]
  | cons i rest ih =>
      have h_i : g ≤ i.inverseBandwidth := h i (by simp)
      have h_rest : ∀ j ∈ rest, g ≤ j.inverseBandwidth :=
        fun j hj => h j (List.mem_cons_of_mem i hj)
      have first := mul_le_mul_of_nonneg_right h_i i.rate_pos.le
      have later := mul_le_mul_of_nonneg_left (ih h_rest) i.residualFactor_pos.le
      have identity := i.rate_factor
      simp only [capacitySlope, residualSlope]
      nlinarith only [first, later, identity]

theorem suffix_strict_bound (workers : List Worker) (g : ℝ)
    (h : ∀ i ∈ workers, g ≤ i.inverseBandwidth) : g * capacitySlope workers < 1 := by
  linarith only [suffix_bound workers g h, residualSlope_pos workers]

theorem swap_residual (i j : Worker) (time : ℝ) :
    j.remaining (i.remaining time) - i.remaining (j.remaining time) =
      (1 - i.residualFactor) * (1 - j.residualFactor) * (j.tieScore - i.tieScore) := by
  simp only [Worker.remaining_affine]
  ring

/-- Objective contributed by two saturated transfers and the rest of the schedule.
The suffix intercept is omitted since it cancels in the comparison. -/
def pairAndSuffix (i j : Worker) (suffix : List Worker) (time : ℝ) : ℝ :=
  (time - j.remaining (i.remaining time) - i.communicationStartup -
    j.communicationStartup) / i.inverseBandwidth +
  capacitySlope suffix * j.remaining (i.remaining time)

/-- The exact source tie comparison, including the work of later workers. -/
theorem equal_bandwidth_tie_break (i j : Worker) (suffix : List Worker) (time : ℝ)
    (h_equal : i.inverseBandwidth = j.inverseBandwidth)
    (h_suffix : ∀ k ∈ suffix, i.inverseBandwidth ≤ k.inverseBandwidth) :
    pairAndSuffix j i suffix time ≤ pairAndSuffix i j suffix time ↔
      j.tieScore ≤ i.tieScore := by
  have margin : 0 < 1 / i.inverseBandwidth - capacitySlope suffix := by
    apply sub_pos.mpr
    apply (lt_div_iff₀ i.bandwidth_pos).mpr
    simpa only [mul_comm] using suffix_strict_bound suffix i.inverseBandwidth h_suffix
  have positive : 0 < (1 / i.inverseBandwidth - capacitySlope suffix) *
      (1 - i.residualFactor) * (1 - j.residualFactor) :=
    mul_pos (mul_pos margin (sub_pos.mpr i.residualFactor_lt_one))
      (sub_pos.mpr j.residualFactor_lt_one)
  have difference : pairAndSuffix i j suffix time - pairAndSuffix j i suffix time =
      ((1 / i.inverseBandwidth - capacitySlope suffix) *
        (1 - i.residualFactor) * (1 - j.residualFactor)) * (i.tieScore - j.tieScore) := by
    simp only [pairAndSuffix, ← h_equal, div_eq_mul_inv, one_mul]
    calc
      _ = (i.inverseBandwidth⁻¹ - capacitySlope suffix) *
          (i.remaining (j.remaining time) - j.remaining (i.remaining time)) := by ring
      _ = _ := by
        have exchange := swap_residual i j time
        linear_combination -(i.inverseBandwidth⁻¹ - capacitySlope suffix) * exchange
  rw [← sub_nonneg, difference, mul_nonneg_iff_of_pos_left positive, sub_nonneg]

/-- At equal inverse bandwidth, the comparison objective is the actual work of the pair
plus the variable part of the suffix work. -/
theorem pairAndSuffix_is_actual_load (i j : Worker) (suffix : List Worker) (time : ℝ)
    (h_equal : i.inverseBandwidth = j.inverseBandwidth) :
    pairAndSuffix i j suffix time = i.chunk time + j.chunk (i.remaining time) +
      capacitySlope suffix * j.remaining (i.remaining time) := by
  unfold pairAndSuffix
  have pair_work :
      time - j.remaining (i.remaining time) - i.communicationStartup -
        j.communicationStartup =
      i.inverseBandwidth * (i.chunk time + j.chunk (i.remaining time)) := by
    simp only [Worker.remaining, ← h_equal]
    ring
  rw [pair_work]
  field_simp [ne_of_gt i.bandwidth_pos]

/-- In a bandwidth-sorted order, saturating this worker gains strictly over any smaller
feasible chunk once the suffix has its affine capacity. -/
theorem saturation_is_strict (i : Worker) (suffix : List Worker) (time x : ℝ)
    (h_suffix : ∀ k ∈ suffix, i.inverseBandwidth ≤ k.inverseBandwidth)
    (h_small : x < i.chunk time) :
    x + capacitySlope suffix * (time - i.communicationStartup - i.inverseBandwidth * x) <
    i.chunk time + capacitySlope suffix * i.remaining time := by
  have margin : 0 < 1 - i.inverseBandwidth * capacitySlope suffix :=
    sub_pos.mpr (suffix_strict_bound suffix i.inverseBandwidth h_suffix)
  have increase := mul_pos margin (sub_pos.mpr h_small)
  unfold Worker.remaining
  nlinarith only [increase]

/-- With zero startups, the slope gain of sorting an inverted pair is positive. -/
theorem zero_startup_pair_gain (i j : Worker) :
    (i.rate + i.residualFactor * j.rate) -
      (j.rate + j.residualFactor * i.rate) =
      i.rate * j.rate * (j.inverseBandwidth - i.inverseBandwidth) := by
  have ai : i.residualFactor = 1 - i.inverseBandwidth * i.rate := by
    linarith only [i.rate_factor]
  have aj : j.residualFactor = 1 - j.inverseBandwidth * j.rate := by
    linarith only [j.rate_factor]
  rw [ai, aj]
  ring

def firstExample : Worker :=
  ⟨1, 1, 1, 3, by norm_num, by norm_num⟩

def secondExample : Worker :=
  ⟨1, 1, 2, 1, by norm_num, by norm_num⟩

theorem tie_example : pairAndSuffix firstExample secondExample [] 20 = 12 ∧
    pairAndSuffix secondExample firstExample [] 20 = 45 / 4 := by
  norm_num [pairAndSuffix, capacitySlope, firstExample, secondExample,
    Worker.remaining, Worker.chunk, Worker.rate]

end

end StarAffineScheduling
