import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic

open Filter Finset Real
open scoped Topology

namespace Daroczy

noncomputable section

def jump (x : ℝ) (k : ℕ) : ℝ := (x + k) * (x + k + 1)
def tail (x : ℝ) (k : ℕ) : ℝ := x / (x + k)
def weight (x : ℝ) (k : ℕ) : ℝ := x / jump x k

theorem jump_pos {x : ℝ} (hx : 0 < x) (k : ℕ) : 0 < jump x k := by
  unfold jump
  positivity

theorem weight_nonneg {x : ℝ} (hx : 0 < x) (k : ℕ) : 0 ≤ weight x k :=
  (div_pos hx (jump_pos hx k)).le

theorem jump_ge {x : ℝ} (hx : 0 < x) (k : ℕ) : x * (x + 1) ≤ jump x k := by
  simp only [jump]
  have hk : 0 ≤ (k : ℝ) := by positivity
  exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)

theorem weight_diff {x : ℝ} (hx : 0 < x) (k : ℕ) :
    weight x k = tail x k - tail x (k + 1) := by
  simp only [weight, jump, tail, Nat.cast_add, Nat.cast_one]
  have a : 0 < x + (k : ℝ) := by positivity
  have b : 0 < x + (k : ℝ) + 1 := by positivity
  field_simp
  ring

theorem weight_sum_range {x : ℝ} (hx : 0 < x) (n : ℕ) :
    ∑ k ∈ range n, weight x k = 1 - tail x n := by
  induction n with
  | zero => simp [tail, hx.ne']
  | succ n ih => rw [sum_range_succ, ih, weight_diff hx n]; ring

theorem weight_sum {x : ℝ} (hx : 0 < x) : HasSum (weight x) 1 := by
  have h : Tendsto (tail x) atTop (𝓝 0) := by
    have ht : Tendsto (fun (k : ℕ) => x + (k : ℝ)) atTop atTop := by
      refine tendsto_atTop.2 fun C => ?_
      filter_upwards [(tendsto_atTop.1 (tendsto_natCast_atTop_atTop (R := ℝ))) (C-x)] with k hk
      linarith
    change Tendsto (fun k : ℕ => x / (x + (k : ℝ))) atTop (𝓝 0)
    convert ht.inv_tendsto_atTop.const_mul x using 1
    · funext k; simp [div_eq_mul_inv]
    · simp
  have hsum : Summable (weight x) := summable_of_sum_range_le (c := 1) (weight_nonneg hx) (fun n => by
    rw [weight_sum_range hx]
    have : 0 ≤ tail x n := by unfold tail; positivity
    linarith)
  have h1 := hsum.hasSum.tendsto_sum_nat
  have h2 : Tendsto (fun n => ∑ k ∈ range n, weight x k) atTop (𝓝 1) := by
    simpa only [weight_sum_range hx, sub_zero] using tendsto_const_nhds.sub h
  exact tendsto_nhds_unique h1 h2 ▸ hsum.hasSum

def logStep (x : ℝ) (k : ℕ) : ℝ := Real.log ((x + k + 1) / x)

theorem logStep_nonneg {x : ℝ} (hx : 0 < x) (k : ℕ) : 0 ≤ logStep x k := by
  apply Real.log_nonneg
  rw [le_div_iff₀ hx]
  have : 0 ≤ (k : ℝ) := by positivity
  linarith

theorem logStep_zero {x : ℝ} (hx : 1 ≤ x) : logStep x 0 ≤ 1 := by
  have h : 0 < x := by linarith
  have hu : 0 < (x + 1) / x := by positivity
  have hb : (x + 1) / x ≤ 2 := (div_le_iff₀ h).2 (by linarith)
  simpa only [logStep, Nat.cast_zero, add_zero] using (Real.log_le_sub_one_of_pos hu).trans (by linarith)

theorem logStep_diff {x : ℝ} (hx : 0 < x) (k : ℕ) :
    logStep x (k+1) - logStep x k ≤ (x + k + 1)⁻¹ := by
  have ht : 0 < x + (k : ℝ) + 1 := by positivity
  have ht' : 0 < x + (k : ℝ) + 1 + 1 := by positivity
  simp only [logStep, Nat.cast_add, Nat.cast_one, ← add_assoc]
  rw [Real.log_div (ne_of_gt ht') hx.ne', Real.log_div (ne_of_gt ht) hx.ne']
  rw [sub_sub_sub_cancel_right, ← Real.log_div (ne_of_gt ht') (ne_of_gt ht)]
  apply (Real.log_le_sub_one_of_pos (div_pos ht' ht)).trans
  field_simp
  ring_nf
  exact le_rfl

theorem weighted_step_budget {x : ℝ} (hx : 1 ≤ x) :
    Summable (fun k => weight x k * logStep x k) ∧
    ∑' k, weight x k * logStep x k ≤ 2 := by
  have hx0 : 0 < x := by linarith
  have nonneg : ∀ k, 0 ≤ weight x k * logStep x k := fun k =>
    mul_nonneg (weight_nonneg hx0 k) (logStep_nonneg hx0 k)
  have term : ∀ k, weight x k * logStep x k ≤
      tail x k * logStep x k - tail x (k+1) * logStep x (k+1) + weight x k := by
    intro k
    have a : 0 < x + (k : ℝ) := by positivity
    have b : 0 < x + (k : ℝ) + 1 := by positivity
    have htail : 0 ≤ tail x (k+1) := by unfold tail; positivity
    have h₁ := mul_le_mul_of_nonneg_left (logStep_diff hx0 k) htail
    have h₂ : tail x (k+1) * (x + k + 1)⁻¹ ≤ weight x k := by
      simp only [tail, weight, jump, Nat.cast_add, Nat.cast_one, ← add_assoc]
      rw [← div_eq_mul_inv, div_div]
      exact div_le_div_of_nonneg_left hx0.le (mul_pos a b) (mul_le_mul_of_nonneg_right (by linarith : x + (k : ℝ) ≤ x + (k : ℝ) + 1) b.le)
    have h₃ := h₁.trans h₂
    rw [weight_diff hx0 k]
    rw [weight_diff hx0 k] at h₃
    nlinarith
  have bound : ∀ n, ∑ k ∈ range n, weight x k * logStep x k ≤ 2 := by
    intro n
    calc
      _ ≤ ∑ k ∈ range n, (tail x k * logStep x k - tail x (k+1) * logStep x (k+1) + weight x k) :=
        sum_le_sum (fun k _ => term k)
      _ = tail x 0 * logStep x 0 - tail x n * logStep x n + (1 - tail x n) := by
        rw [sum_add_distrib, weight_sum_range hx0, Finset.sum_range_sub' (fun k => tail x k * logStep x k)]
      _ ≤ 2 := by
        have htail : 0 ≤ tail x n := by unfold tail; positivity
        have hn := mul_nonneg htail (logStep_nonneg hx0 n)
        have h0 := logStep_zero hx
        simp only [tail, Nat.cast_zero, add_zero, div_self hx0.ne', one_mul]
        change 0 ≤ x / (x + ↑n) at htail
        change 0 ≤ x / (x + ↑n) * logStep x n at hn
        linarith
  exact ⟨summable_of_sum_range_le nonneg bound, Real.tsum_le_of_sum_range_le nonneg bound⟩


def average (f : ℝ → ℝ) (x : ℝ) : ℝ := ∑' k, weight x k * f (jump x k)

theorem summable_average {f : ℝ → ℝ} {x M : ℝ} (hx : 0 < x)
    (hf : ∀ y > 0, |f y| ≤ M) : Summable (fun k => weight x k * f (jump x k)) := by
  refine ((weight_sum hx).summable.mul_right M).of_norm_bounded fun k => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (weight_nonneg hx k)]
  exact mul_le_mul_of_nonneg_left (hf _ (jump_pos hx k)) (weight_nonneg hx k)

theorem average_range {f : ℝ → ℝ} {x : ℝ} (hx : 0 < x)
    (hf : ∀ y > 0, 1 ≤ f y ∧ f y ≤ 3) : 1 ≤ average f x ∧ average f x ≤ 3 := by
  have hw := weight_sum hx
  have he := summable_average (f := f) hx (M := 3) fun y hy => by
    rw [abs_of_nonneg (by linarith [(hf y hy).1])]
    exact (hf y hy).2
  constructor
  · rw [← hw.tsum_eq]
    exact hw.summable.tsum_le_tsum (fun k => by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (hf _ (jump_pos hx k)).1
        (weight_nonneg hx k)) he
  · rw [← show (∑' k, weight x k * 3) = 3 by rw [tsum_mul_right, hw.tsum_eq, one_mul]]
    exact he.tsum_le_tsum (fun k => mul_le_mul_of_nonneg_left (hf _ (jump_pos hx k)).2
      (weight_nonneg hx k)) (hw.summable.mul_right 3)

def phaseRate : ℝ := 2 * π / Real.log 2

def phase (x : ℝ) : ℝ := 2 + Real.cos (phaseRate * Real.log (Real.log (max 2 x)))

theorem phase_range (x : ℝ) : 1 ≤ phase x ∧ phase x ≤ 3 := by
  unfold phase
  constructor
  · linarith [Real.neg_one_le_cos (phaseRate * Real.log (Real.log (max 2 x)))]
  · linarith [Real.cos_le_one (phaseRate * Real.log (Real.log (max 2 x)))]

theorem rate_pos : 0 < phaseRate := by
  unfold phaseRate
  exact div_pos (by positivity) (Real.log_pos (by norm_num))

theorem log_jump_ge {x : ℝ} (hx : 2 ≤ x) (k : ℕ) :
    2 * Real.log x ≤ Real.log (jump x k) := by
  have hx' : 0 < x := by linarith
  have h := Real.log_le_log (mul_pos hx' hx') ((by nlinarith : x*x ≤ x*(x+1)).trans (jump_ge hx' k))
  rw [Real.log_mul hx'.ne' hx'.ne'] at h
  linarith

theorem phase_step {x : ℝ} (hx : 2 ≤ x) (k : ℕ) :
    |phase (jump x k) - phase x| ≤ phaseRate * (logStep x k / Real.log x) := by
  have hx0 : 0 < x := by linarith
  have hl : 0 < Real.log x := Real.log_pos (by linarith)
  have hJ : 2 ≤ jump x k := by
    have hj := jump_ge hx0 k
    nlinarith
  have hLj : 0 < Real.log (jump x k) := Real.log_pos (by linarith)
  have hL := log_jump_ge hx k
  have hperiod : Real.cos (phaseRate * Real.log (2 * Real.log x)) =
      Real.cos (phaseRate * Real.log (Real.log x)) := by
    rw [Real.log_mul (by norm_num) hl.ne', mul_add]
    have hr : phaseRate * Real.log 2 = 2 * π := by
      unfold phaseRate
      field_simp [ne_of_gt (Real.log_pos (by norm_num : 1 < (2 : ℝ)))]
    rw [hr, add_comm, Real.cos_add_two_pi]
  have hrlog : Real.log (jump x k) - 2 * Real.log x ≤ 2 * logStep x k := by
    have ht : 0 < x + (k : ℝ) := by positivity
    have ht' : 0 < x + (k : ℝ) + 1 := by positivity
    have h := Real.log_le_log ht (show x + (k : ℝ) ≤ x + (k : ℝ) + 1 by linarith)
    simp only [jump, logStep, Real.log_mul ht.ne' ht'.ne', Real.log_div ht'.ne' hx0.ne']
    linarith
  have hrlog' : 0 ≤ Real.log (Real.log (jump x k)) - Real.log (2 * Real.log x) :=
    sub_nonneg.mpr (Real.log_le_log (by positivity) hL)
  have hh : Real.log (Real.log (jump x k)) - Real.log (2 * Real.log x) ≤
      logStep x k / Real.log x := by
    rw [← Real.log_div hLj.ne' (by positivity)]
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    have hef := (div_le_div_of_nonneg_right hrlog (show 0 ≤ 2 * Real.log x by positivity))
    calc
      _ = (Real.log (jump x k) - 2 * Real.log x) / (2 * Real.log x) := by field_simp
      _ ≤ (2 * logStep x k) / (2 * Real.log x) := hef
      _ = _ := by ring
  simp only [phase, max_eq_right hx, max_eq_right hJ, add_sub_add_left_eq_sub]
  rw [← hperiod]
  refine (Real.abs_cos_sub_cos_le _ _).trans ?_
  rw [← mul_sub, abs_of_nonneg (mul_nonneg rate_pos.le hrlog')]
  exact mul_le_mul_of_nonneg_left hh rate_pos.le


def barrier (x : ℝ) : ℝ :=
  if 2 ≤ x then (Real.log x)⁻¹ else (2 / Real.log 2) * Real.exp (3 / x)

def errorScale : ℝ := 2 + 2 * phaseRate

theorem errorScale_pos : 0 < errorScale := by unfold errorScale; linarith [rate_pos]

theorem barrier_pos {x : ℝ} (_hx : 0 < x) : 0 < barrier x := by
  have hl : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  unfold barrier
  split_ifs with h
  · exact inv_pos.mpr (Real.log_pos (by linarith))
  · positivity

theorem barrier_step {x : ℝ} (hx : 0 < x) (k : ℕ) :
    barrier (jump x k) ≤ barrier x / 2 := by
  have hy := jump_pos hx k
  have hxy := jump_ge hx k
  have h2l : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  by_cases hbig : 2 ≤ x
  · have hJ : 2 ≤ jump x k := by nlinarith
    have hl := log_jump_ge hbig k
    simp only [barrier, ite_eq_left hJ, ite_eq_left hbig]
    have hL : 0 < Real.log x := Real.log_pos (by linarith)
    rw [show (Real.log x)⁻¹ / 2 = (2 * Real.log x)⁻¹ by field_simp]
    exact inv_anti₀ (by positivity) hl
  · have hE : 1 ≤ Real.exp (3 / x) := Real.one_le_exp (by positivity)
    by_cases hJ : 2 ≤ jump x k
    · simp only [barrier, ite_eq_left hJ, ite_eq_right hbig]
      have log_next := Real.log_le_log (show 0 < (2 : ℝ) by norm_num) hJ
      calc
        _ ≤ (Real.log (2 : ℝ))⁻¹ := inv_anti₀ h2l log_next
        _ ≤ (Real.log (2 : ℝ))⁻¹ * Real.exp (3/x) := le_mul_of_one_le_right (by positivity) hE
        _ = _ := by ring
    · have hinv : 3 / jump x k + 1 ≤ 3 / x := by
        have hbound := div_le_div_of_nonneg_left (show (0 : ℝ) ≤ 3 by norm_num)
          (mul_pos hx (by positivity : 0 < x+1)) hxy
        have hh : 3 / (x * (x+1)) + 1 ≤ 3/x := by
          have hp : 0 < x * (x+1) := by positivity
          have hp' : 0 < x+1 := by positivity
          have hEq : 3 / x - 3 / (x * (x+1)) = 3/(x+1) := by field_simp; ring
          have hLe : 1 ≤ 3/(x+1) := (le_div_iff₀ hp').2 (by linarith [lt_of_not_ge hbig])
          linarith
        linarith
      have hExp := Real.exp_le_exp.mpr hinv
      rw [Real.exp_add] at hExp
      have he : (2 : ℝ) ≤ Real.exp 1 := by
        linarith [Real.add_one_le_exp (1 : ℝ)]
      simp only [barrier, ite_eq_right hJ, ite_eq_right hbig]
      have hm := mul_le_mul_of_nonneg_left he (Real.exp_pos (3/jump x k)).le
      have hFin : Real.exp (3 / jump x k) ≤ Real.exp (3/x) / 2 := by linarith
      have h := mul_le_mul_of_nonneg_left hFin (show 0 ≤ 2 / Real.log (2 : ℝ) by positivity)
      convert h using 1
      ring

theorem average_diff_bound {f g : ℝ → ℝ} {x M : ℝ} {v : ℕ → ℝ}
    (hx : 0 < x) (hf : ∀ y > 0, |f y| ≤ 3) (hg : ∀ y > 0, |g y| ≤ 3)
    (hv : HasSum v M) (hb : ∀ k, weight x k * |f (jump x k) - g (jump x k)| ≤ v k) :
    |average f x - average g x| ≤ M := by
  rw [average, average, ← (summable_average hx hf).tsum_sub (summable_average hx hg)]
  rw [← Real.norm_eq_abs]
  refine tsum_of_norm_bounded (E := ℝ) hv ?_
  intro k
  rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg (weight_nonneg hx k)]
  exact hb k

theorem first_step {x : ℝ} (hx : 0 < x) :
    |average phase x - phase x| ≤ errorScale * barrier x := by
  have hp : ∀ y > 0, |phase y| ≤ 3 := fun y _ => by
    rw [abs_of_nonneg (by linarith [(phase_range y).1])]
    exact (phase_range y).2
  by_cases hbig : 2 ≤ x
  · have hL : 0 < Real.log x := Real.log_pos (by linarith)
    have h := weighted_step_budget (show 1 ≤ x by linarith)
    have hb : |average phase x - average (fun _ => phase x) x| ≤
        (phaseRate / Real.log x) * (∑' k, weight x k * logStep x k) := by
      apply average_diff_bound hx hp (fun _ _ => hp x hx) (h.1.hasSum.mul_left _)
      intro k
      have hTerm := mul_le_mul_of_nonneg_left (phase_step hbig k) (weight_nonneg hx k)
      convert hTerm using 1
      ring
    have hconst : average (fun _ => phase x) x = phase x := by
      rw [average, tsum_mul_right, (weight_sum hx).tsum_eq, one_mul]
    rw [hconst] at hb
    refine hb.trans ?_
    rw [barrier, ite_eq_left hbig, ← div_eq_mul_inv, errorScale]
    have he := mul_le_mul_of_nonneg_left h.2 (div_nonneg rate_pos.le hL.le)
    exact he.trans (by field_simp; linarith)
  · have hP := average_range hx (fun y _ => phase_range y)
    have hA : |average phase x - phase x| ≤ 2 := abs_le.2 (by constructor <;> linarith [(phase_range x).1, (phase_range x).2])
    apply hA.trans
    have hlog : Real.log (2 : ℝ) ≤ 1 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
    have h1 : 2 ≤ 2 / Real.log (2 : ℝ) := (le_div_iff₀ (Real.log_pos (by norm_num))).2 (by linarith)
    have h2 : 1 ≤ Real.exp (3/x) := Real.one_le_exp (by positivity)
    have h3 : 1 ≤ errorScale := by unfold errorScale; linarith [rate_pos]
    rw [barrier, ite_eq_right hbig]
    have h4 := le_mul_of_one_le_right (show 0 ≤ 2 / Real.log (2 : ℝ) by positivity) h2
    exact (h1.trans h4).trans (le_mul_of_one_le_left (by positivity) h3)


def approximant : ℕ → ℝ → ℝ
  | 0 => phase
  | n+1 => average (approximant n)

theorem approximant_range (n : ℕ) {x : ℝ} (hx : 0 < x) :
    1 ≤ approximant n x ∧ approximant n x ≤ 3 := by
  induction n generalizing x with
  | zero => exact phase_range x
  | succ n ih => exact average_range hx fun _ hy => ih hy

theorem approximant_abs (n : ℕ) {x : ℝ} (hx : 0 < x) : |approximant n x| ≤ 3 := by
  rw [abs_of_nonneg (by linarith [(approximant_range n hx).1])]
  exact (approximant_range n hx).2

def geometricError (x : ℝ) (n : ℕ) : ℝ := errorScale * barrier x * (1/2 : ℝ) ^ n

theorem diff_bound (n : ℕ) {x : ℝ} (hx : 0 < x) :
    |approximant (n+1) x - approximant n x| ≤ geometricError x n := by
  induction n generalizing x with
  | zero => simpa [approximant, geometricError] using first_step hx
  | succ n ih =>
      change |average (approximant (n+1)) x - average (approximant n) x| ≤ geometricError x (n+1)
      have hs := (weight_sum hx).mul_right (geometricError x (n+1))
      simp only [one_mul] at hs
      refine average_diff_bound hx (fun _ hy => approximant_abs (n+1) hy)
        (fun _ hy => approximant_abs n hy) hs fun k => ?_
      apply mul_le_mul_of_nonneg_left _ (weight_nonneg hx k)
      refine (ih (jump_pos hx k)).trans ?_
      unfold geometricError
      rw [pow_succ]
      have h := mul_le_mul_of_nonneg_left (barrier_step hx k) errorScale_pos.le
      have h' := mul_le_mul_of_nonneg_right h (show 0 ≤ (1/2 : ℝ)^n by positivity)
      convert h' using 1
      ring

theorem geometricError_sum (x : ℝ) : HasSum (geometricError x) (errorScale * barrier x * 2) :=
  hasSum_geometric_two.mul_left (errorScale * barrier x)

def limitProfile (x : ℝ) : ℝ := phase x + ∑' n, (approximant (n+1) x - approximant n x)

theorem differences_summable {x : ℝ} (hx : 0 < x) :
    Summable (fun n => approximant (n+1) x - approximant n x) :=
  (geometricError_sum x).summable.of_norm_bounded (fun n => by
    simpa only [Real.norm_eq_abs] using diff_bound n hx)

theorem limitProfile_cv {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n => approximant n x) atTop (𝓝 (limitProfile x)) := by
  unfold limitProfile
  have h := (differences_summable hx).hasSum.tendsto_sum_nat.const_add (phase x)
  refine h.congr fun n => ?_
  rw [Finset.sum_range_sub (fun i => approximant i x)]
  simp [approximant]

theorem limitProfile_range {x : ℝ} (hx : 0 < x) :
    1 ≤ limitProfile x ∧ limitProfile x ≤ 3 :=
  ⟨ge_of_tendsto' (limitProfile_cv hx) (fun n => (approximant_range n hx).1),
   le_of_tendsto' (limitProfile_cv hx) (fun n => (approximant_range n hx).2)⟩

theorem limitProfile_error {x : ℝ} (hx : 0 < x) :
    |limitProfile x - phase x| ≤ errorScale * barrier x * 2 := by
  rw [limitProfile, add_sub_cancel_left, ← Real.norm_eq_abs]
  exact tsum_of_norm_bounded (geometricError_sum x) (fun n => by
    simpa only [Real.norm_eq_abs] using diff_bound n hx)

theorem limitProfile_fixed {x : ℝ} (hx : 0 < x) : average limitProfile x = limitProfile x := by
  have hv : Tendsto (fun n => average (approximant n) x) atTop (𝓝 (average limitProfile x)) := by
    apply tendsto_tsum_of_dominated_convergence ((weight_sum hx).summable.mul_right 3)
    · exact fun k => (limitProfile_cv (jump_pos hx k)).const_mul (weight x k)
    · refine Eventually.of_forall fun n k => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (weight_nonneg hx k)]
      exact mul_le_mul_of_nonneg_left (approximant_abs n (jump_pos hx k)) (weight_nonneg hx k)
  have h := (limitProfile_cv hx).comp (tendsto_add_atTop_nat 1)
  exact tendsto_nhds_unique hv h

def solution (x : ℝ) : ℝ := limitProfile x / x

theorem solution_tsum {x : ℝ} (hx : 0 < x) : HasSum (fun k => solution (jump x k)) (solution x) := by
  have hp : ∀ y > 0, |limitProfile y| ≤ 3 := fun y hy => by
    rw [abs_of_nonneg (by linarith [(limitProfile_range hy).1])]
    exact (limitProfile_range hy).2
  have h := ((summable_average hx hp).hasSum.div_const x)
  change HasSum (fun k => weight x k * limitProfile (jump x k) / x) (average limitProfile x / x) at h
  rw [limitProfile_fixed hx] at h
  convert h using 1
  funext k
  unfold solution weight
  field_simp [(jump_pos hx k).ne', hx.ne']
  rfl

theorem solution_equation {x : ℝ} (hx : 0 < x) : solution x = solution (x+1) + solution (x*(x+1)) := by
  have h := (solution_tsum hx).summable.tsum_eq_zero_add
  rw [(solution_tsum hx).tsum_eq] at h
  have hJ : ∀ k, jump x (k+1) = jump (x+1) k := by
    intro k
    simp only [jump, Nat.cast_add, Nat.cast_one]
    ring
  simp only [hJ] at h
  rw [(solution_tsum (by positivity : 0 < x+1)).tsum_eq] at h
  simpa [jump, add_comm] using h


theorem phase_continuousAt (x : ℝ) : ContinuousAt phase x := by
  have hmax : ContinuousAt (fun y : ℝ => max 2 y) x := continuousAt_const.max continuousAt_id
  have hmx : 1 < max (2 : ℝ) x := (by norm_num : (1 : ℝ) < 2).trans_le (le_max_left _ _)
  have hl : ContinuousAt (fun y : ℝ => Real.log (max 2 y)) x :=
    (Real.continuousAt_log (by linarith : max (2 : ℝ) x ≠ 0)).comp' hmax
  have hll : ContinuousAt (fun y : ℝ => Real.log (Real.log (max 2 y))) x :=
    (Real.continuousAt_log (Real.log_pos hmx).ne').comp' (f := fun y : ℝ => Real.log (max 2 y)) hl
  exact continuousAt_const.add (Real.continuous_cos.continuousAt.comp' (continuousAt_const.mul hll))

theorem average_continuousAt {f : ℝ → ℝ} {x : ℝ} (hx : 0 < x)
    (hc : ∀ y > 0, ContinuousAt f y) (hb : ∀ y > 0, |f y| ≤ 3) :
    ContinuousAt (average f) x := by
  let a := x / 2
  have ha : 0 < a := by dsimp [a]; positivity
  have hnear := Ioo_mem_nhds (show a < x by dsimp [a]; linarith) (show x < 2*x by linarith)
  change Tendsto (average f) (𝓝 x) (𝓝 (average f x))
  apply tendsto_tsum_of_dominated_convergence ((weight_sum ha).summable.mul_right 12)
  · intro k
    have hj : Continuous (fun y => jump y k) := by unfold jump; fun_prop
    have hw : ContinuousAt (fun y => weight y k) x := continuousAt_id.div hj.continuousAt (jump_pos hx k).ne'
    exact hw.mul ((hc _ (jump_pos hx k)).comp' (f := fun y => jump y k) hj.continuousAt)
  · filter_upwards [hnear] with y hy k
    have hy0 := ha.trans hy.1
    have hw : weight y k ≤ weight a k * 4 := by
      have hj : jump a k ≤ jump y k := by
        unfold jump
        exact mul_le_mul (by linarith [hy.1]) (by linarith [hy.1]) (by positivity) (by positivity)
      calc
        _ ≤ y / jump a k := div_le_div_of_nonneg_left hy0.le (jump_pos ha k) hj
        _ ≤ (4*a) / jump a k := div_le_div_of_nonneg_right (by dsimp [a]; linarith [hy.2]) (jump_pos ha k).le
        _ = _ := by unfold weight; ring
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (weight_nonneg hy0 k)]
    calc
      _ ≤ weight y k * 3 := mul_le_mul_of_nonneg_left (hb _ (jump_pos hy0 k)) (weight_nonneg hy0 k)
      _ ≤ weight a k * 12 := by linarith

theorem approximant_continuousAt (n : ℕ) {x : ℝ} (hx : 0 < x) :
    ContinuousAt (approximant n) x := by
  induction n generalizing x with
  | zero => exact phase_continuousAt x
  | succ n ih => exact average_continuousAt hx (fun _ hy => ih hy) (fun _ hy => approximant_abs n hy)

theorem barrier_bounded {a x : ℝ} (ha : 0 < a) (h : a ≤ x) :
    barrier x ≤ 2 / Real.log 2 * Real.exp (3/a) := by
  have hL : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hE : 1 ≤ Real.exp (3/a) := Real.one_le_exp (by positivity)
  unfold barrier
  split_ifs with hx
  · calc
      _ ≤ (Real.log (2 : ℝ))⁻¹ := inv_anti₀ hL (Real.log_le_log (by norm_num) hx)
      _ ≤ 2 / Real.log (2 : ℝ) := by rw [← one_div]; gcongr; norm_num
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hE
  · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_left (by norm_num) ha h)) (by positivity)

theorem limitProfile_continuousAt {x : ℝ} (hx : 0 < x) : ContinuousAt limitProfile x := by
  let a := x/2
  let B := 2 / Real.log (2 : ℝ) * Real.exp (3/a)
  have ha : 0 < a := by dsimp [a]; positivity
  have hnear := Ioi_mem_nhds (show a < x by dsimp [a]; linarith)
  apply (phase_continuousAt x).add
  apply tendsto_tsum_of_dominated_convergence (hasSum_geometric_two.summable.mul_left (errorScale*B))
  · exact fun n => (approximant_continuousAt (n+1) hx).sub (approximant_continuousAt n hx)
  · filter_upwards [hnear] with y hy n
    rw [Real.norm_eq_abs]
    refine (diff_bound n (ha.trans hy)).trans ?_
    unfold geometricError
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (barrier_bounded ha hy.le)
      errorScale_pos.le) (by positivity)

theorem phase_scale {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x => phase (c*x) - phase x) atTop (𝓝 0) := by
  have ht : Tendsto (fun (x : ℝ) => c*x) atTop atTop := tendsto_id.const_mul_atTop hc
  have h_inv := Real.tendsto_log_atTop.inv_tendsto_atTop
  have hr : Tendsto (fun x => Real.log (c*x) / Real.log x) atTop (𝓝 1) := by
    have hh : Tendsto (fun x => 1 + Real.log c * (Real.log x)⁻¹) atTop (𝓝 1) := by
      convert (h_inv.const_mul (Real.log c)).const_add 1 using 1
      simp
    refine hh.congr' ?_
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    have hx0 : 0 < x := by linarith
    have hL : 0 < Real.log x := Real.log_pos (by linarith)
    rw [Real.log_mul hc.ne' hx0.ne']
    field_simp
    ring
  have hd : Tendsto (fun x => Real.log (Real.log (c*x)) - Real.log (Real.log x)) atTop (𝓝 0) := by
    have h := (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp hr
    rw [Real.log_one] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (2 : ℝ), (tendsto_atTop.1 ht) 2] with x hx hcx
    have hxL : 0 < Real.log x := Real.log_pos (by linarith)
    have hcxL : 0 < Real.log (c*x) := Real.log_pos (by linarith)
    exact Real.log_div hcxL.ne' hxL.ne'
  refine squeeze_zero_norm' (a := fun x => phaseRate * ‖Real.log (Real.log (c*x)) - Real.log (Real.log x)‖) ?_ ?_
  · filter_upwards [eventually_ge_atTop (2 : ℝ), (tendsto_atTop.1 ht) 2] with x hx hcx
    simp only [phase, max_eq_right hx, max_eq_right hcx, add_sub_add_left_eq_sub]
    rw [Real.norm_eq_abs]
    refine (Real.abs_cos_sub_cos_le _ _).trans_eq ?_
    rw [← mul_sub, abs_mul, abs_of_nonneg rate_pos.le, Real.norm_eq_abs]
  · simpa only [Function.comp_apply, norm_zero, mul_zero] using (tendsto_norm.comp hd).const_mul phaseRate

theorem limitProfile_phase_asymptotic :
    Tendsto (fun x => limitProfile x - phase x) atTop (𝓝 0) := by
  refine squeeze_zero_norm' (a := fun x => (errorScale*2) * (Real.log x)⁻¹) ?_ ?_
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    have hb := limitProfile_error (by linarith : 0 < x)
    rw [barrier, ite_eq_left hx] at hb
    simpa only [Real.norm_eq_abs, mul_right_comm errorScale] using hb
  · convert Real.tendsto_log_atTop.inv_tendsto_atTop.const_mul (errorScale*2) using 1
    simp

theorem solution_regularVariation (c : ℝ) (hc : 0 < c) :
    Tendsto (fun x => solution (c*x) / solution x) atTop (𝓝 c⁻¹) := by
  have ht : Tendsto (fun (x : ℝ) => c*x) atTop atTop := tendsto_id.const_mul_atTop hc
  have hd : Tendsto (fun x => limitProfile (c*x) - limitProfile x) atTop (𝓝 0) := by
    have hp := limitProfile_phase_asymptotic.comp ht
    have hr := (hp.add (phase_scale hc)).sub limitProfile_phase_asymptotic
    simp only [add_zero, sub_zero] at hr
    refine hr.congr fun x => ?_
    dsimp [Function.comp_def]
    ring
  have hdiff : Tendsto (fun x => solution (c*x) / solution x - c⁻¹) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun x => ‖limitProfile (c*x) - limitProfile x‖ / c) ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      have hG := (limitProfile_range hx).1
      have hG0 : 0 < limitProfile x := by linarith
      have hEQ : solution (c*x) / solution x - c⁻¹ =
          (limitProfile (c*x) - limitProfile x)/(c * limitProfile x) := by
        unfold solution
        field_simp
      rw [hEQ, Real.norm_eq_abs, abs_div, abs_of_nonneg (mul_nonneg hc.le hG0.le)]
      apply div_le_div_of_nonneg_left (abs_nonneg _) hc
      exact le_mul_of_one_le_right hc.le hG
    · simpa only [Function.comp_apply, norm_zero, zero_div] using (tendsto_norm.comp hd).div_const c
  have hh := hdiff.add_const c⁻¹
  simpa only [sub_add_cancel, zero_add] using hh


def sample (z : ℝ) (n : ℕ) : ℝ := Real.exp ((2 : ℝ)^n * z)

theorem sample_tendsto {z : ℝ} (hz : 0 < z) : Tendsto (sample z) atTop atTop := by
  exact Real.tendsto_exp_atTop.comp ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).atTop_mul_const hz)

theorem phase_sample {z : ℝ} (hz : 1 ≤ z) (n : ℕ) :
    phase (sample z n) = 2 + Real.cos (phaseRate * Real.log z) := by
  have hz0 : 0 < z := by linarith
  have hp : 1 ≤ (2 : ℝ)^n := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hx : 2 ≤ sample z n := by
    unfold sample
    have h : 1 ≤ (2 : ℝ)^n * z := one_le_mul_of_one_le_of_one_le hp hz
    linarith [Real.add_one_le_exp ((2 : ℝ)^n * z)]
  rw [phase, max_eq_right hx, sample, Real.log_exp, Real.log_mul (by positivity) hz0.ne',
    Real.log_pow, mul_add]
  have hr : phaseRate * ((n : ℝ) * Real.log 2) = (n : ℝ) * (2*π) := by
    unfold phaseRate
    have : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
    field_simp
  rw [hr, add_comm ((n : ℝ) * (2*π)), Real.cos_add_nat_mul_two_pi]

theorem limitProfile_sample {z : ℝ} (hz : 1 ≤ z) :
    Tendsto (fun n => limitProfile (sample z n)) atTop (𝓝 (2 + Real.cos (phaseRate * Real.log z))) := by
  have h := (limitProfile_phase_asymptotic.comp (sample_tendsto (by linarith : 0 < z))).add_const
    (2 + Real.cos (phaseRate * Real.log z))
  rw [zero_add] at h
  refine h.congr fun n => ?_
  change limitProfile (sample z n) - phase (sample z n) + (2 + Real.cos (phaseRate * Real.log z)) = _
  rw [phase_sample hz, sub_add_cancel]

theorem limitProfile_sample_high :
    Tendsto (fun n => limitProfile (sample 1 n)) atTop (𝓝 3) := by
  convert limitProfile_sample (z := 1) le_rfl using 2
  norm_num

theorem limitProfile_sample_low :
    Tendsto (fun n => limitProfile (sample (Real.exp (Real.log 2 / 2)) n)) atTop (𝓝 1) := by
  let z := Real.exp (Real.log (2 : ℝ)/2)
  have hz : 1 ≤ z := Real.one_le_exp (by positivity)
  have hzP : phaseRate * Real.log z = π := by
    dsimp [z, phaseRate]
    rw [Real.log_exp]
    have : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
    field_simp
  have h := limitProfile_sample hz
  rw [hzP, Real.cos_pi, show (2 : ℝ) + -1 = 1 by norm_num] at h
  exact h

theorem solution_not_reciprocal : ¬ ∃ C : ℝ, ∀ x > 0, solution x = C / x := by
  rintro ⟨C, hc⟩
  have ht (z : ℝ) : Tendsto (fun n => limitProfile (sample z n)) atTop (𝓝 C) := by
    refine tendsto_const_nhds.congr fun n => ?_
    have hx : 0 < sample z n := Real.exp_pos _
    exact ((div_left_inj₀ hx.ne').mp (hc _ hx)).symm
  have h₁ := tendsto_nhds_unique (ht 1) limitProfile_sample_high
  have h₂ := tendsto_nhds_unique (ht _) limitProfile_sample_low
  linarith

/-- Counterexample to the regular-variation uniqueness question in Baron–Jarczyk §6. -/
theorem daroczy_regular_variation_nonunique :
    ∃ f : ℝ → ℝ,
      (∀ x > 0, 0 < f x ∧ ContinuousAt f x ∧ f x = f (x+1) + f (x*(x+1))) ∧
      (∀ c > 0, Tendsto (fun x => f (c*x) / f x) atTop (𝓝 c⁻¹)) ∧
      (¬ ∃ C : ℝ, ∀ x > 0, f x = C / x) := by
  use solution
  refine ⟨?_, solution_regularVariation, solution_not_reciprocal⟩
  intro x hx
  have hG := (limitProfile_range hx).1
  exact ⟨div_pos (by linarith) hx, (limitProfile_continuousAt hx).div continuousAt_id hx.ne', solution_equation hx⟩

end

end Daroczy
