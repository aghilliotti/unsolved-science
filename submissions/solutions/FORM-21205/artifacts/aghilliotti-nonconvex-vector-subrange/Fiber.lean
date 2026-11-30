import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

open Set MeasureTheory

namespace Sofi

theorem mass_zero_or_one {Ω : Type*} [m : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : Set Ω) (hA : MeasurableSet A)
    (C : Set (Set Ω)) (hC : m = MeasurableSpace.generateFrom C) (hPi : IsPiSystem C)
    (hcentred : ∀ B ∈ C, μ (B ∩ A) = μ A * μ B) :
    (μ A).toReal = 0 ∨ (μ A).toReal = 1 := by
  let ν := μ.restrict A
  let η := μ A • μ
  have eq_measures : ν = η := by
    apply ext_of_generate_finite C hC hPi
    · intro B hB
      have hBm : MeasurableSet B := hC.symm ▸ MeasurableSpace.measurableSet_generateFrom hB
      simpa only [ν, η, Measure.restrict_apply hBm, smul_apply, smul_eq_mul]
        using hcentred B hB
    · simp [ν, η, Measure.restrict_apply]
  have hmass : μ A = μ A * μ A := by
    have heq := congrArg (fun ν : Measure Ω => ν A) eq_measures
    simpa [ν, η, Measure.restrict_apply hA, smul_apply, smul_eq_mul] using heq
  have hreal := congrArg ENNReal.toReal hmass
  rw [ENNReal.toReal_mul] at hreal
  have prod_zero : (μ A).toReal * ((μ A).toReal - 1) = 0 := by linarith
  exact (mul_eq_zero.mp prod_zero).imp id sub_eq_zero.mp

theorem closure_misses_midpoint {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (S : Set V) (f g : V →L[ℝ] ℝ)
    (hS : ∀ z ∈ S, f z = 0 ∨ g z = 0)
    (x y : V) (hx : x ∈ S) (hy : y ∈ S) (hfx : f x ≠ 0) (hgy : g y ≠ 0) :
    ¬ Convex ℝ (closure S) := by
  intro convex
  let A : Set V := {z | f z = 0}
  let B : Set V := {z | g z = 0}
  have closed_A : IsClosed A := isClosed_eq f.continuous continuous_const
  have closed_B : IsClosed B := isClosed_eq g.continuous continuous_const
  have sub : closure S ⊆ A ∪ B := closure_minimal (fun z hz => hS z hz) (closed_A.union closed_B)
  have hgyx : g x = 0 := (hS x hx).resolve_left hfx
  have hfyy : f y = 0 := (hS y hy).resolve_right hgy
  have midpoint_mem : (1/2 : ℝ) • x + (1/2 : ℝ) • y ∈ closure S :=
    convex (subset_closure hx) (subset_closure hy)
      (show (0 : ℝ) ≤ 1/2 by norm_num) (show (0 : ℝ) ≤ 1/2 by norm_num)
      (show (1/2 : ℝ) + 1/2 = 1 by norm_num)
  rcases sub midpoint_mem with hz | hz
  · change f ((1/2 : ℝ) • x + (1/2 : ℝ) • y) = 0 at hz
    simp only [map_add, map_smul, hfyy, smul_eq_mul, mul_zero, add_zero] at hz
    exact hfx ((mul_eq_zero.mp hz).resolve_left (by norm_num))
  · change g ((1/2 : ℝ) • x + (1/2 : ℝ) • y) = 0 at hz
    simp only [map_add, map_smul, hgyx, smul_eq_mul, mul_zero, zero_add] at hz
    exact hgy ((mul_eq_zero.mp hz).resolve_left (by norm_num))

theorem first_half_centered_moment :
    (1/2 : ℚ) * (1/2 - (1/2) * (1/2)) = 1/8 := by norm_num

end Sofi
