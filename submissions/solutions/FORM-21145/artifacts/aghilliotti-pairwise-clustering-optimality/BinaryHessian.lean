import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace GramClustering

noncomputable section

/-- The scalar logarithm inequality used to bound the binary Hessian. -/
theorem log_lower_bound (p : ℝ) (hp : 1 ≤ p) :
    2 * (p - 1) / (p + 1) ≤ Real.log p := by
  let f := fun x : ℝ => Real.log x - 2 * (x - 1) / (x + 1)
  have hderiv (x : ℝ) (hx : 1 ≤ x) :
      HasDerivAt f ((x - 1)^2 / (x * (x + 1)^2)) x := by
    have hx0 : 0 < x := by linarith
    have hx1 : 0 < x + 1 := by linarith
    have ht : HasDerivAt (fun x : ℝ => 2 * (x - 1)) (2 * (1 - 0)) x := by
      simpa using (((hasDerivAt_id x).sub_const 1).const_mul 2)
    have hb : HasDerivAt (fun x : ℝ => x + 1) 1 x := (hasDerivAt_id x).add_const 1
    have hd := (Real.hasDerivAt_log (ne_of_gt hx0)).sub (ht.div hb (ne_of_gt hx1))
    convert hd using 1
    field_simp
    ring
  have hmon : MonotoneOn f (Set.Ici 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun x => (x - 1)^2 / (x * (x + 1)^2))
      (convex_Ici _) ?_ ?_ ?_
    · intro x hx
      exact (hderiv x hx).continuousAt.continuousWithinAt
    · intro x hx
      exact (hderiv x (interior_subset hx)).hasDerivWithinAt
    · intro x hx
      have hx' : 1 ≤ x := interior_subset hx
      have hx0 : 0 < x := by linarith
      positivity
  have hone : (1 : ℝ) ≤ 1 := le_rfl
  have h := hmon (show (1 : ℝ) ∈ Set.Ici (1 : ℝ) from hone) hp hp
  simpa [f] using h

/-- The common positive denominator after replacing the logarithm coefficient. -/
def denominator (a b : ℝ) := a * b + a + b + 1

/-- Both diagonal coefficients, with the corresponding first coordinate as a. -/
def diagonal (a b : ℝ) : ℝ :=
  (a * b - 1) / denominator a b + (2 + 2 * (a * b) / (a * b + 1)) / a

/-- The negative of the off-diagonal coefficient. -/
def offMagnitude (a b : ℝ) : ℝ :=
  1 + (a + b + 2) / denominator a b + 2 / (a * b + 1)

theorem determinant_identity (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    diagonal a b * diagonal b a - offMagnitude a b ^ 2 =
      2 * (a * b - 1)^2 * (2 * (a * b) + (a + b) + 2) /
        (a * b * (a * b + 1)^2 * denominator a b) := by
  have hd : 0 < denominator a b := by unfold denominator; positivity
  have hd' : 0 < denominator b a := by unfold denominator; positivity
  have hp : 0 < a * b + 1 := by positivity
  have hp' : 0 < b * a + 1 := by positivity
  unfold diagonal offMagnitude denominator at *
  field_simp
  ring

theorem diagonal_positive (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hp : 1 ≤ a * b) : 0 < diagonal a b := by
  have hd : 0 < denominator a b := by unfold denominator; positivity
  have hfirst : 0 ≤ (a * b - 1) / denominator a b :=
    div_nonneg (sub_nonneg.mpr hp) hd.le
  have hsecond : 0 < (2 + 2 * (a * b) / (a * b + 1)) / a := by positivity
  exact add_pos_of_nonneg_of_pos hfirst hsecond

theorem quadratic_nonnegative (a b x y : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hp : 1 ≤ a * b) :
    0 ≤ diagonal a b * x^2 - 2 * offMagnitude a b * x * y + diagonal b a * y^2 := by
  have hd : 0 < diagonal a b := diagonal_positive a b ha hb hp
  have hdet : 0 ≤ diagonal a b * diagonal b a - offMagnitude a b ^ 2 := by
    rw [determinant_identity a b ha hb]
    unfold denominator
    positivity
  have hid :
      diagonal a b * (diagonal a b * x^2 - 2 * offMagnitude a b * x * y + diagonal b a * y^2) =
        (diagonal a b * x - offMagnitude a b * y)^2 +
          (diagonal a b * diagonal b a - offMagnitude a b ^ 2) * y^2 := by ring
  exact nonneg_of_mul_nonneg_right (by rw [hid]; positivity) hd

/-- The normalized curvature expression is nonnegative under the projection bound. -/
theorem curvature_nonnegative (a b x y g : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hp : 1 ≤ a * b) (hg : 0 ≤ g)
    (hproj : b * x^2 - 2 * x * y + a * y^2 ≤ (a * b - 1) * g) :
    0 ≤ g * Real.log (a * b) + 2 * x^2 / a + 2 * y^2 / b + (x - y)^2 -
      (x + y)^2 * ((a + b + 2) / denominator a b) := by
  have hfactor : 0 ≤ 2 / (a * b + 1) := by positivity
  have hbound :
      (2 / (a * b + 1)) * (b * x^2 - 2 * x * y + a * y^2) ≤ g * Real.log (a * b) := by
    calc
      _ ≤ (2 / (a * b + 1)) * ((a * b - 1) * g) :=
        mul_le_mul_of_nonneg_left hproj hfactor
      _ = g * (2 * (a * b - 1) / (a * b + 1)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (log_lower_bound _ hp) hg
  have hd : 0 < denominator a b := by unfold denominator; positivity
  have hd' : 0 < denominator b a := by unfold denominator; positivity
  have hp0 : 0 < a * b + 1 := by positivity
  have hp' : 0 < b * a + 1 := by positivity
  have hid :
      (2 / (a * b + 1)) * (b * x^2 - 2 * x * y + a * y^2) +
        2 * x^2 / a + 2 * y^2 / b + (x - y)^2 -
        (x + y)^2 * ((a + b + 2) / denominator a b) =
      diagonal a b * x^2 - 2 * offMagnitude a b * x * y + diagonal b a * y^2 := by
    unfold diagonal offMagnitude denominator at *
    field_simp
    ring
  have hquad := quadratic_nonnegative a b x y ha hb hp
  linarith only [hbound, hid, hquad]

end

end GramClustering
