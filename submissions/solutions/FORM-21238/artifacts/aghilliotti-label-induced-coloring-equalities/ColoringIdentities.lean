import Mathlib.Data.Int.Basic

namespace LabelColoring

/-- Consume successive pairs (middle, destination) on an even walk. -/
def alternatingPathWeight (start : Int) : List (Int × Int) → Int
  | [] => 0
  | (middle, finish) :: steps =>
      (start + middle) - (middle + finish) + alternatingPathWeight finish steps

def endpoint (start : Int) : List (Int × Int) → Int
  | [] => start
  | (_, finish) :: steps => endpoint finish steps

theorem alternating_telescope (steps : List (Int × Int)) (start : Int) :
    alternatingPathWeight start steps = start - endpoint start steps := by
  induction steps generalizing start with
  | nil => simp [alternatingPathWeight, endpoint]
  | cons move tail ih =>
      rcases move with ⟨middle, finish⟩
      simp only [alternatingPathWeight, endpoint, ih]
      omega

theorem even_closed_weights (steps : List (Int × Int)) (start : Int)
    (closed : endpoint start steps = start) : alternatingPathWeight start steps = 0 := by
  rw [alternating_telescope, closed]
  omega

theorem total_vertex_construction (color degree offset : Nat)
    (colorPos : 0 < color) (bound : degree ≤ offset) :
    0 < offset + color - degree ∧ offset + color - degree + degree = offset + color := by
  omega

end LabelColoring
