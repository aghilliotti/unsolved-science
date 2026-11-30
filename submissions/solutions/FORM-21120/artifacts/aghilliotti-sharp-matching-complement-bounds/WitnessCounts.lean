import Mathlib.Data.Nat.Basic

namespace MatchingBounds

/-- Count all pairs in the rectangle between the two types of private witnesses. -/
theorem witness_rectangle (x y red blue : Nat)
    (count : x*y = red+blue)
    (red_x : red ≤ x) (red_y : red ≤ y) (blue_x : blue ≤ x) (blue_y : blue ≤ y) :
    x = 0 ∨ y = 0 ∨ x ≤ 2 ∧ y ≤ 2 := by
  by_cases x0 : x = 0
  · exact Or.inl x0
  by_cases y0 : y = 0
  · exact Or.inr (Or.inl y0)
  have hx : x*y ≤ 2*y := by omega
  have hy : y*x ≤ 2*x := by
    rw [Nat.mul_comm y x]
    omega
  exact Or.inr (Or.inr ⟨Nat.le_of_mul_le_mul_right hx (by omega),
                        Nat.le_of_mul_le_mul_right hy (by omega)⟩)

/-- The two possible regimes for the extremal sum and product. -/
theorem vertex_regimes (n a b x y : Nat)
    (order : b ≤ a) (overlap : 2*(a+b) ≤ n+2)
    (boundary : 2*(a+b) = n+2 →
      (x = 0 ∨ y = 0 ∨ x ≤ 2 ∧ y ≤ 2) ∧ a+3*b ≤ n+x ∧ 3*a+b ≤ n+y) :
    a+3*b ≤ n ∨ a+b ≤ 2*((n+2)/4) := by
  by_cases top : 2*(a+b) = n+2
  · have ⟨h, hx, hy⟩ := boundary top
    omega
  · omega

end MatchingBounds
