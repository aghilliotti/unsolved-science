import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

namespace LineCompletion

/-- The scalar inequality used after applying the Euclidean triangle inequality. -/
theorem reverse_lorentz_bound {A B u v : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huA : u ≤ A) (hvB : v ≤ B) :
    Real.sqrt (A^2 - u^2) + Real.sqrt (B^2 - v^2) ≤
      Real.sqrt ((A+B)^2 - (u+v)^2) := by
  have hA : 0 ≤ A := le_trans hu huA
  have hB : 0 ≤ B := le_trans hv hvB
  have hAsq : 0 ≤ A^2-u^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr huA) (add_nonneg hA hu)]
  have hBsq : 0 ≤ B^2-v^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hvB) (add_nonneg hB hv)]
  have hsum : 0 ≤ (A+B)^2-(u+v)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr (add_le_add huA hvB))
      (add_nonneg (add_nonneg hA hB) (add_nonneg hu hv))]
  have hprod : 0 ≤ A*B-u*v := by
    exact sub_nonneg.mpr (mul_le_mul huA hvB hv hA)
  have ha := Real.sq_sqrt hAsq
  have hb := Real.sq_sqrt hBsq
  have hs := Real.sq_sqrt hsum
  have hcross : Real.sqrt (A^2-u^2) * Real.sqrt (B^2-v^2) ≤ A*B-u*v := by
    have hsq :
        (Real.sqrt (A^2-u^2) * Real.sqrt (B^2-v^2))^2 ≤ (A*B-u*v)^2 := by
      rw [mul_pow, ha, hb]
      nlinarith [sq_nonneg (A*v-B*u)]
    by_contra! h
    nlinarith [mul_pos (sub_pos.mpr h) (add_pos_of_pos_of_nonneg
      (lt_of_le_of_lt hprod h) hprod)]
  have ha0 := Real.sqrt_nonneg (A^2-u^2)
  have hb0 := Real.sqrt_nonneg (B^2-v^2)
  have hs0 := Real.sqrt_nonneg ((A+B)^2-(u+v)^2)
  by_contra! h
  nlinarith [mul_pos (sub_pos.mpr h) (add_pos_of_nonneg_of_pos
    (add_nonneg ha0 hb0) (lt_of_le_of_lt hs0 h))]

def tripartiteEdges (a b c : ℤ) : ℤ := a*b + a*c + b*c

theorem balancing_gain (a b c : ℤ) :
    tripartiteEdges (a-1) (b+1) c - tripartiteEdges a b c = a-b-1 := by
  unfold tripartiteEdges
  ring

theorem tripartite_six_edge_counts (k : ℤ) :
    tripartiteEdges k (k+1) (k+2) = 3*k^2+6*k+2 ∧
      tripartiteEdges (k+1) (k+1) (k+1) = 3*k^2+6*k+3 := by
  constructor <;> unfold tripartiteEdges <;> ring

end LineCompletion

#print axioms LineCompletion.reverse_lorentz_bound
#print axioms LineCompletion.balancing_gain
#print axioms LineCompletion.tripartite_six_edge_counts
