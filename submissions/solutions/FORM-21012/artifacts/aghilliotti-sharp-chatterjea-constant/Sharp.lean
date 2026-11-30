import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace BranciariChatterjea

def shift (x : ℤ) : ℤ := x + 1

theorem endpoint (x y : ℤ) :
    2 * |shift x - shift y| ≤ |x - shift y| + |y - shift x| := by
  have h := abs_add_le (x - (y + 1)) (- (y - (x + 1)))
  have hsum : x - (y + 1) + -(y - (x + 1)) = 2 * (x - y) := by ring
  have hm : |2 * (x - y)| = 2 * |x - y| := by
    by_cases hd : 0 ≤ x - y
    · rw [abs_of_nonneg hd, abs_of_nonneg (by linarith : 0 ≤ 2 * (x - y))]
    · have hnonpos : x - y ≤ 0 := by omega
      rw [abs_of_nonpos hnonpos, abs_of_nonpos (by linarith : 2 * (x - y) ≤ 0)]
      ring
  rw [hsum, hm, abs_neg] at h
  have hdiff : shift x - shift y = x - y := by unfold shift; ring
  rw [hdiff]
  exact h

theorem noFixedPoint (x : ℤ) : shift x ≠ x := by
  unfold shift
  intro h
  linarith

theorem diameterAbsorption (M C factor : ℚ) (hle : M ≤ C + factor * M) (hlt : factor < 1) :
    M ≤ C / (1 - factor) := by
  apply (le_div_iff₀ (by linarith : 0 < 1 - factor)).2
  linarith [show M * (1 - factor) = M - factor * M by ring]

end BranciariChatterjea
