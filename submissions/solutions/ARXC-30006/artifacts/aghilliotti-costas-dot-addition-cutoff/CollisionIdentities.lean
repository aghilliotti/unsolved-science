import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! Algebraic and integer interval steps from the Costas proof.
The character-sum input and its Fourier application are in SOLUTION.md. -/
namespace CostasDotAddition

variable {F : Type*} [Field F]

theorem welch_field (x a t : F) (hx : x ≠ 0) (hx1 : x - 1 ≠ 0) :
    (t - a / (x - 1)) - (t - a / (x * (x - 1))) = t - (t + a / x) := by
  field_simp
  ring

theorem golomb_field (a : F) (ha : a ≠ 0) (hb : 1 - a ≠ 0)
    (hz : 2 * a - 1 ≠ 0) :
    let b := 1 - a
    let z := 2 * a - 1
    let r₁ := a ^ 2 / z
    let r₂ := -(b ^ 2 / z)
    let s₁ := a / z
    let s₂ := -(b / z)
    r₁ + r₂ = 1 ∧ s₁ + s₂ = 1 ∧ s₁ / r₁ = 1 / a ∧ s₂ / r₂ = 1 / b := by
  dsimp
  generalize hb_eq : 1 - a = b at hb ⊢
  generalize hz_eq : 2 * a - 1 = z at hz ⊢
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals field_simp [ha, hb, hz]
  all_goals
    rw [← hb_eq, ← hz_eq]
    ring

theorem char_two_square (a : F) (h : (2 : F) = 0) :
    a ^ 2 + (1 - a) ^ 2 = 1 := by
  calc
    a ^ 2 + (1 - a) ^ 2 = 1 + 2 * (a ^ 2 - a) := by ring
    _ = 1 := by rw [h, zero_mul, add_zero]

/-- For low offsets the positive Welch displacement representatives stay on the board. -/
theorem welch_low_interval (p t g r : ℤ)
    (hp : 16 ≤ p) (ht0 : 0 ≤ t) (ht : 2 * t ≤ p - 1)
    (hg0 : p ≤ 8 * g) (hg : 4 * g ≤ p)
    (hr0 : p ≤ 2 * r) (hr : 4 * r ≤ 3 * p) :
    0 ≤ t + g ∧ t + g < p ∧ 0 ≤ r - g ∧ r - g < p := by
  omega

/-- For high offsets take a negative displacement representative of magnitude g. -/
theorem welch_high_interval (p t g r : ℤ)
    (hp : 16 ≤ p) (ht0 : t < p) (ht : p - 1 < 2 * t)
    (hg0 : p ≤ 8 * g) (hg : 4 * g ≤ p)
    (hr0 : p ≤ 4 * r) (hr : 2 * r ≤ p) :
    0 ≤ t - g ∧ t - g < p ∧ 0 ≤ r + g ∧ r + g < p := by
  omega

theorem golomb_middle_interval (m t x : ℤ)
    (hm : 16 ≤ m) (ht0 : m ≤ 8 * t) (ht1 : 8 * t ≤ 7 * m)
    (hx0 : -m ≤ 32 * x) (hx1 : 32 * x ≤ m) :
    0 ≤ t + x ∧ t + x < m ∧ 0 ≤ t + 2 * x ∧ t + 2 * x < m := by
  omega

theorem golomb_small_positive_interval (m t x : ℤ)
    (_hm : 16 ≤ m) (ht0 : 0 ≤ t) (ht1 : 2 * t ≤ m - 1)
    (hx0 : 0 ≤ x) (hx1 : 32 * x ≤ m) :
    0 ≤ t + x ∧ t + x < m ∧ 0 ≤ t + 2 * x ∧ t + 2 * x < m := by
  omega

theorem golomb_small_negative_interval (m t x : ℤ)
    (_hm : 16 ≤ m) (ht0 : t < m) (ht1 : m - 1 < 2 * t)
    (hx0 : -m ≤ 32 * x) (hx1 : x ≤ 0) :
    0 ≤ t + x ∧ t + x < m ∧ 0 ≤ t + 2 * x ∧ t + 2 * x < m := by
  omega

theorem cutoff_base : (25 : ℕ) * 2 ^ 32 * 103 ^ 8 < 2 ^ 100 := by decide

theorem cutoff_step_base : (104 : ℕ) ^ 8 < 2 * 103 ^ 8 := by decide


/-- Dyadic form of the scalar inequality used in the uniform field-size cutoff. -/
theorem dyadic_cutoff (b : ℕ) (hb : 100 ≤ b) :
    25 * 2 ^ 32 * (b + 3) ^ 8 < 2 ^ b := by
  induction b, hb using Nat.le_induction with
  | base => exact cutoff_base
  | succ b hb ih =>
    have linear : 103 * (b + 4) ≤ 104 * (b + 3) := by omega
    have powBound := Nat.pow_le_pow_left linear 8
    simp only [mul_pow] at powBound
    have step0 : 103 ^ 8 * (b + 4) ^ 8 ≤ (2 * 103 ^ 8) * (b + 3) ^ 8 :=
      powBound.trans (Nat.mul_le_mul_right _ cutoff_step_base.le)
    have step1 : 103 ^ 8 * (b + 4) ^ 8 ≤ 103 ^ 8 * (2 * (b + 3) ^ 8) := by
      simpa only [mul_left_comm, mul_assoc] using step0
    have step := Nat.le_of_mul_le_mul_left step1 (by decide : 0 < 103 ^ 8)
    calc
      25 * 2 ^ 32 * (b + 1 + 3) ^ 8 = 25 * 2 ^ 32 * (b + 4) ^ 8 := by rfl
      _ ≤ 25 * 2 ^ 32 * (2 * (b + 3) ^ 8) := Nat.mul_le_mul_left _ step
      _ = 2 * (25 * 2 ^ 32 * (b + 3) ^ 8) := by ring
      _ < 2 * 2 ^ b := Nat.mul_lt_mul_of_pos_left ih (by decide)
      _ = 2 ^ (b + 1) := by rw [pow_succ, Nat.mul_comm]

end CostasDotAddition
