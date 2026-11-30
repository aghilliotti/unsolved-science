import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Tactic.Ring

namespace CompactQBreadth

private theorem parity_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

section Coordinates

variable {R : Type*} [CommRing R] (residue : R →+* ZMod 2)

def sign (z : R) : R := if residue z = 0 then 1 else -1

@[simp] private theorem sign_zero : sign residue 0 = 1 := by simp [sign]
@[simp] private theorem sign_neg (z : R) : sign residue (-z) = sign residue z := by
  simp [sign]
@[simp] private theorem sign_sq (z : R) : sign residue z * sign residue z = 1 := by
  unfold sign
  split <;> simp

private theorem sign_mul_signed (z w : R) : sign residue (sign residue z * w) = sign residue w := by
  unfold sign at ⊢
  split <;> simp

private theorem sign_add (z w : R) : sign residue (z + w) = sign residue z * sign residue w := by
  have htwo : (1 : ZMod 2) + 1 = 0 := by decide
  rcases parity_cases (residue z) with hz | hz <;>
    rcases parity_cases (residue w) with hw | hw <;>
    simp [sign, map_add, hz, hw, htwo]

@[ext]
structure Glide (residue : R →+* ZMod 2) where
  u : R
  v : R

variable {residue}

instance : One (Glide residue) := ⟨⟨0, 0⟩⟩

instance : Mul (Glide residue) :=
  ⟨fun a b => ⟨a.u + sign residue a.v * b.u, a.v + sign residue a.u * b.v⟩⟩

instance : Inv (Glide residue) :=
  ⟨fun a => ⟨-(sign residue a.v * a.u), -(sign residue a.u * a.v)⟩⟩

@[simp] theorem one_u : (1 : Glide residue).u = 0 := rfl
@[simp] theorem one_v : (1 : Glide residue).v = 0 := rfl

@[simp] theorem mul_u (a b : Glide residue) : (a * b).u = a.u + sign residue a.v * b.u := rfl
@[simp] theorem mul_v (a b : Glide residue) : (a * b).v = a.v + sign residue a.u * b.v := rfl

@[simp] theorem inv_u (a : Glide residue) : (a⁻¹).u = -(sign residue a.v * a.u) := rfl
@[simp] theorem inv_v (a : Glide residue) : (a⁻¹).v = -(sign residue a.u * a.v) := rfl

instance : Group (Glide residue) where
  one := 1
  mul := (· * ·)
  inv := Inv.inv
  mul_assoc a b c := by
    ext <;> simp [sign_add, sign_mul_signed, add_assoc, mul_add, mul_assoc]
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  inv_mul_cancel a := by ext <;> simp [sign_mul_signed]

private theorem residue_square_u (a : Glide residue) : residue (a * a).u = 0 := by
  by_cases h : residue a.v = 0
  · have hchar (z : ZMod 2) : z + z = 0 := by
      have hz := ZMod.neg_eq_self_mod_two z
      nth_rewrite 1 [← hz]
      exact neg_add_cancel z
    simp [sign, h, hchar]
  · simp [sign, h]

private theorem residue_square_v (a : Glide residue) : residue (a * a).v = 0 := by
  by_cases h : residue a.u = 0
  · have hchar (z : ZMod 2) : z + z = 0 := by
      have hz := ZMod.neg_eq_self_mod_two z
      nth_rewrite 1 [← hz]
      exact neg_add_cancel z
    simp [sign, h, hchar]
  · simp [sign, h]

private theorem pow_of_even (a : Glide residue) (hu : residue a.u = 0)
    (hv : residue a.v = 0) (n : ℕ) :
    (a ^ n).u = n * a.u ∧ (a ^ n).v = n * a.v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ']
    simp only [mul_u, mul_v, sign, hu, hv, ite_true, one_mul, ih.1, ih.2, Nat.cast_succ]
    constructor <;> ring

/-- All positive dyadic power layers, by coordinate parity. -/
theorem pow_two_succ (a : Glide residue) (m : ℕ) :
    (a ^ (2 ^ (m + 1))).u = (if residue a.v = 0 then (2 : R) ^ (m + 1) * a.u else 0) ∧
    (a ^ (2 ^ (m + 1))).v = (if residue a.u = 0 then (2 : R) ^ (m + 1) * a.v else 0) := by
  rw [pow_succ', pow_mul, pow_two]
  obtain ⟨hu, hv⟩ := pow_of_even (a * a) (residue_square_u a) (residue_square_v a) (2 ^ m)
  simp only [mul_u, mul_v, Nat.cast_pow, Nat.cast_ofNat] at hu hv
  rw [hu, hv]
  constructor <;> split <;> simp_all [sign, pow_succ] <;> ring

/-- Conjugation on the translation subgroup has exactly the two sign actions. -/
theorem conjugate_even (a t : Glide residue) (hu : residue t.u = 0) (hv : residue t.v = 0) :
    (a * t * a⁻¹).u = sign residue a.v * t.u ∧
    (a * t * a⁻¹).v = sign residue a.u * t.v := by
  simp only [mul_u, mul_v, inv_u, inv_v, sign_add, sign_mul_signed]
  have hsu : sign residue t.u = 1 := by simp [sign, hu]
  have hsv : sign residue t.v = 1 := by simp [sign, hv]
  rw [hsu, hsv]
  simp [← mul_assoc]


private theorem commutator_even (a t : Glide residue)
    (hu : residue t.u = 0) (hv : residue t.v = 0) :
    (a * t * a⁻¹ * t⁻¹).u = (sign residue a.v - 1) * t.u ∧
    (a * t * a⁻¹ * t⁻¹).v = (sign residue a.u - 1) * t.v := by
  obtain ⟨hcu, hcv⟩ := conjugate_even a t hu hv
  simp only [mul_u, mul_v, inv_u, inv_v, sign, hu, hv, ite_true,
    one_mul, hcu, hcv, map_mul, mul_zero]
  constructor <;> ring

/-- Successive commutators with the same element, starting at a translation. -/
def repeatedCommutator (a t : Glide residue) : ℕ → Glide residue
  | 0 => t
  | n + 1 =>
    let previous := repeatedCommutator a t n
    a * previous * a⁻¹ * previous⁻¹

theorem repeatedCommutator_coords (a t : Glide residue)
    (hu : residue t.u = 0) (hv : residue t.v = 0) (n : ℕ) :
    (repeatedCommutator a t n).u = (sign residue a.v - 1) ^ n * t.u ∧
    (repeatedCommutator a t n).v = (sign residue a.u - 1) ^ n * t.v := by
  induction n with
  | zero => simp [repeatedCommutator]
  | succ n ih =>
    have hru : residue (repeatedCommutator a t n).u = 0 := by
      rw [ih.1, map_mul, hu, mul_zero]
    have hrv : residue (repeatedCommutator a t n).v = 0 := by
      rw [ih.2, map_mul, hv, mul_zero]
    obtain ⟨hcu, hcv⟩ := commutator_even a (repeatedCommutator a t n) hru hrv
    simp only [repeatedCommutator, hcu, hcv, ih.1, ih.2, pow_succ']
    constructor <;> ring

/-- If a linear part flips a coordinate then a translation survives every repeated commutator. -/
theorem exists_ne_one_repeatedCommutator [IsDomain R] [CharZero R]
    (a : Glide residue) (h : residue a.u ≠ 0 ∨ residue a.v ≠ 0) :
    ∃ t : Glide residue, residue t.u = 0 ∧ residue t.v = 0 ∧
      ∀ n, repeatedCommutator a t n ≠ 1 := by
  have even_two : residue 2 = 0 := by
    rw [show (2 : R) = 1 + 1 by ring, map_add, map_one]
    decide
  have nonzero (n : ℕ) : ((-1 : R) - 1) ^ n * 2 ≠ 0 := by
    have htwo : (2 : R) ≠ 0 := by exact_mod_cast (show (2 : ℕ) ≠ 0 by decide)
    rw [show (-1 : R) - 1 = -2 by ring]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr htwo)) htwo
  rcases h with h | h
  · let t : Glide residue := ⟨0, 2⟩
    have ht₁ : residue t.u = 0 := residue.map_zero
    have ht₂ : residue t.v = 0 := even_two
    refine ⟨t, ht₁, ht₂, ?_⟩
    intro n hn
    have hv := (repeatedCommutator_coords a t ht₁ ht₂ n).2
    rw [hn, one_v, show t.v = 2 by rfl, show sign residue a.u = -1 by simp [sign, h]] at hv
    exact nonzero n hv.symm
  · let t : Glide residue := ⟨2, 0⟩
    have ht₁ : residue t.u = 0 := even_two
    have ht₂ : residue t.v = 0 := residue.map_zero
    refine ⟨t, ht₁, ht₂, ?_⟩
    intro n hn
    have hu := (repeatedCommutator_coords a t ht₁ ht₂ n).1
    rw [hn, one_u, show t.u = 2 by rfl, show sign residue a.v = -1 by simp [sign, h]] at hu
    exact nonzero n hu.symm

end Coordinates

end CompactQBreadth
