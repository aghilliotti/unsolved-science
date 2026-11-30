import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Pi
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

namespace Conifold
open Module
open scoped Matrix
open scoped Classical

variable {K : Type*} [Field K]

abbrev Vec (K : Type*) (n : ℕ) := Fin n → K

/-- Coefficients of the product of two linear forms in the basis u², uv, v². -/
def mul (a : Vec K 2) : Vec K 2 →ₗ[K] Vec K 3 where
  toFun x := ![a 0 * x 0, a 1 * x 0 + a 0 * x 1, a 1 * x 1]
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' r x := by ext i; fin_cases i <;> simp <;> ring

@[simp] theorem mul_apply (a x : Vec K 2) :
    mul a x = ![a 0 * x 0, a 1 * x 0 + a 0 * x 1, a 1 * x 1] := rfl

theorem mul_swap (a x : Vec K 2) : mul a x = mul x a := by
  ext i; fin_cases i <;> simp <;> ring

theorem mul_zero_left (x : Vec K 2) : mul 0 x = 0 := by rw [mul_swap, map_zero]

theorem mul_scalar_left (a x : Vec K 2) (r : K) : mul (r • a) x = mul a (r • x) := by
  rw [mul_swap (r • a), map_smul, map_smul, mul_swap x a]

theorem mul_injective (a : Vec K 2) (ha : a ≠ 0) : Function.Injective (mul a) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  have h0 := congrFun hx 0
  have h1 := congrFun hx 1
  have h2 := congrFun hx 2
  simp only [mul_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Pi.zero_apply] at h0 h1 h2
  by_cases h : a 0 = 0
  · have h' : a 1 ≠ 0 := by
      intro h'
      apply ha
      ext i
      fin_cases i <;> assumption
    have x0 : x 0 = 0 := by simpa [h, h'] using h1
    have x1 : x 1 = 0 := by simpa [h'] using h2
    ext i
    fin_cases i <;> assumption
  · have x0 : x 0 = 0 := by simpa [h] using h0
    have x1 : x 1 = 0 := by simpa [x0, h] using h1
    ext i
    fin_cases i <;> assumption

def det (a b : Vec K 2) : K := a 0 * b 1 - a 1 * b 0

def quad (a b : Vec K 2) : Vec K 2 × Vec K 2 →ₗ[K] Vec K 3 :=
  (mul a).coprod (mul b)

@[simp] theorem quad_apply (a b : Vec K 2) (x y : Vec K 2) :
    quad a b (x,y) = mul a x + mul b y := rfl

theorem quad_surjective (a b : Vec K 2) (h : det a b ≠ 0) :
    Function.Surjective (quad a b) := by
  intro t
  refine ⟨(![(b 1 * t 0 - b 0 * t 1) / det a b, -(b 0 * t 2) / det a b],
    ![(a 0 * t 1 - a 1 * t 0) / det a b, (a 0 * t 2) / det a b]), ?_⟩
  ext i
  fin_cases i <;> simp <;> field_simp [h] <;> unfold det <;> ring

theorem proportional (a b : Vec K 2) (ha : a ≠ 0) (h : det a b = 0) :
    ∃ r : K, b = r • a := by
  by_cases h0 : a 0 = 0
  · have h1 : a 1 ≠ 0 := by
      intro h1
      apply ha
      ext i
      fin_cases i <;> assumption
    have hb : b 0 = 0 := by simpa [det, h0, h1] using h
    refine ⟨b 1 / a 1, ?_⟩
    ext i
    fin_cases i <;> simp [h0, h1, hb]
  · refine ⟨b 0 / a 0, ?_⟩
    ext i
    fin_cases i
    · simp [h0]
    · change b 1 = b 0 / a 0 * a 1
      rw [div_mul_eq_mul_div]
      apply (eq_div_iff h0).2
      calc
        b 1 * a 0 = a 0 * b 1 := mul_comm _ _
        _ = a 1 * b 0 := sub_eq_zero.mp h
        _ = b 0 * a 1 := mul_comm _ _


theorem mul_rank (a : Vec K 2) (ha : a ≠ 0) :
    finrank K (LinearMap.range (mul a)) = 2 := by
  have h := (mul a).finrank_range_add_finrank_ker
  rw [LinearMap.ker_eq_bot.mpr (mul_injective a ha)] at h
  simpa [Module.finrank_pi] using h

theorem quad_rank (a b : Vec K 2) :
    finrank K (LinearMap.range (quad a b)) =
      if a = 0 ∧ b = 0 then 0 else if det a b = 0 then 2 else 3 := by
  classical
  by_cases hz : a = 0 ∧ b = 0
  · rcases hz with ⟨rfl, rfl⟩
    have e : quad (0 : Vec K 2) 0 = 0 := by
      apply LinearMap.ext
      rintro ⟨x,y⟩
      rw [quad_apply, mul_zero_left, mul_zero_left, add_zero]
      rfl
    simp [e]
  by_cases hd : det a b = 0
  · simp only [ite_eq_right hz, ite_eq_left hd]
    by_cases ha : a = 0
    · subst a
      have hb : b ≠ 0 := fun h => hz ⟨rfl, h⟩
      have e : LinearMap.range (quad 0 b) = LinearMap.range (mul b) := by
        ext v
        constructor
        · rintro ⟨⟨x,y⟩, rfl⟩
          exact ⟨y, by simp⟩
        · rintro ⟨y, rfl⟩
          exact ⟨(0,y), by simp⟩
      rw [e, mul_rank b hb]
    · obtain ⟨r, hr⟩ := proportional a b ha hd
      have e : LinearMap.range (quad a b) = LinearMap.range (mul a) := by
        ext v
        constructor
        · rintro ⟨⟨x,y⟩, rfl⟩
          exact ⟨x+r • y, by rw [quad_apply, hr, mul_scalar_left, map_add]⟩
        · rintro ⟨x, rfl⟩
          exact ⟨(x,0), by simp⟩
      rw [e, mul_rank a ha]
  · rw [LinearMap.range_eq_top.mpr (quad_surjective a b hd), finrank_top]
    simp [hz, hd]

def liftQuadratic : Vec K 3 →ₗ[K] Vec K 4 × Vec K 3 :=
  LinearMap.inr _ _ _

def first (a b : Vec K 2) (q : Vec K 3) : Vec K 4 × Vec K 3 :=
  (![a 0, a 1, b 0, b 1], q)

def second (a b : Vec K 2) : Vec K 2 × Vec K 2 →ₗ[K] Vec K 4 × Vec K 3 :=
  liftQuadratic.comp (quad a b)

theorem second_range_rank (a b : Vec K 2) :
    finrank K (LinearMap.range (second a b)) = finrank K (LinearMap.range (quad a b)) := by
  have hsame : (second a b).ker = (quad a b).ker := by
    ext z
    simp [second, liftQuadratic, LinearMap.mem_ker]
  have h₁ := (second a b).finrank_range_add_finrank_ker
  have h₂ := (quad a b).finrank_range_add_finrank_ker
  rw [hsame] at h₁
  omega

def connectingImage (a b : Vec K 2) (q : Vec K 3) : Submodule K (Vec K 4 × Vec K 3) :=
  LinearMap.range (second a b) ⊔ Submodule.span K {first a b q}

/-- All quadratic corrections produced by the lower off-diagonal entry
belong to the diagonal connecting image. -/
theorem quadratic_corrections (a b : Vec K 2) (q : Vec K 3) (r s t : K) :
    (0, r • mul a a + s • mul a b + t • mul b b) ∈ connectingImage a b q := by
  apply Submodule.mem_sup_left
  refine ⟨(r • a + s • b, t • b), ?_⟩
  change (0, quad a b (r • a + s • b, t • b)) = _
  rw [quad_apply, map_add, map_smul, map_smul, map_smul, add_assoc]

noncomputable def height (a b : Vec K 2) (q : Vec K 3) : ℕ :=
  10 - finrank K (connectingImage a b q)

theorem first_not_mem (a b : Vec K 2) (q : Vec K 3) (h : ¬(a = 0 ∧ b = 0)) :
    first a b q ∉ LinearMap.range (second a b) := by
  rintro ⟨x, hx⟩
  have H := congrArg Prod.fst hx
  change (0 : Vec K 4) = ![a 0, a 1, b 0, b 1] at H
  apply h
  constructor
  · ext i
    fin_cases i
    · simpa using (congrFun H 0).symm
    · simpa using (congrFun H 1).symm
  · ext i
    fin_cases i
    · simpa using (congrFun H 2).symm
    · simpa using (congrFun H 3).symm

/-- The exact rank classification for every extension tensor over any field. -/
theorem height_classification (a b : Vec K 2) (q : Vec K 3) :
    height a b q =
      if a = 0 ∧ b = 0 then (if q = 0 then 10 else 9)
      else if det a b = 0 then 7 else 6 := by
  classical
  by_cases hz : a = 0 ∧ b = 0
  · rcases hz with ⟨rfl, rfl⟩
    have hs : second (0 : Vec K 2) 0 = 0 := by
      apply LinearMap.ext
      rintro ⟨x,y⟩
      change (0, quad 0 0 (x,y)) = _
      rw [quad_apply, mul_zero_left, mul_zero_left, add_zero]
      rfl
    by_cases hq : q = 0
    · subst q
      have hf : first (0 : Vec K 2) 0 (0 : Vec K 3) = 0 := by
        simp [first]
      unfold height connectingImage
      rw [hs, hf, LinearMap.range_zero, bot_sup_eq, Submodule.span_zero_singleton]
      simp
    · have hf : first (0 : Vec K 2) 0 q ≠ 0 := fun h =>
        hq (congrArg Prod.snd h)
      unfold height connectingImage
      rw [hs, LinearMap.range_zero, bot_sup_eq, finrank_span_singleton hf]
      simp [hq]
  · unfold height connectingImage
    rw [Submodule.finrank_sup_span_singleton (first_not_mem a b q hz), second_range_rank,
      quad_rank, ite_eq_right hz]
    by_cases hd : det a b = 0 <;> simp only [ite_eq_right hz, hd, ite_true, ite_false]

theorem eight_impossible (a b : Vec K 2) (q : Vec K 3) : height a b q ≠ 8 := by
  classical
  rw [height_classification]
  split
  · split <;> decide
  · split <;> decide

theorem all_four_attainable :
    height (0 : Vec K 2) 0 (0 : Vec K 3) = 10 ∧
      height (0 : Vec K 2) 0 (![1, 0, 0] : Vec K 3) = 9 ∧
      height (![1, 0] : Vec K 2) 0 0 = 7 ∧
      height (![1, 0] : Vec K 2) ![0, 1] 0 = 6 := by
  have hn2 : (![1, 0] : Vec K 2) ≠ 0 := fun h =>
    one_ne_zero (congrFun h 0)
  have hn3 : (![1, 0, 0] : Vec K 3) ≠ 0 := fun h =>
    one_ne_zero (congrFun h 0)
  simp [height_classification, hn2, hn3, det]


/-- The published rank-two endpoint bounds exclude 8 at any other splitting type. -/
theorem published_bounds_elsewhere (j h : ℕ) (hj : j ≠ 2)
    (lower : j ^ 3 + 3 * j ^ 2 - j ≤ 3 * h)
    (upper : 3 * h ≤ 4 * j ^ 3 - j) :
    h ≠ 8 := by
  intro H
  subst h
  by_cases h3 : 3 ≤ j
  · have cube : 27 ≤ j ^ 3 := Nat.pow_le_pow_left h3 3
    have square : 3 * j ≤ j ^ 2 := by
      simpa [pow_two] using Nat.mul_le_mul_right j h3
    omega
  · have cases : j = 0 ∨ j = 1 := by omega
    rcases cases with rfl | rfl <;> omega

end Conifold
