import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

open Matrix Polynomial
open scoped Matrix

namespace SplitFactorization

abbrev Row (F : Type*) := Fin 2 → F
abbrev Mat (F : Type*) := Matrix (Fin 2) (Fin 2) F

/-- Coefficient lists are ordered from highest to lowest degree. -/
def rowEval {F : Type*} [CommRing F] : List (Row F) → F → Row F
  | [], _ => 0
  | c :: cs, t => t ^ cs.length • c + rowEval cs t

def rowRightEval {F : Type*} [CommRing F] : List (Row F) → Mat F → Row F
  | [], _ => 0
  | c :: cs, H => c ᵥ* H ^ cs.length + rowRightEval cs H

noncomputable def rowPoly {F : Type*} [CommRing F] : List (Row F) → Fin 2 → F[X]
  | [], _ => 0
  | c :: cs, i => C (c i) * X ^ cs.length + rowPoly cs i

@[simp] theorem eval_rowPoly {F : Type*} [CommRing F]
    (p : List (Row F)) (i : Fin 2) (t : F) :
    (rowPoly p i).eval t = rowEval p t i := by
  induction p with
  | nil => simp [rowPoly, rowEval]
  | cons c cs ih => simp [rowPoly, rowEval, ih, mul_comm]

theorem coeff_rowPoly_of_ge {F : Type*} [CommRing F]
    (p : List (Row F)) (i : Fin 2) (k : ℕ) (hk : p.length ≤ k) :
    (rowPoly p i).coeff k = 0 := by
  induction p with
  | nil => simp [rowPoly]
  | cons c cs ih =>
    have hne : k ≠ cs.length := by simp at hk; omega
    simp [rowPoly, hne, ih (by simp at hk; omega)]

@[simp] theorem coeff_rowPoly_head {F : Type*} [CommRing F]
    (c : Row F) (cs : List (Row F)) (i : Fin 2) :
    (rowPoly (c :: cs) i).coeff cs.length = c i := by
  simp [rowPoly, coeff_rowPoly_of_ge]

def linear {F : Type*} [CommRing F] (t : F) (H : Mat F) : Mat F :=
  t • (1 : Mat F) - H

@[simp] theorem vecMul_linear {F : Type*} [CommRing F] (t : F)
    (a : Row F) (H : Mat F) : a ᵥ* linear t H = t • a - a ᵥ* H := by
  simp [linear, vecMul_sub, vecMul_smul]

/-- Right synthetic division of a row polynomial by (tI-H). -/
def rightDivide {F : Type*} [CommRing F] (H : Mat F) :
    Row F → List (Row F) → List (Row F) × Row F
  | a, [] => ([], a)
  | a, c :: cs =>
    let next := rightDivide H (a ᵥ* H + c) cs
    (a :: next.1, next.2)

theorem rightDivide_length {F : Type*} [CommRing F] (H : Mat F)
    (a : Row F) (cs : List (Row F)) :
    (rightDivide H a cs).1.length = cs.length := by
  induction cs generalizing a with
  | nil => rfl
  | cons c cs ih => simp [rightDivide, ih]

theorem rightDivide_remainder {F : Type*} [CommRing F] (H : Mat F)
    (a : Row F) (cs : List (Row F)) :
    (rightDivide H a cs).2 = rowRightEval (a :: cs) H := by
  induction cs generalizing a with
  | nil => simp [rightDivide, rowRightEval, vecMul_one]
  | cons c cs ih =>
    simp only [rightDivide, ih, rowRightEval, List.length_cons]
    rw [pow_succ', ← vecMul_vecMul, add_vecMul, add_assoc]

theorem rightDivide_evaluation {F : Type*} [CommRing F] (H : Mat F)
    (a : Row F) (cs : List (Row F)) (t : F) :
    rowEval (a :: cs) t =
      rowEval (rightDivide H a cs).1 t ᵥ* linear t H + (rightDivide H a cs).2 := by
  induction cs generalizing a with
  | nil => simp [rowEval, rightDivide]
  | cons c cs ih =>
    simp only [rowEval, rightDivide, List.length_cons, rightDivide_length, add_vecMul,
      smul_vecMul]
    rw [add_assoc, ← ih (a ᵥ* H + c), vecMul_linear]
    simp only [rowEval, pow_succ]
    module

def area {F : Type*} [CommRing F] (a b : Row F) : F :=
  a 0 * b 1 - a 1 * b 0

def normal {F : Type*} [CommRing F] (a : Row F) : Row F := ![-a 1, a 0]

@[simp] theorem dot_normal {F : Type*} [CommRing F] (a : Row F) :
    a ⬝ᵥ normal a = 0 := by
  simp [dotProduct, Fin.sum_univ_two, normal]
  ring

@[simp] theorem area_normal {F : Type*} [CommRing F] (a b : Row F) :
    area (normal a) (normal b) = area a b := by
  simp [area, normal]
  ring

theorem row_zero_of_two_probes {F : Type*} [Field F] {r u v : Row F}
    (h : area u v ≠ 0) (hu : r ⬝ᵥ u = 0) (hv : r ⬝ᵥ v = 0) : r = 0 := by
  simp only [dotProduct, Fin.sum_univ_two] at hu hv
  have h₀ : r 0 * area u v = 0 := by
    calc
      _ = (r 0 * u 0 + r 1 * u 1) * v 1 - (r 0 * v 0 + r 1 * v 1) * u 1 := by
        unfold area
        ring
      _ = 0 := by rw [hu, hv]; simp
  have h₁ : r 1 * area u v = 0 := by
    calc
      _ = (r 0 * v 0 + r 1 * v 1) * u 0 - (r 0 * u 0 + r 1 * u 1) * v 0 := by
        unfold area
        ring
      _ = 0 := by rw [hu, hv]; simp
  funext i
  fin_cases i
  · exact (mul_eq_zero.mp h₀).resolve_right h
  · exact (mul_eq_zero.mp h₁).resolve_right h

theorem pow_mulVec_of_eigen {F : Type*} [CommRing F]
    {H : Mat F} {v : Row F} {t : F} (h : H *ᵥ v = t • v) (n : ℕ) :
    H ^ n *ᵥ v = t ^ n • v := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ← mulVec_mulVec, h, mulVec_smul, ih, smul_smul,
      pow_succ, mul_comm]

theorem rowRightEval_probe {F : Type*} [CommRing F]
    (p : List (Row F)) {H : Mat F} {v : Row F} {t : F}
    (h : H *ᵥ v = t • v) :
    rowRightEval p H ⬝ᵥ v = rowEval p t ⬝ᵥ v := by
  induction p with
  | nil => simp [rowRightEval, rowEval]
  | cons c cs ih =>
    simp only [rowRightEval, rowEval, add_dotProduct, ih]
    rw [← dotProduct_mulVec, pow_mulVec_of_eigen h]
    simp [dotProduct, Fin.sum_univ_two, mul_left_comm, mul_comm]

theorem matrix_with_probes {F : Type*} [Field F] (u v : Row F) (x y : F)
    (h : area u v ≠ 0) :
    ∃ H : Mat F, H *ᵥ u = x • u ∧ H *ᵥ v = y • v := by
  let V : Mat F := !![u 0, v 0; u 1, v 1]
  let D : Mat F := diagonal ![x, y]
  let H := V * D * V⁻¹
  have hV : IsUnit V.det := by
    apply isUnit_iff_ne_zero.mpr
    simpa [V, Matrix.det_fin_two, area, mul_comm] using h
  have hHD : H * V = V * D := Matrix.nonsing_inv_mul_cancel_right V (V * D) hV
  have hp (j : Fin 2) : H *ᵥ V.col j = (![x, y] : Row F) j • V.col j := by
    rw [← mulVec_single_one, mulVec_mulVec, hHD, ← mulVec_mulVec]
    change V *ᵥ (diagonal (![x, y] : Row F) *ᵥ Pi.single j 1) =
      (![x, y] : Row F) j • (V *ᵥ Pi.single j 1)
    rw [diagonal_mulVec_single, mul_one, mulVec_single, mulVec_single_one]
    funext i
    simp [mul_comm]
  have hu : V.col 0 = u := by
    funext i
    fin_cases i <;> rfl
  have hv : V.col 1 = v := by
    funext i
    fin_cases i <;> rfl
  exact ⟨H, by simpa [hu] using hp 0, by simpa [hv] using hp 1⟩

theorem rowPoly_map {F G : Type*} [CommRing F] [CommRing G]
    (f : F →+* G) (p : List (Row F)) (i : Fin 2) :
    (rowPoly p i).map f = rowPoly (p.map fun v => fun j => f (v j)) i := by
  induction p with
  | nil => simp [rowPoly]
  | cons c cs ih => simp [rowPoly, ih]

theorem rowRightEval_map {F G : Type*} [CommRing F] [CommRing G]
    (f : F →+* G) (p : List (Row F)) (H : Mat F) :
    (fun i => f (rowRightEval p H i)) =
      rowRightEval (p.map fun v => fun j => f (v j)) (H.map f) := by
  induction p with
  | nil => funext i; simp [rowRightEval]
  | cons c cs ih =>
    simp only [List.map_cons, rowRightEval, List.length_map]
    funext i
    simp only [Pi.add_apply, map_add]
    rw [congrFun ih i]
    congr 1
    rw [← Matrix.map_pow]
    exact RingHom.map_vecMul f (H ^ cs.length) c i

def complexMatrix (z : ℂ) : Mat ℝ := !![z.re, -z.im; z.im, z.re]

theorem complexMatrix_probe (z : ℂ) :
    (complexMatrix z).map Complex.ofReal *ᵥ ![(1 : ℂ), -Complex.I] =
      z • ![(1 : ℂ), -Complex.I] := by
  have hz : z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := (Complex.re_add_im z).symm
  funext i
  fin_cases i
  · simp [complexMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · simp [complexMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    conv_rhs => rw [hz]
    ring_nf
    simp [Complex.I_sq]

theorem complexMatrix_probe_conj (z : ℂ) :
    (complexMatrix z).map Complex.ofReal *ᵥ ![(1 : ℂ), Complex.I] =
      (starRingEnd ℂ) z • ![(1 : ℂ), Complex.I] := by
  have hz : (starRingEnd ℂ) z = (z.re : ℂ) - (z.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  funext i
  fin_cases i
  · simp [complexMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [hz]
    ring
  · simp [complexMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [hz]
    ring_nf
    simp [Complex.I_sq]

theorem rowEval_conj (p : List (Row ℝ)) (z : ℂ) (i : Fin 2) :
    rowEval (p.map fun v => fun j => (v j : ℂ)) ((starRingEnd ℂ) z) i =
      (starRingEnd ℂ) (rowEval (p.map fun v => fun j => (v j : ℂ)) z i) := by
  induction p with
  | nil => simp [rowEval]
  | cons a as ih =>
    simp [rowEval, ih, mul_comm]

theorem exists_right_zero (c : Row ℝ) (cs : List (Row ℝ))
    (hc : c ≠ 0) (hcs : cs ≠ []) :
    ∃ H : Mat ℝ, rowRightEval (c :: cs) H = 0 := by
  classical
  let p := c :: cs
  by_cases h : ∃ x y : ℝ, area (rowEval p x) (rowEval p y) ≠ 0
  · obtain ⟨x, y, hxy⟩ := h
    let u := normal (rowEval p x)
    let v := normal (rowEval p y)
    have huv : area u v ≠ 0 := by simpa [u, v] using hxy
    obtain ⟨H, hu, hv⟩ := matrix_with_probes u v x y huv
    refine ⟨H, row_zero_of_two_probes huv ?_ ?_⟩
    · exact (rowRightEval_probe p hu).trans (dot_normal (rowEval p x))
    · exact (rowRightEval_probe p hv).trans (dot_normal (rowEval p y))
  · push Not at h
    obtain ⟨i, hi⟩ : ∃ i : Fin 2, c i ≠ 0 := by
      by_contra! hh
      exact hc (funext hh)
    obtain ⟨s, hs⟩ : ∃ s : ℝ, rowEval p s i ≠ 0 := by
      by_contra! hh
      have hz := Polynomial.zero_of_eval_zero (rowPoly p i) (by simpa using hh)
      have hz' := congrArg (fun q : ℝ[X] => q.coeff cs.length) hz
      exact hi (by simpa [p] using hz')
    have hprop (j : Fin 2) :
        C (rowEval p s i) * rowPoly p j = C (rowEval p s j) * rowPoly p i := by
      apply Polynomial.funext
      intro x
      simp only [eval_mul, eval_C, eval_rowPoly]
      have hxs := h x s
      fin_cases i <;> fin_cases j <;> simp [area] at * <;> linarith
    let complexRows := p.map fun v => fun j => (v j : ℂ)
    have hci : ((rowPoly p i).map Complex.ofRealHom).coeff cs.length ≠ 0 := by
      simpa [p] using hi
    have hlen : 0 < cs.length := List.length_pos_iff.mpr hcs
    have hdeg : 0 < ((rowPoly p i).map Complex.ofRealHom).degree := by
      exact lt_of_lt_of_le (by exact_mod_cast hlen)
        (Polynomial.le_degree_of_ne_zero hci)
    obtain ⟨z, hz⟩ := Complex.exists_root hdeg
    have hroot : rowEval complexRows z i = 0 := by
      simpa [Polynomial.IsRoot, rowPoly_map, complexRows] using hz
    have hrow : rowEval complexRows z = 0 := by
      funext j
      have hh := congrArg
        (fun f : ℝ[X] => (f.map Complex.ofRealHom).eval z) (hprop j)
      simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_C,
        rowPoly_map, eval_rowPoly] at hh
      change Complex.ofReal (rowEval p s i) * rowEval complexRows z j =
        Complex.ofReal (rowEval p s j) * rowEval complexRows z i at hh
      rw [hroot, mul_zero] at hh
      exact (mul_eq_zero.mp hh).resolve_left (by exact_mod_cast hs)
    have hrow_conj : rowEval complexRows ((starRingEnd ℂ) z) = 0 := by
      funext j
      rw [show rowEval complexRows ((starRingEnd ℂ) z) j = (starRingEnd ℂ) (rowEval complexRows z j) from
        rowEval_conj p z j, hrow]
      simp
    let H := complexMatrix z
    let u : Row ℂ := ![1, -Complex.I]
    let v : Row ℂ := ![1, Complex.I]
    have harea : area u v ≠ 0 := by
      simp [area, u, v]
    have hu : rowRightEval complexRows (H.map Complex.ofReal) ⬝ᵥ u = 0 := by
      rw [rowRightEval_probe complexRows (complexMatrix_probe z), hrow]
      simp
    have hv : rowRightEval complexRows (H.map Complex.ofReal) ⬝ᵥ v = 0 := by
      rw [rowRightEval_probe complexRows (complexMatrix_probe_conj z), hrow_conj]
      simp
    have hzero := row_zero_of_two_probes harea hu hv
    refine ⟨H, ?_⟩
    funext j
    have hm := congrFun (rowRightEval_map Complex.ofRealHom p H) j
    change Complex.ofReal (rowRightEval p H j) = rowRightEval complexRows (H.map Complex.ofReal) j at hm
    rw [hzero] at hm
    exact Complex.ofReal_injective (by simpa using hm)


/-- A real polynomial row of width two factors into its leading row
followed by exactly one monic linear factor per degree. -/
theorem row_factors (a : Row ℝ) (cs : List (Row ℝ)) (ha : a ≠ 0) :
    ∃ factors : List (Mat ℝ), factors.length = cs.length ∧
        ∀ t : ℝ, rowEval (a :: cs) t = a ᵥ* (factors.map (linear t)).prod := by
  induction hn : cs.length using Nat.strong_induction_on generalizing cs with
  | ind n ih =>
    cases cs with
    | nil => exact ⟨[], hn, by simp [rowEval, vecMul_one]⟩
    | cons b bs =>
      obtain ⟨H, hH⟩ := exists_right_zero a (b :: bs) ha (by simp)
      let qs := (rightDivide H (a ᵥ* H + b) bs).1
      have hq : qs.length = bs.length := rightDivide_length H _ _
      have hlt : qs.length < n := by
        rw [hq, ← hn, List.length_cons]
        omega
      obtain ⟨factors, hf, he⟩ := ih qs.length hlt qs rfl
      refine ⟨factors ++ [H], by simp [hf, hq, ← hn], ?_⟩
      intro t
      have hrem : (rightDivide H a (b :: bs)).2 = 0 :=
        (rightDivide_remainder H a (b :: bs)).trans hH
      rw [rightDivide_evaluation H a (b :: bs), hrem, add_zero]
      change rowEval (a :: qs) t ᵥ* linear t H = _
      rw [he t, vecMul_vecMul]
      simp

/-- Evaluate the central-indeterminate polynomial represented by a
coefficient list in descending order. -/
def matrixEval : List (Mat ℝ) → ℝ → Mat ℝ
  | [], _ => 0
  | a :: as, t => t ^ as.length • a + matrixEval as t

/-- The corresponding matrix with scalar polynomial entries. -/
noncomputable def matrixPoly (p : List (Mat ℝ)) : Mat (ℝ[X]) :=
  fun i j => rowPoly (p.map fun A => A i) j

theorem matrixEval_row (p : List (Mat ℝ)) (t : ℝ) (i j : Fin 2) :
    matrixEval p t i j = rowEval (p.map fun A => A i) t j := by
  induction p with
  | nil => rfl
  | cons a cs ih => simp [matrixEval, rowEval, ih]

@[simp] theorem eval_matrixPoly (p : List (Mat ℝ)) (t : ℝ) (i j : Fin 2) :
    (matrixPoly p i j).eval t = matrixEval p t i j := by
  simp [matrixPoly, matrixEval_row]

@[simp] theorem coeff_matrixPoly_head (a : Mat ℝ) (cs : List (Mat ℝ)) (i j : Fin 2) :
    (matrixPoly (a :: cs) i j).coeff cs.length = a i j := by
  simpa [matrixPoly] using
    (coeff_rowPoly_head (a i) (cs.map fun A => A i) j)

theorem coeff_matrixPoly_of_ge (p : List (Mat ℝ)) (i j : Fin 2) (k : ℕ)
    (h : p.length ≤ k) : (matrixPoly p i j).coeff k = 0 := by
  exact coeff_rowPoly_of_ge _ _ _ (by simpa using h)

theorem matrixEval_outer (u : Row ℝ) (p : List (Row ℝ)) (t : ℝ) :
    matrixEval (p.map (vecMulVec u)) t = vecMulVec u (rowEval p t) := by
  induction p with
  | nil => simp [matrixEval, rowEval]
  | cons a cs ih =>
    simp [matrixEval, rowEval, ih, Matrix.vecMulVec_smul, Matrix.vecMulVec_add]

/-- A nonzero singular real 2-by-2 matrix is an outer product of a
nonzero column and a nonzero row. -/
theorem singular_outer (A : Mat ℝ) (hA : A ≠ 0) (hd : A.det = 0) :
    ∃ u v : Row ℝ, u ≠ 0 ∧ v ≠ 0 ∧ A = vecMulVec u v := by
  obtain ⟨i, j, hij⟩ : ∃ i j : Fin 2, A i j ≠ 0 := by
    by_contra! h
    exact hA (Matrix.ext fun i j => h i j)
  let u : Row ℝ := A.col j
  let v : Row ℝ := fun k => A i k / A i j
  have hv : v j = 1 := div_self hij
  refine ⟨u, v, ?_, ?_, Matrix.ext fun r k => ?_⟩
  · intro h
    exact hij (congrFun h i)
  · intro h
    have h₀ := congrFun h j
    rw [hv] at h₀
    exact one_ne_zero h₀
  change A r k = A r j * (A i k / A i j)
  rw [← mul_div_assoc, eq_div_iff hij]
  rw [Matrix.det_fin_two] at hd
  fin_cases i <;> fin_cases j <;> fin_cases r <;> fin_cases k <;> norm_num at * <;> nlinarith


/-- Inclusion of column spaces is equivalent to being a right multiple. -/
theorem column_space_iff_right_multiple (A B : Mat ℝ) :
    Set.range B.mulVec ⊆ Set.range A.mulVec ↔ ∃ M : Mat ℝ, B = A * M := by
  constructor
  · intro h
    have hc (j : Fin 2) : ∃ x : Row ℝ, A *ᵥ x = B.col j :=
      h ⟨Pi.single j 1, mulVec_single_one B j⟩
    choose f hf using hc
    refine ⟨(fun i j => f j i), Matrix.ext fun i j => ?_⟩
    exact (congrFun (hf j) i).symm
  · rintro ⟨M, rfl⟩ z ⟨x, rfl⟩
    exact ⟨M *ᵥ x, mulVec_mulVec _ _ _⟩

def columnRelation (u : Row ℝ) (p : Fin 2) (A : Mat ℝ) : Prop :=
  ∀ i j, A i j * u p = A p j * u i

theorem outer_columnRelation (u v : Row ℝ) (p : Fin 2) :
    columnRelation u p (vecMulVec u v) := by
  intro i j
  simp only [vecMulVec_apply]
  ring

theorem outer_of_columnRelation (u : Row ℝ) (p : Fin 2) (A : Mat ℝ)
    (hu : u p ≠ 0) (hA : columnRelation u p A) :
    ∃ v : Row ℝ, A = vecMulVec u v := by
  refine ⟨fun j => A p j / u p, Matrix.ext fun i j => ?_⟩
  change A i j = u i * (A p j / u p)
  rw [← mul_div_assoc, eq_div_iff hu, mul_comm (u i)]
  exact hA i j

theorem columnRelation_of_eval (u : Row ℝ) (p : Fin 2) (as : List (Mat ℝ))
    (h : ∀ t : ℝ, columnRelation u p (matrixEval as t)) :
    ∀ A ∈ as, columnRelation u p A := by
  induction as with
  | nil => simp
  | cons c cs ih =>
    have hc : columnRelation u p c := by
      intro i j
      have hp : matrixPoly (c :: cs) i j * C (u p) =
          matrixPoly (c :: cs) p j * C (u i) := by
        apply Polynomial.funext
        intro t
        simpa using h t i j
      have hcoeff := congrArg (fun f : ℝ[X] => f.coeff cs.length) hp
      simpa using hcoeff
    have htail (t : ℝ) : columnRelation u p (matrixEval cs t) := by
      intro i j
      have ht := h t i j
      simp only [matrixEval, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at ht
      linear_combination ht - t ^ cs.length * hc i j
    intro A hA
    rcases List.mem_cons.mp hA with hA | hA
    · simpa [hA] using hc
    · exact ih htail A hA

theorem right_multiple_from_outer (u v w : Row ℝ) (hv : v ≠ 0) :
    ∃ M : Mat ℝ, vecMulVec u w = vecMulVec u v * M := by
  obtain ⟨j, hj⟩ : ∃ j : Fin 2, v j ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  refine ⟨vecMulVec (Pi.single j ((v j)⁻¹)) w, ?_⟩
  rw [vecMulVec_mul_vecMulVec, dotProduct_single]
  simp [mul_inv_cancel₀ hj]

theorem rows_of_right_multiples (u v : Row ℝ) (as : List (Mat ℝ))
    (h : ∀ A ∈ as, ∃ M : Mat ℝ, A = vecMulVec u v * M) :
    ∃ rows : List (Row ℝ), as = rows.map (vecMulVec u) := by
  induction as with
  | nil => exact ⟨[], rfl⟩
  | cons c cs ih =>
    obtain ⟨M, hM⟩ := h c (by simp)
    obtain ⟨rows, hrows⟩ := ih fun A hA => h A (by simp [hA])
    refine ⟨(v ᵥ* M) :: rows, ?_⟩
    simp [hM, hrows, vecMulVec_mul]

/-- Full linear factorization in the nonmonic convention: the leftmost
matrix is the original leading coefficient, and there is one factor
per degree. Equality for every real parameter is polynomial equality. -/
def Factors (lead : Mat ℝ) (tail : List (Mat ℝ)) : Prop :=
  ∃ fs : List (Mat ℝ), fs.length = tail.length ∧
    ∀ t : ℝ, matrixEval (lead :: tail) t = lead * (fs.map (linear t)).prod

/-- The exact column-space characterization for a nonzero singular
leading coefficient. -/
theorem split_factor_iff (lead : Mat ℝ) (tail : List (Mat ℝ))
    (h₀ : lead ≠ 0) (hd : lead.det = 0) :
    Factors lead tail ↔ ∀ B ∈ tail, Set.range B.mulVec ⊆ Set.range lead.mulVec := by
  obtain ⟨u, v, hu, hv, hlead⟩ := singular_outer lead h₀ hd
  constructor
  · rintro ⟨fs, _, hf⟩ B hB
    obtain ⟨p, hp⟩ : ∃ p : Fin 2, u p ≠ 0 := by
      by_contra! h
      exact hu (funext h)
    have he (t : ℝ) : columnRelation u p (matrixEval (lead :: tail) t) := by
      rw [hf t, hlead, vecMulVec_mul]
      exact outer_columnRelation _ _ _
    have hr := columnRelation_of_eval u p (lead :: tail) he B (by simp [hB])
    obtain ⟨w, hw⟩ := outer_of_columnRelation u p B hp hr
    rw [column_space_iff_right_multiple, hlead, hw]
    exact right_multiple_from_outer _ _ _ hv
  · intro h
    obtain ⟨rows, hrows⟩ := rows_of_right_multiples u v tail fun B hB => by
      simpa [← hlead] using (column_space_iff_right_multiple lead B).mp (h B hB)
    obtain ⟨fs, hf, he⟩ := row_factors v rows hv
    refine ⟨fs, by simpa [hrows] using hf, ?_⟩
    intro t
    rw [hlead, hrows, ← List.map_cons, matrixEval_outer, he t, vecMulVec_mul]


theorem coeff_top_matrix_prod (a : Mat ℝ) (as : List (Mat ℝ)) (i j k l : Fin 2) :
    (matrixPoly (a :: as) i j * matrixPoly (a :: as) k l).coeff
      (as.length + as.length) = a i j * a k l := by
  rw [Polynomial.coeff_mul, Finset.sum_eq_single (as.length, as.length)]
  · simp
  · intro b hb hne
    have hsum := Finset.mem_antidiagonal.mp hb
    have hlarge : (a :: as).length ≤ b.1 ∨ (a :: as).length ≤ b.2 := by
      by_contra! hh
      apply hne
      apply Prod.ext <;> simp at hh <;> omega
    rcases hlarge with h | h
    · rw [coeff_matrixPoly_of_ge _ _ _ _ h, zero_mul]
    · rw [coeff_matrixPoly_of_ge _ _ _ _ h, mul_zero]
  · simp

theorem singular_lead_of_zero_norm (lead : Mat ℝ) (tail : List (Mat ℝ))
    (hz : (matrixPoly (lead :: tail)).det = 0) : lead.det = 0 := by
  have h := congrArg (fun f : ℝ[X] => f.coeff (tail.length + tail.length)) hz
  simpa only [Matrix.det_fin_two, Polynomial.coeff_sub, coeff_top_matrix_prod,
    Polynomial.coeff_zero] using h

noncomputable def linearPoly (H : Mat ℝ) : Mat (ℝ[X]) :=
  (X : ℝ[X]) • (1 : Mat (ℝ[X])) - H.map Polynomial.C

theorem eval_linearPoly (t : ℝ) (H : Mat ℝ) :
    (Polynomial.evalRingHom t).mapMatrix (linearPoly H) = linear t H := by
  ext i j
  by_cases hij : i = j <;>
    simp [linearPoly, linear, RingHom.mapMatrix_apply, hij, smul_eq_mul]

theorem eval_matrixPoly_map (p : List (Mat ℝ)) (t : ℝ) :
    (Polynomial.evalRingHom t).mapMatrix (matrixPoly p) = matrixEval p t := by
  ext i j
  exact eval_matrixPoly p t i j

theorem eval_factor_product (lead : Mat ℝ) (fs : List (Mat ℝ)) (t : ℝ) :
    (Polynomial.evalRingHom t).mapMatrix
      (lead.map Polynomial.C * (fs.map linearPoly).prod) =
        lead * (fs.map (linear t)).prod := by
  rw [map_mul, map_list_prod]
  have hl : (Polynomial.evalRingHom t).mapMatrix (lead.map Polynomial.C) = lead := by
    ext i j
    simp [RingHom.mapMatrix_apply]
  rw [hl, List.map_map]
  congr 1
  apply congrArg List.prod
  exact List.map_congr_left fun H _ => eval_linearPoly t H

/-- The full split-quaternion zero-norm criterion in the source's
nonmonic factorization convention, with polynomial equality. -/
theorem zero_norm_factorization_iff (lead : Mat ℝ) (tail : List (Mat ℝ))
    (hne : lead ≠ 0) (hnorm : (matrixPoly (lead :: tail)).det = 0) :
    (∃ factors : List (Mat ℝ), factors.length = tail.length ∧
      matrixPoly (lead :: tail) =
        lead.map Polynomial.C * (factors.map linearPoly).prod) ↔
      ∀ B ∈ tail, Set.range B.mulVec ⊆ Set.range lead.mulVec := by
  have hsing := singular_lead_of_zero_norm lead tail hnorm
  rw [← split_factor_iff lead tail hne hsing]
  constructor
  · rintro ⟨fs, hlen, heq⟩
    refine ⟨fs, hlen, fun t => ?_⟩
    have ht := congrArg (Polynomial.evalRingHom t).mapMatrix heq
    rwa [eval_matrixPoly_map, eval_factor_product] at ht
  · rintro ⟨fs, hlen, heq⟩
    refine ⟨fs, hlen, Matrix.ext fun i j => Polynomial.funext fun t => ?_⟩
    have ht := congrArg (fun A : Mat ℝ => A i j)
      ((eval_matrixPoly_map (lead :: tail) t).trans ((heq t).trans
        (eval_factor_product lead fs t).symm))
    exact ht


def witnessLead : Mat ℝ := !![1, 0; 0, 0]

def witnessMiddle : Mat ℝ := !![0, 1; 1, 0]

def witnessConstant : Mat ℝ := !![0, 0; 0, 1]

/-- The zero-norm quadratic (t²,t;t,1) has a nonzero leading coefficient
and no factorization with that coefficient outside the monic product. -/
theorem quadratic_obstruction :
    let tail : List (Mat ℝ) := [witnessMiddle, witnessConstant]
    witnessLead ≠ 0 ∧ (matrixPoly (witnessLead :: tail)).det = 0 ∧
      ¬ (∃ f : List (Mat ℝ), f.length = 2 ∧ matrixPoly (witnessLead :: tail) =
        witnessLead.map Polynomial.C * (f.map linearPoly).prod) := by
  dsimp only
  have hn : witnessLead ≠ 0 := by
    intro h
    have hh := congrArg (fun A : Mat ℝ => A 0 0) h
    norm_num [witnessLead] at hh
  have hz : (matrixPoly [witnessLead, witnessMiddle, witnessConstant]).det = 0 := by
    rw [Matrix.det_fin_two]
    norm_num [matrixPoly, rowPoly, witnessLead, witnessMiddle, witnessConstant]
    ring
  refine ⟨hn, hz, ?_⟩
  rintro ⟨f, hlen, hf⟩
  have hc := (zero_norm_factorization_iff witnessLead [witnessMiddle, witnessConstant]
    hn hz).mp ⟨f, hlen, hf⟩
  have hy : witnessMiddle.mulVec ![1, 0] ∈ Set.range witnessMiddle.mulVec :=
    ⟨![1, 0], rfl⟩
  obtain ⟨x, hx⟩ := hc witnessMiddle (by simp) hy
  have hh := congrArg (fun y : Row ℝ => y 1) hx
  norm_num [witnessLead, witnessMiddle, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hh

end SplitFactorization
