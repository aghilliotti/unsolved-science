import Mathlib.Data.Matrix.Reflection
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Noetherian.Basic

open Matrix Polynomial
open scoped Matrix

namespace SASCounterexample

variable (K : Type*) [Field K]

/-- The path algebra with a loop at the first vertex and one arrow from the second vertex. -/
def paths : Subalgebra K (Matrix (Fin 2) (Fin 2) (Polynomial K)) where
  carrier := {A | A 0 1 = 0 ∧ ∃ c : K, A 1 1 = C c}
  add_mem' := by
    rintro A B ⟨hA, a, ha⟩ ⟨hB, b, hb⟩
    exact ⟨by simp [hA, hB], a + b, by simp [ha, hb]⟩
  mul_mem' := by
    rintro A B ⟨hA, a, ha⟩ ⟨hB, b, hb⟩
    exact ⟨by simp [Matrix.mul_apply, Fin.sum_univ_two, hA, hB], a * b,
      by simp [Matrix.mul_apply, Fin.sum_univ_two, hB, ha, hb]⟩
  algebraMap_mem' := by
    intro c
    refine ⟨?_, c, ?_⟩ <;>
      simp [Matrix.algebraMap_matrix_apply, Polynomial.algebraMap_eq]

noncomputable def arrow (f : Polynomial K) : paths K :=
  ⟨!![0, 0; f, 0], by
    change (0 : Polynomial K) = 0 ∧ ∃ c : K, 0 = C c
    exact ⟨rfl, 0, by simp⟩⟩

@[simp] theorem arrow_top_left (f : Polynomial K) : (arrow K f).1 0 0 = 0 := rfl
@[simp] theorem arrow_lower_left (f : Polynomial K) : (arrow K f).1 1 0 = f := rfl
@[simp] theorem arrow_lower_right (f : Polynomial K) : (arrow K f).1 1 1 = 0 := rfl

/-- The left ideals consisting of arrow-path coefficients up to the given degree. -/
def leftIdeal (N : ℕ) : Ideal (paths K) where
  carrier := {a | a.1 0 0 = 0 ∧ a.1 1 1 = 0 ∧
    ∀ n > N, (a.1 1 0).coeff n = 0}
  zero_mem' := by
    simp
  add_mem' := by
    rintro a b ⟨ha₀, ha₁, ha₂⟩ ⟨hb₀, hb₁, hb₂⟩
    refine ⟨by simp [ha₀, hb₀], by simp [ha₁, hb₁], ?_⟩
    intro n hn
    simp [ha₂ n hn, hb₂ n hn]
  smul_mem' := by
    rintro r a ⟨ha₀, ha₁, ha₂⟩
    obtain ⟨hru, c, hrc⟩ := r.property
    obtain ⟨hau, _⟩ := a.property
    change (r.1 * a.1) 0 0 = 0 ∧
      (r.1 * a.1) 1 1 = 0 ∧ ∀ n > N, ((r.1 * a.1) 1 0).coeff n = 0
    refine ⟨by simp [Matrix.mul_apply, Fin.sum_univ_two, ha₀, hru],
      by simp [Matrix.mul_apply, Fin.sum_univ_two, ha₁, hau], ?_⟩
    intro n hn
    simp [Matrix.mul_apply, Fin.sum_univ_two, ha₀, hrc, ha₂ n hn]

theorem leftIdeal_strictMono : StrictMono (leftIdeal K) := by
  intro m n h
  refine lt_of_le_of_ne ?_ ?_
  · intro a ha
    change _ ∧ _ ∧ ∀ j > m, _ at ha
    change _ ∧ _ ∧ ∀ j > n, _
    exact ⟨ha.1, ha.2.1, fun j hj => ha.2.2 j (h.trans hj)⟩
  · intro he
    let a : paths K := arrow K ((X : Polynomial K) ^ (m + 1))
    have ha : a ∈ leftIdeal K n := by
      change _ ∧ _ ∧ ∀ j > n, ((X : Polynomial K) ^ (m + 1)).coeff j = 0
      refine ⟨rfl, rfl, fun j hj => ?_⟩
      rw [coeff_X_pow]
      simp [(Nat.ne_of_lt ((Nat.succ_le_of_lt h).trans_lt hj)).symm]
    rw [← he] at ha
    have hx := ha.2.2 (m + 1) (Nat.lt_succ_self m)
    change ((X : Polynomial K) ^ (m + 1)).coeff (m + 1) = 0 at hx
    simp at hx

theorem paths_not_left_noetherian : ¬ IsNoetherianRing (paths K) := by
  intro h
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr h
    (⟨leftIdeal K, (leftIdeal_strictMono K).monotone⟩)
  have he := hn (n + 1) (Nat.le_succ n)
  change leftIdeal K n = leftIdeal K (n + 1) at he
  exact (ne_of_lt (leftIdeal_strictMono K (Nat.lt_succ_self n))) he

abbrev D := Polynomial (Polynomial K)
abbrev Pz := Polynomial (paths K)

noncomputable def evaluateXOne : D K →+* Pz K :=
  (mapRingHom (algebraMap K (paths K))).comp (evalRingHom (1 : Polynomial K))

/-- Embed the triangular algebra in a product with its actual D corner as first coordinate.
The upper-left entry of the matrix governs the left action on the upper-right P[z] module. -/
noncomputable def counterexample :
    Subring (D K × Matrix (Fin 2) (Fin 2) (Pz K)) where
  carrier := {a | a.2 0 0 = evaluateXOne K a.1 ∧ a.2 1 0 = 0 ∧
    ∃ p : paths K, a.2 1 1 = C p}
  zero_mem' := by exact ⟨by simp, by simp, 0, by simp⟩
  one_mem' := by exact ⟨by simp, by simp, 1, by simp⟩
  add_mem' := by
    rintro a b ⟨ha, hla, p, hp⟩ ⟨hb, hlb, q, hq⟩
    exact ⟨by simp [ha,hb], by simp [hla,hlb], p+q, by simp [hp,hq]⟩
  neg_mem' := by
    rintro a ⟨ha, hla, p, hp⟩
    exact ⟨by simp [ha], by simp [hla], -p, by simp [hp]⟩
  mul_mem' := by
    rintro a b ⟨ha, hla, p, hp⟩ ⟨hb, hlb, q, hq⟩
    exact ⟨by simp [Matrix.mul_apply, Fin.sum_univ_two, ha, hb, hlb],
      by simp [Matrix.mul_apply, Fin.sum_univ_two, hla, hlb], p*q,
      by simp [Matrix.mul_apply, Fin.sum_univ_two, hla, hp, hq]⟩

noncomputable def projectPaths : counterexample K →+* paths K where
  toFun a := constantCoeff (a.1.2 1 1)
  map_zero' := by simp
  map_one' := by simp
  map_add' a b := by
    change constantCoeff (a.1.2 1 1 + b.1.2 1 1) = _
    rw [map_add]
  map_mul' a b := by
    change constantCoeff ((a.1.2 * b.1.2) 1 1) = _
    simp [Matrix.mul_apply, Fin.sum_univ_two, a.property.2.1]

noncomputable def fromPaths (p : paths K) : counterexample K :=
  ⟨(0, !![0, 0; 0, C p]), by
    change (0 : Pz K) = evaluateXOne K 0 ∧ (0 : Pz K) = 0 ∧ ∃ q : paths K, C p = C q
    exact ⟨by simp, rfl, p, rfl⟩⟩

theorem projectPaths_surjective : Function.Surjective (projectPaths K) :=
  fun p => ⟨fromPaths K p, by change constantCoeff (C p) = p; simp⟩

theorem not_left_noetherian : ¬ IsNoetherianRing (counterexample K) := by
  intro h
  exact paths_not_left_noetherian K
    (isNoetherianRing_of_surjective _ _ (projectPaths K) (projectPaths_surjective K))

noncomputable def diagonalCorner : counterexample K :=
  ⟨(1, !![1, 0; 0, 0]), by
    change (1 : Pz K) = evaluateXOne K 1 ∧ (0 : Pz K) = 0 ∧ ∃ p : paths K, 0 = C p
    exact ⟨by simp, rfl, 0, by simp⟩⟩

theorem zero_divisors :
    ∃ a b : counterexample K, a ≠ 0 ∧ b ≠ 0 ∧ a * b = 0 := by
  let a := diagonalCorner K
  let b := fromPaths K 1
  refine ⟨a,b,?_,?_,?_⟩
  · intro h
    have hh := congrArg (fun (g : counterexample K) => g.1.1) h
    change (1 : D K) = 0 at hh
    exact one_ne_zero hh
  · intro h
    have hh := congrArg (projectPaths K) h
    change constantCoeff (C (1 : paths K)) = projectPaths K 0 at hh
    simp at hh
  · apply Subtype.ext
    apply Prod.ext
    · change (1 : D K) * 0 = 0
      simp
    · change (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) (Pz K)) * !![0, 0; 0, C 1] = 0
      rw [Matrix.mul_fin_two]
      ext i j
      fin_cases i <;> fin_cases j <;> simp


noncomputable def pathVertexB : paths K :=
  ⟨!![0, 0; 0, 1], by
    change (0 : Polynomial K) = 0 ∧ ∃ c : K, 1 = C c
    exact ⟨rfl, 1, by simp⟩⟩

theorem central_path_scalar (a : paths K) (ha : ∀ b : paths K, a * b = b * a) :
    ∃ c : K, a = algebraMap K (paths K) c := by
  obtain ⟨hu, c, hc⟩ := a.property
  have hl := congrArg (fun (m : paths K) => m.1 1 0) (ha (pathVertexB K))
  change (a.1 * (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) (Polynomial K))) 1 0 =
    ((!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) (Polynomial K)) * a.1) 1 0 at hl
  simp [Matrix.mul_apply, Fin.sum_univ_two] at hl
  have ht := congrArg (fun (m : paths K) => m.1 1 0) (ha (arrow K 1))
  change (a.1 * (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) (Polynomial K))) 1 0 =
    ((!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) (Polynomial K)) * a.1) 1 0 at ht
  simp [Matrix.mul_apply, Fin.sum_univ_two, hc] at ht
  refine ⟨c, Subtype.ext ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.algebraMap_matrix_apply, Polynomial.algebraMap_eq, hc, hu, ht, ← hl]

noncomputable def upperRight (f : Pz K) : counterexample K :=
  ⟨(0, !![0, f; 0, 0]), by
    change (0 : Pz K) = evaluateXOne K 0 ∧ (0 : Pz K) = 0 ∧ ∃ p : paths K, 0 = C p
    exact ⟨by simp, rfl, 0, by simp⟩⟩

theorem central_idempotent (a : counterexample K) (hc : ∀ b : counterexample K, a * b = b * a)
    (hi : a * a = a) : a = 0 ∨ a = 1 := by
  obtain ⟨hleft, hlower, p, hright⟩ := a.property
  have hu := congrArg (fun (g : counterexample K) => g.1.2 0 1) (hc (diagonalCorner K))
  change (a.1.2 * (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) (Pz K))) 0 1 =
    ((!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) (Pz K)) * a.1.2) 0 1 at hu
  simp [Matrix.mul_apply, Fin.sum_univ_two] at hu
  have hdiag := congrArg (fun (g : counterexample K) => g.1.2 0 1) (hc (upperRight K 1))
  change (a.1.2 * (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) (Pz K))) 0 1 =
    ((!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) (Pz K)) * a.1.2) 0 1 at hdiag
  simp [Matrix.mul_apply, Fin.sum_univ_two] at hdiag
  have hid := congrArg (fun (g : counterexample K) => g.1.1) hi
  change a.1.1 * a.1.1 = a.1.1 at hid
  have hsplit : a.1.1 = 0 ∨ a.1.1 = 1 := by
    have hz : a.1.1 * (a.1.1 - 1) = 0 := by simp [mul_sub, hid]
    rcases mul_eq_zero.mp hz with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h)
  rcases hsplit with h | h
  · left
    apply Subtype.ext
    apply Prod.ext
    · exact h
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [hleft, h, hlower, ← hu, ← hdiag]
  · right
    apply Subtype.ext
    apply Prod.ext
    · exact h
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [hleft, h, hlower, ← hu, ← hdiag]

theorem upperRight_koszul (z : Pz K) :
    Function.Injective (fun m : Pz K => (m, z * m)) ∧
    (∀ a b : Pz K, b - z * a = 0 ↔ ∃ m : Pz K, (m, z * m) = (a, b)) ∧
    Function.Surjective (fun ab : Pz K × Pz K => ab.2 - z * ab.1) := by
  refine ⟨fun a b h => congrArg Prod.fst h, ?_, ?_⟩
  · intro a b
    constructor
    · intro h
      exact ⟨a, Prod.ext rfl (sub_eq_zero.mp h).symm⟩
    · rintro ⟨m, h⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact sub_self _
  · exact fun b => ⟨(0,b), by simp⟩


noncomputable def fromD (d : D K) : counterexample K :=
  ⟨(d, !![evaluateXOne K d, 0; 0, 0]), by
    change evaluateXOne K d = evaluateXOne K d ∧ (0 : Pz K) = 0 ∧ ∃ p : paths K, 0 = C p
    exact ⟨rfl, rfl, 0, by simp⟩⟩

theorem x_fixes_upperRight (m : Pz K) :
    fromD K X * upperRight K m = upperRight K m := by
  apply Subtype.ext
  apply Prod.ext
  · change (X : D K) * 0 = 0
    simp
  · change (!![evaluateXOne K X, 0; 0, 0] : Matrix (Fin 2) (Fin 2) (Pz K)) *
      !![0, m; 0, 0] = !![0, m; 0, 0]
    rw [Matrix.mul_fin_two]
    have heval : evaluateXOne K X = 1 := by
      simp [evaluateXOne, evalRingHom]
    simp [heval]

noncomputable def augmentationD : D K →+* K :=
  (constantCoeff : Polynomial K →+* K).comp
    (constantCoeff : D K →+* Polynomial K)

theorem d_corner_koszul :
    let x : D K := X
    let z : D K := C X
    Function.Injective (fun m : D K => (x * m, z * m)) ∧
    (∀ a b : D K, x * b - z * a = 0 ↔ ∃ m : D K, (x * m, z * m) = (a, b)) ∧
    (∀ d : D K, augmentationD K d = 0 ↔ ∃ a b : D K, x * b - z * a = d) := by
  dsimp
  constructor
  · intro a b h
    exact mul_left_cancel₀ X_ne_zero (congrArg Prod.fst h)
  constructor
  · intro a b
    constructor
    · intro h
      have hprod := sub_eq_zero.mp h
      have hconst := congrArg (constantCoeff : D K →+* Polynomial K) hprod
      have ha : a.coeff 0 = 0 := by
        have hz : (X : Polynomial K) * a.coeff 0 = 0 := by
          simpa [constantCoeff_apply] using hconst.symm
        exact (mul_eq_zero.mp hz).resolve_left X_ne_zero
      obtain ⟨m, hm⟩ := X_dvd_iff.mpr ha
      have hmb : b = C (X : Polynomial K) * m := by
        apply mul_left_cancel₀ (X_ne_zero : (X : D K) ≠ 0)
        rw [hprod, hm]
        ring
      exact ⟨m, Prod.ext hm.symm hmb.symm⟩
    · rintro ⟨m, h⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      ring
  · intro d
    constructor
    · intro hd
      have hdz : (d.coeff 0).coeff 0 = 0 := hd
      obtain ⟨c, hc⟩ := X_dvd_iff.mpr hdz
      have hx : X ∣ d - C (d.coeff 0) := by
        rw [X_dvd_iff]
        simp
      obtain ⟨b, hb⟩ := hx
      refine ⟨-(C c), b, ?_⟩
      rw [← hb, hc, map_mul]
      ring
    · rintro ⟨a, b, rfl⟩
      simp [augmentationD, constantCoeff_apply]


noncomputable def assemble (d : D K) (p : paths K) (m : Pz K) : counterexample K :=
  ⟨(d, !![evaluateXOne K d, m; 0, C p]), by
    change evaluateXOne K d = evaluateXOne K d ∧ (0 : Pz K) = 0 ∧ ∃ q : paths K, C p = C q
    exact ⟨rfl, rfl, p, rfl⟩⟩

private theorem pathCorner (a : counterexample K) :
    C (projectPaths K a) = a.1.2 1 1 := by
  obtain ⟨p, hp⟩ := a.property.2.2
  change C (constantCoeff (a.1.2 1 1)) = a.1.2 1 1
  rw [hp]
  simp

theorem coordinate_reconstruction (a : counterexample K) :
    assemble K a.1.1 (projectPaths K a) (a.1.2 0 1) = a := by
  obtain ⟨hleft, hlow, _⟩ := a.property
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · change (!![evaluateXOne K a.1.1, a.1.2 0 1; 0, C (projectPaths K a)] :
      Matrix (Fin 2) (Fin 2) (Pz K)) = a.1.2
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hleft, hlow, pathCorner]

/-- Exact block coordinates, including the twisted left action on the module. -/
theorem multiplication_coordinates (d d' : D K) (p p' : paths K) (m m' : Pz K) :
    assemble K d p m * assemble K d' p' m' =
      assemble K (d * d') (p * p') (evaluateXOne K d * m' + m * C p') := by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · change !![evaluateXOne K d, m; 0, C p] * !![evaluateXOne K d', m'; 0, C p'] =
      !![evaluateXOne K (d * d'), evaluateXOne K d * m' + m * C p'; 0, C (p * p')]
    rw [Matrix.mul_fin_two]
    simp

noncomputable def augmentation : counterexample K →+* K :=
  (augmentationD K).comp ((RingHom.fst _ _).comp (counterexample K).subtype)

theorem augmentation_surjective : Function.Surjective (augmentation K) := by
  intro c
  refine ⟨assemble K (C (C c)) 0 0, ?_⟩
  change constantCoeff (constantCoeff (C (C c))) = c
  simp

/-- The row module eB in (D,P[z]) coordinates, with its dual Koszul maps. -/
abbrev RowModule := D K × Pz K

noncomputable def koszulFirst (t : RowModule K) : RowModule K × RowModule K :=
  (((X : D K) * t.1, t.2), (C X * t.1, (X : Pz K) * t.2))

noncomputable def koszulSecond (ab : RowModule K × RowModule K) : RowModule K :=
  ((X : D K) * ab.2.1 - C X * ab.1.1, ab.2.2 - (X : Pz K) * ab.1.2)

theorem dual_koszul_exact :
    Function.Injective (koszulFirst K) ∧
    (∀ ab, koszulSecond K ab = 0 ↔ ∃ t, koszulFirst K t = ab) ∧
    (∀ t, augmentationD K t.1 = 0 ↔ ∃ ab, koszulSecond K ab = t) := by
  obtain ⟨hd₀, hd₁, hd₂⟩ := d_corner_koszul K
  obtain ⟨_, hm₁, hm₂⟩ := upperRight_koszul K (X : Pz K)
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨d, m⟩ ⟨d', m'⟩ h
    have hdx : (X : D K) * d = X * d' := congrArg (fun v => v.1.1) h
    have hdz : C (X : Polynomial K) * d = C X * d' := congrArg (fun v => v.2.1) h
    have hme : m = m' := congrArg (fun v => v.1.2) h
    exact Prod.ext (hd₀ (Prod.ext hdx hdz)) hme
  · rintro ⟨⟨a, m⟩, ⟨b, n⟩⟩
    constructor
    · intro h
      have h₀ := congrArg Prod.fst h
      have h₁ := congrArg Prod.snd h
      obtain ⟨d, hd⟩ := (hd₁ a b).mp h₀
      obtain ⟨q, hq⟩ := (hm₁ m n).mp h₁
      obtain ⟨hdLeft, hdRight⟩ := Prod.mk.inj hd
      obtain ⟨hqLeft, hqRight⟩ := Prod.mk.inj hq
      exact ⟨(d,q), Prod.ext (Prod.ext hdLeft hqLeft) (Prod.ext hdRight hqRight)⟩
    · rintro ⟨⟨d,q⟩, h⟩
      rw [← h]
      apply Prod.ext
      · exact (hd₁ _ _).mpr ⟨d,rfl⟩
      · exact (hm₁ _ _).mpr ⟨q,rfl⟩
  · rintro ⟨d,m⟩
    constructor
    · intro h
      obtain ⟨a,b,h₀⟩ := (hd₂ d).mp h
      obtain ⟨⟨u,v⟩,h₁⟩ := hm₂ m
      exact ⟨((a,u),(b,v)), Prod.ext h₀ h₁⟩
    · rintro ⟨⟨⟨a,u⟩,⟨b,v⟩⟩,h⟩
      exact (hd₂ d).mpr ⟨a,b,congrArg Prod.fst h⟩


theorem koszulFirst_is_corner_multiplication (d : D K) (m : Pz K) :
    let u := koszulFirst K (d,m)
    (assemble K u.1.1 0 u.1.2 =
      assemble K X 0 0 * assemble K d 0 m) ∧
    (assemble K u.2.1 0 u.2.2 =
      assemble K (C X) 0 0 * assemble K d 0 m) := by
  constructor
  · rw [multiplication_coordinates]
    simp [koszulFirst, evaluateXOne, evalRingHom]
  · rw [multiplication_coordinates]
    simp [koszulFirst, evaluateXOne, evalRingHom]

theorem top_koszul_class_nonzero :
    ¬ ∃ ab, koszulSecond K ab = (1, 0) := by
  intro h
  have hz := (dual_koszul_exact K).2.2 (1, 0) |>.2 h
  change augmentationD K 1 = 0 at hz
  simp at hz

/-- Exact algebraic verification for the witness. Module dimension and the interpretation of
the cochain as Ext are proved by the projective resolutions in the manuscript. -/
theorem counterexample_certificate :
    ¬ IsNoetherianRing (counterexample K) ∧
    (∃ a b : counterexample K, a ≠ 0 ∧ b ≠ 0 ∧ a * b = 0) ∧
    (∀ a : counterexample K, (∀ b, a * b = b * a) → a * a = a → a = 0 ∨ a = 1) ∧
    Function.Surjective (augmentation K) ∧
    Function.Injective (koszulFirst K) ∧
    (∀ ab, koszulSecond K ab = 0 ↔ ∃ t, koszulFirst K t = ab) ∧
    (∀ t, augmentationD K t.1 = 0 ↔ ∃ ab, koszulSecond K ab = t) ∧
    (¬ ∃ ab, koszulSecond K ab = (1, 0)) :=
  ⟨not_left_noetherian K, zero_divisors K, central_idempotent K, augmentation_surjective K,
    (dual_koszul_exact K).1, (dual_koszul_exact K).2.1, (dual_koszul_exact K).2.2,
    top_koszul_class_nonzero K⟩

end SASCounterexample
