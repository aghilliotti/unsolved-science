import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic

open Function Cardinal

namespace ArtinDefect

noncomputable section

variable {k : Type} [Field k]

/-- A tuple with more coordinates than polynomial parameters satisfies a
nonzero polynomial relation. -/
theorem polynomial_relation {σ : Type} [Fintype σ] {p : ℕ} (h : Fintype.card σ < p)
    (g : Fin p → MvPolynomial σ k) :
    ∃ Q : MvPolynomial (Fin p) k, Q ≠ 0 ∧ MvPolynomial.aeval g Q = 0 := by
  by_contra! hc
  have hI : AlgebraicIndependent k g := by
    rw [algebraicIndependent_iff]
    intro P hP
    by_contra hp
    exact hc P hp hP
  have hc := hI.cardinalMk_le_trdeg
  rw [Cardinal.mk_fin, MvPolynomial.trdeg_of_isDomain, Cardinal.lift_id, Cardinal.mk_fintype] at hc
  exact (not_le_of_gt h) (by exact_mod_cast hc)

/-- Polynomial relations on a generic fiber survive any specialization of a
torsion-free coordinate ring. -/
theorem no_specialization_from_fewer {σ : Type} [Fintype σ] {p : ℕ}
    (hm : Fintype.card σ < p)
    {A K L : Type} [CommRing A] [Field K] [Field L]
    [Algebra k A] [Algebra k K] [Algebra k L]
    (i : A →ₐ[k] K) (hi : Injective i) (res : A →ₐ[k] L)
    (a : Fin p → A) (hgeneric : AlgebraicIndependent k (res ∘ a))
    (coord : Fin p → MvPolynomial σ k)
    (v : σ → K) (hcoord : ∀ j, i (a j) = MvPolynomial.aeval v (coord j)) :
    False := by
  obtain ⟨P, hP, hPcoord⟩ := polynomial_relation hm coord
  have hPa : MvPolynomial.aeval a P = 0 := by
    apply hi
    rw [map_zero, MvPolynomial.comp_aeval_apply]
    simp_rw [hcoord]
    rw [← MvPolynomial.comp_aeval_apply, hPcoord, map_zero]
  apply hP
  apply (algebraicIndependent_iff.mp hgeneric)
  change MvPolynomial.aeval (fun j => res (a j)) P = 0
  rw [← MvPolynomial.comp_aeval_apply, hPa, map_zero]

/-- The polynomial evaluation matrix of monomials on the reduced generic fiber. -/
def monomials {E N M R : Type} [Fintype N] [CommRing R]
    (X : Matrix E N R) (b : M → N → ℕ) : Matrix E M R :=
  Matrix.of fun x j => ∏ i, X x i ^ b j i


/-- The nonpivot columns of this normalized quotient map land in its last
block, the quadratic part of the target algebra. -/
def quotientMatrix {L T F R : Type} [DecidableEq L] [DecidableEq T] [CommRing R]
    (Z : Matrix T F R) : Matrix (L ⊕ T) ((L ⊕ T) ⊕ F) R :=
  Matrix.of fun i j => j.elim (fun c => if i = c then 1 else 0)
    (fun c => i.elim (fun _ => 0) (fun r => Z r c))

def adjInv {J R : Type} [Fintype J] [DecidableEq J] [CommRing R]
    (u : R) (V : Matrix J J R) : Matrix J J R :=
  u • V.adjugate

theorem adjInv_mul {J R : Type} [Fintype J] [DecidableEq J] [CommRing R]
    {u : R} {V : Matrix J J R} (hu : u * V.det = 1) :
    adjInv u V * V = 1 := by
  rw [adjInv, Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, hu, one_smul]

def chart {L T F N M R : Type} [Fintype L] [Fintype T] [Fintype F] [Fintype N]
    [DecidableEq L] [DecidableEq T] [DecidableEq F] [CommRing R]
    (X : Matrix ((L ⊕ T) ⊕ F) N R) (Z : Matrix T F R) (u : R)
    (β : (L ⊕ T) ⊕ F → N → ℕ) (b : M → N → ℕ) : Matrix (L ⊕ T) M R :=
  quotientMatrix Z * (adjInv u (monomials X β) * monomials X b)

section Naturality

variable {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)

@[simp]
theorem map_monomials {E N M : Type} [Fintype N]
    (X : Matrix E N R) (b : M → N → ℕ) :
    (monomials X b).map f = monomials (X.map f) b := by
  ext x j
  simp [monomials, map_prod]

@[simp]
theorem map_quotientMatrix {L T F : Type} [DecidableEq L] [DecidableEq T]
    (Z : Matrix T F R) :
    (quotientMatrix (L := L) Z).map f = quotientMatrix (Z.map f) := by
  ext i j
  cases j with
  | inl j => by_cases e : i = j <;> simp [quotientMatrix, e]
  | inr j => cases i <;> simp [quotientMatrix]

@[simp]
theorem map_adjInv {J : Type} [Fintype J] [DecidableEq J]
    (u : R) (V : Matrix J J R) :
    (adjInv u V).map f = adjInv (f u) (V.map f) := by
  unfold adjInv
  have h := f.map_adjugate V
  ext i j
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul]
  exact congrArg (fun x => f u * x i j) h

@[simp]
theorem map_chart {L T F N M : Type} [Fintype L] [Fintype T] [Fintype F] [Fintype N]
    [DecidableEq L] [DecidableEq T] [DecidableEq F]
    (X : Matrix ((L ⊕ T) ⊕ F) N R) (Z : Matrix T F R) (u : R)
    (β : (L ⊕ T) ⊕ F → N → ℕ) (b : M → N → ℕ) :
    (chart X Z u β b).map f = chart (X.map f) (Z.map f) (f u) β b := by
  simp only [chart, Matrix.map_mul, map_adjInv, map_quotientMatrix, map_monomials]

end Naturality

/-- Formal parameter obstruction with the polynomial Cramer formula.
The final input scalar represents the reciprocal determinant. -/
theorem no_chart_specialization {n r f p : ℕ}
    (hparam : (n+1+r+f)*n + r*f + 1 < p)
    {A K L : Type} [CommRing A] [Field K] [Field L]
    [Algebra k A] [Algebra k K] [Algebra k L]
    (i : A →ₐ[k] K) (hi : Injective i) (res : A →ₐ[k] L)
    (a : Fin p → A) (hgeneric : AlgebraicIndependent k (res ∘ a))
    (X : Matrix ((Fin (n+1) ⊕ Fin r) ⊕ Fin f) (Fin n) K)
    (Z : Matrix (Fin r) (Fin f) K) (u : K)
    (β : (Fin (n+1) ⊕ Fin r) ⊕ Fin f → Fin n → ℕ) (b : Fin p → Fin n → ℕ)
    (rows : Fin p → Fin r)
    (hchart : ∀ j, i (a j) = chart X Z u β b (.inr (rows j)) j) :
    False := by
  let σ := (((Fin (n+1) ⊕ Fin r) ⊕ Fin f) × Fin n) ⊕ ((Fin r × Fin f) ⊕ Unit)
  let Xp : Matrix ((Fin (n+1) ⊕ Fin r) ⊕ Fin f) (Fin n) (MvPolynomial σ k) :=
    Matrix.of fun x y => MvPolynomial.X (.inl (x,y))
  let Zp : Matrix (Fin r) (Fin f) (MvPolynomial σ k) :=
    Matrix.of fun x y => MvPolynomial.X (.inr (.inl (x,y)))
  let t : MvPolynomial σ k := MvPolynomial.X (.inr (.inr ()))
  let z : σ → K := Sum.elim (fun x => X x.1 x.2)
    (Sum.elim (fun x => Z x.1 x.2) (fun _ => u))
  let val : MvPolynomial σ k →+* K := (MvPolynomial.aeval z).toRingHom
  have hX : Xp.map val = X := by ext; simp [Xp, val, z]
  have hZ : Zp.map val = Z := by ext; simp [Zp, val, z]
  have hu : val t = u := by simp [val, t, z]
  apply no_specialization_from_fewer (by simpa [σ, Nat.add_assoc] using hparam) i hi res a hgeneric
    (fun j => chart Xp Zp t β b (.inr (rows j)) j) z
  intro j
  have h := congrArg (fun M : Matrix (Fin (n+1) ⊕ Fin r) (Fin p) K => M (.inr (rows j)) j)
    (map_chart val Xp Zp t β b)
  rw [hX, hZ, hu] at h
  exact (hchart j).trans h.symm

/-- Cramer's formula follows from the monomial evaluation system and the
normalized quotient coordinates. -/
theorem chart_of_equations {L T F N M K : Type}
    [Fintype L] [Fintype T] [Fintype F] [Fintype N]
    [DecidableEq L] [DecidableEq T] [DecidableEq F] [Field K]
    (X : Matrix ((L ⊕ T) ⊕ F) N K) (Z : Matrix T F K)
    (β : (L ⊕ T) ⊕ F → N → ℕ) (b : M → N → ℕ)
    (B : Matrix ((L ⊕ T) ⊕ F) M K) (Y : Matrix (L ⊕ T) M K)
    (hβ : (monomials X β).det ≠ 0)
    (hB : monomials X β * B = monomials X b)
    (hY : Y = quotientMatrix Z * B) :
    chart X Z (monomials X β).det⁻¹ β b = Y := by
  have hV := adjInv_mul (inv_mul_cancel₀ hβ)
  have hcalc : adjInv (monomials X β).det⁻¹ (monomials X β) * monomials X b = B := by
    rw [← hB, ← Matrix.mul_assoc, hV, Matrix.one_mul]
  rw [chart, hcalc, ← hY]

/-- Algebraic obstruction for the generic lift of a local scheme whose
nonpivot images are in its quadratic part. -/
theorem no_generic_lift {n r f p : ℕ}
    (hparam : (n+1+r+f)*n + r*f + 1 < p)
    {A K L : Type} [CommRing A] [Field K] [Field L]
    [Algebra k A] [Algebra k K] [Algebra k L]
    (i : A →ₐ[k] K) (hi : Injective i) (res : A →ₐ[k] L)
    (X : Matrix ((Fin (n+1) ⊕ Fin r) ⊕ Fin f) (Fin n) K)
    (Z : Matrix (Fin r) (Fin f) K)
    (β : (Fin (n+1) ⊕ Fin r) ⊕ Fin f → Fin n → ℕ) (b : Fin p → Fin n → ℕ)
    (rows : Fin p → Fin r) (Y : Matrix (Fin (n+1) ⊕ Fin r) (Fin p) A)
    (B : Matrix ((Fin (n+1) ⊕ Fin r) ⊕ Fin f) (Fin p) K)
    (hβ : (monomials X β).det ≠ 0) (hB : monomials X β * B = monomials X b)
    (hY : Y.map i = quotientMatrix Z * B)
    (hg : AlgebraicIndependent k (fun j => res (Y (.inr (rows j)) j))) :
    False := by
  apply no_chart_specialization hparam i hi res (fun j => Y (.inr (rows j)) j) hg X Z
    (monomials X β).det⁻¹ β b rows
  intro j
  rw [chart_of_equations X Z β b B (Y.map i) hβ hB hY]
  rfl

/-- The generic coefficients are genuine elements in an algebraically closed
characteristic-zero field and satisfy no nonzero rational polynomial relation. -/
abbrev CoefficientField (p : ℕ) :=
  AlgebraicClosure (FractionRing (MvPolynomial (Fin p) ℚ))

def independentCoefficients (p : ℕ) (j : Fin p) : CoefficientField p :=
  algebraMap (MvPolynomial (Fin p) ℚ) (CoefficientField p) (MvPolynomial.X j)

theorem independentCoefficients_isIndependent (p : ℕ) :
    AlgebraicIndependent ℚ (independentCoefficients p) := by
  let f := IsScalarTower.toAlgHom ℚ (MvPolynomial (Fin p) ℚ) (CoefficientField p)
  apply (MvPolynomial.algebraicIndependent_X (Fin p) ℚ).map' (f := f)
  intro x y h
  change algebraMap (MvPolynomial (Fin p) ℚ) (CoefficientField p) x =
    algebraMap (MvPolynomial (Fin p) ℚ) (CoefficientField p) y at h
  rw [IsScalarTower.algebraMap_apply (MvPolynomial (Fin p) ℚ)
    (FractionRing (MvPolynomial (Fin p) ℚ)) (CoefficientField p)] at h
  exact (IsFractionRing.injective _ _) ((algebraMap (FractionRing _) (CoefficientField p)).injective h)


/-- The explicit degree-25 fixture has 999 independent coefficients.  A
smoothable cover of degree at most 50 would have at most 976 parameters. -/
theorem degree25_obstruction {f : ℕ} (hf : f ≤ 25)
    {A K : Type} [CommRing A] [Field K] [Algebra ℚ A] [Algebra ℚ K]
    (i : A →ₐ[ℚ] K) (hi : Injective i) (res : A →ₐ[ℚ] CoefficientField 999)
    (X : Matrix ((Fin 16 ⊕ Fin 9) ⊕ Fin f) (Fin 15) K)
    (Z : Matrix (Fin 9) (Fin f) K)
    (β : (Fin 16 ⊕ Fin 9) ⊕ Fin f → Fin 15 → ℕ) (b : Fin 999 → Fin 15 → ℕ)
    (rows : Fin 999 → Fin 9) (Y : Matrix (Fin 16 ⊕ Fin 9) (Fin 999) A)
    (B : Matrix ((Fin 16 ⊕ Fin 9) ⊕ Fin f) (Fin 999) K)
    (hβ : (monomials X β).det ≠ 0) (hB : monomials X β * B = monomials X b)
    (hY : Y.map i = quotientMatrix Z * B)
    (hg : ∀ j, res (Y (.inr (rows j)) j) = independentCoefficients 999 j) :
    False := by
  apply no_generic_lift (by omega : (15+1+9+f)*15 + 9*f + 1 < 999)
    i hi res X Z β b rows Y B hβ hB hY
  convert independentCoefficients_isIndependent 999 using 1
  exact funext hg

theorem exact_fixture_parameters :
    1 + 15 + 9 = 25 ∧ Nat.choose 16 2 = 120 ∧
      9*(120-9) = 999 ∧ 50*15 + 9*(50-25) + 1 = 976 := by
  decide

#print axioms degree25_obstruction

end

end ArtinDefect
