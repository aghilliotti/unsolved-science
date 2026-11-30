import Mathlib.Algebra.Ring.Basic
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Tactic

namespace CyclicPell

/-- Coordinates of `x + u y` in the algebra defined by `u² = D`. -/
def norm {R : Type*} [CommRing R] (D : R) (z : R × R) : R :=
  z.1^2 - D*z.2^2

def mul {R : Type*} [CommRing R] (D : R) (v w : R × R) : R × R :=
  (v.1*w.1 + D*v.2*w.2, v.1*w.2 + v.2*w.1)

def conj {R : Type*} [CommRing R] (v : R × R) : R × R := (v.1,-v.2)

theorem norm_mul {R : Type*} [CommRing R] (D : R) (v w : R × R) :
    norm D (mul D v w) = norm D v * norm D w := by
  unfold norm mul
  dsimp
  ring

theorem mul_conj {R : Type*} [CommRing R] (D : R) (v : R × R) :
    mul D v (conj v) = (norm D v, 0) := by
  ext <;> simp only [mul, conj, norm] <;> ring

theorem reduction_compatible {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (D : R) (v w : R × R) :
    (f (mul D v w).1, f (mul D v w).2) =
      mul (f D) (f v.1,f v.2) (f w.1,f w.2) := by
  simp [mul]

/-- Multiplying by a norm-one generator whose two coordinates reduce to
`(1,0)` keeps both the Pell norm and the congruence data. -/
theorem norm_one_move {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (D C : R) (w g : R × R)
    (hw : norm D w = C) (hg : norm D g = 1)
    (h0 : f g.1 = 1) (h1 : f g.2 = 0) :
    norm D (mul D w g) = C ∧
      (f (mul D w g).1, f (mul D w g).2) = (f w.1, f w.2) := by
  constructor
  · rw [norm_mul, hw, hg, mul_one]
  · rw [reduction_compatible, h0, h1]
    simp [mul]

theorem split_zero {K : Type*} [Field K] (s x y : K) :
    x^2 - s^2*y^2 = 0 ↔ x = s*y ∨ x = -s*y := by
  have h : x^2 - s^2*y^2 = (x-s*y)*(x+s*y) := by ring
  rw [h, mul_eq_zero]
  constructor
  · rintro (h | h)
    · left; linear_combination h
    · right; linear_combination h
  · rintro (rfl | rfl)
    · left; ring
    · right; ring

theorem nonsplit_zero {K : Type*} [Field K] (D x y : K)
    (hD : ∀ s : K, s^2 ≠ D) : x^2 - D*y^2 = 0 ↔ x = 0 ∧ y = 0 := by
  constructor
  · intro h
    by_cases hy : y = 0
    · subst y
      simp at h
      exact ⟨h, rfl⟩
    · exfalso
      apply hD (x/y)
      rw [div_pow, div_eq_iff (pow_ne_zero _ hy)]
      linear_combination h
  · rintro ⟨rfl, rfl⟩
    simp

/-- Local solution families lift exactly when both coefficient tuples belong
 to the original ring. The concrete cyclic membership test is its inverse
 Fourier integrality condition. -/
theorem assemble_families {R I : Type*} [CommRing R] {K : I → Type*}
    [∀ i, CommRing (K i)] (evaluation : R →+* ∀ i, K i)
    (injective : Function.Injective evaluation) (D C : R)
    (Family : I → Type*) (decode : ∀ i, Family i → K i × K i)
    (complete : ∀ i (x y : K i),
      norm (evaluation D i) (x,y) = evaluation C i ↔ ∃ f, decode i f = (x,y))
    (integral : (∀ i, K i) → Prop)
    (image : ∀ t, (∃ x, evaluation x = t) ↔ integral t) :
    (∃ x y : R, norm D (x,y) = C) ↔
      ∃ options : ∀ i, Family i,
        integral (fun i => (decode i (options i)).1) ∧
        integral (fun i => (decode i (options i)).2) := by
  classical
  constructor
  · rintro ⟨x,y,h⟩
    have he (i : I) : norm (evaluation D i) (evaluation x i,evaluation y i) = evaluation C i := by
      have eqn := congrArg (fun z => evaluation z i) h
      simp only [norm, map_sub, map_mul, map_pow, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply] at eqn ⊢
      exact eqn
    choose choices hc using fun i => (complete i (evaluation x i) (evaluation y i)).mp (he i)
    refine ⟨choices,(image _).mp ⟨x,?_⟩,(image _).mp ⟨y,?_⟩⟩
    · funext i
      rw [hc i]
    · funext i
      rw [hc i]
  · rintro ⟨choices,hx,hy⟩
    obtain ⟨x,ex⟩ := (image _).mpr hx
    obtain ⟨y,ey⟩ := (image _).mpr hy
    refine ⟨x,y,injective ?_⟩
    funext i
    have ep : decode i (choices i) = (evaluation x i,evaluation y i) := by
      rw [congrFun ex i,congrFun ey i]
    have eqn := (complete i (evaluation x i) (evaluation y i)).mpr ⟨choices i,ep⟩
    simp only [norm, map_sub, map_mul, map_pow, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply] at eqn ⊢
    exact eqn

/-- Reduction by integer powers of a full-rank unit basis sends every log
 vector into one bounded fundamental cell. This version uses an arbitrary
 linear coordinate chart for the homogeneous log solution space. -/
theorem fundamental_cell {E : Type*} [AddCommGroup E] [Module ℝ E] {r : ℕ}
    (coordinates : E ≃ₗ[ℝ] (Fin r → ℝ)) (w center : E) :
    ∃ powers : Fin r → ℤ,
      ∀ j, 0 ≤ coordinates
                (w - center - coordinates.symm (fun i => (powers i : ℝ))) j ∧
            coordinates
                (w - center - coordinates.symm (fun i => (powers i : ℝ))) j < 1 := by
  let loc := coordinates (w-center)
  refine ⟨fun i => ⌊loc i⌋, ?_⟩
  intro j
  rw [map_sub, coordinates.apply_symm_apply]
  change 0 ≤ loc j - (⌊loc j⌋ : ℝ) ∧ loc j - (⌊loc j⌋ : ℝ) < 1
  exact ⟨sub_nonneg.mpr (Int.floor_le _), by linarith [Int.lt_floor_add_one (loc j)]⟩

/-- The extra scalar coordinate in the printed ring adjoins a second identity
 to the cyclic-indeterminacy algebra. The change of coordinates gives a product. -/
def sourceMul {R B : Type*} [CommRing R] [CommRing B] (s : R →+* B)
    (x y : R × B) : R × B :=
  (x.1*y.1, s x.1*y.2+s y.1*x.2+x.2*y.2)

def sourceSplit {R B : Type*} [CommRing R] [CommRing B] (s : R →+* B) :
    R × B ≃ R × B where
  toFun x := (x.1,s x.1+x.2)
  invFun x := (x.1,x.2-s x.1)
  left_inv x := by ext <;> dsimp; ring
  right_inv x := by ext <;> dsimp; ring

theorem sourceSplit_mul {R B : Type*} [CommRing R] [CommRing B] (s : R →+* B)
    (x y : R × B) : sourceSplit s (sourceMul s x y) = sourceSplit s x * sourceSplit s y := by
  ext <;> simp only [sourceSplit,sourceMul,Equiv.coe_fn_mk,Prod.fst_mul,Prod.snd_mul,map_mul]; ring

theorem cyclic_indeterminacy_mul {R : Type*} [CommRing R] (n : ℕ)
    (i j : ZMod n) (a b : R) :
    AddMonoidAlgebra.single i a * AddMonoidAlgebra.single j b =
      AddMonoidAlgebra.single (i+j) (a*b) := AddMonoidAlgebra.single_mul_single i j a b

/-- The cyclic evaluation map in order two. The first coordinate of the
source ring is independent of this cyclic factor. -/
def evalTwo (a b : ℤ) : ℤ × ℤ := (a+b, a-b)

def cyclicMulTwo (x y : ℤ × ℤ) : ℤ × ℤ :=
  (x.1*y.1+x.2*y.2,x.1*y.2+x.2*y.1)

theorem evalTwo_mul (x y : ℤ × ℤ) :
    evalTwo (cyclicMulTwo x y).1 (cyclicMulTwo x y).2 =
      ((evalTwo x.1 x.2).1*(evalTwo y.1 y.2).1,
       (evalTwo x.1 x.2).2*(evalTwo y.1 y.2).2) := by
  ext <;> simp only [evalTwo,cyclicMulTwo] <;> ring

/-- Printed coordinates `(scalar, I₁, I₂)`, with `I₂` the cyclic identity. -/
def sourceMulTwo (x y : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (x.1*y.1, x.1*y.2.1+x.2.1*y.1+x.2.1*y.2.2+x.2.2*y.2.1,
   x.1*y.2.2+x.2.2*y.1+x.2.1*y.2.1+x.2.2*y.2.2)

def sourceEvalTwo (x : ℤ × ℤ × ℤ) : ℤ × ℤ := evalTwo (x.1+x.2.2) x.2.1

theorem sourceEvalTwo_mul (x y : ℤ × ℤ × ℤ) :
    sourceEvalTwo (sourceMulTwo x y) =
      ((sourceEvalTwo x).1*(sourceEvalTwo y).1,(sourceEvalTwo x).2*(sourceEvalTwo y).2) := by
  ext <;> simp only [evalTwo,sourceMulTwo,sourceEvalTwo] <;> ring

theorem sourceEvalTwo_sub (x y : ℤ × ℤ × ℤ) :
    sourceEvalTwo (x-y) = sourceEvalTwo x-sourceEvalTwo y := by
  ext <;> simp only [evalTwo,sourceEvalTwo,Prod.fst_sub,Prod.snd_sub] <;> ring

theorem evalTwo_image (p q : ℤ) :
    (∃ a b : ℤ, evalTwo a b = (p,q)) ↔ p % 2 = q % 2 := by
  constructor
  · rintro ⟨a,b,h⟩
    have hp := congrArg Prod.fst h
    have hq := congrArg Prod.snd h
    simp only [evalTwo] at hp hq
    omega
  · intro h
    refine ⟨(p+q)/2,(p-q)/2,?_⟩
    ext <;> dsimp [evalTwo] <;> omega

theorem no_compatible_local_solutions :
    ¬ ∃ a b c d : ℤ,
      (evalTwo a b).1^2 - (evalTwo c d).1^2 = 1 ∧
      (evalTwo a b).2^2 - 5*(evalTwo c d).2^2 = -5 := by
  rintro ⟨a,b,c,d,h₁,h₂⟩
  let a' : ZMod 4 := a
  let b' : ZMod 4 := b
  let c' : ZMod 4 := c
  let d' : ZMod 4 := d
  have h₁' : (a'+b')^2 - (c'+d')^2 = 1 := by
    dsimp [a',b',c',d']
    change (a+b)^2-(c+d)^2=1 at h₁
    exact_mod_cast (congrArg (fun x : ℤ => (x : ZMod 4)) h₁)
  have h₂' : (a'-b')^2 - 5*(c'-d')^2 = -5 := by
    dsimp [a',b',c',d']
    change (a-b)^2-5*(c-d)^2=(-5) at h₂
    exact_mod_cast (congrArg (fun x : ℤ => (x : ZMod 4)) h₂)
  have impossible : ∀ w x y z : ZMod 4,
      (w+x)^2 - (y+z)^2 = 1 → (w-x)^2 - 5*(y-z)^2 ≠ -5 := by decide
  exact impossible a' b' c' d' h₁' h₂'

/-- Both field-coordinate equations are individually solvable, whereas the
printed cyclic-integral equation admits no simultaneous reconstruction. -/
theorem order_two_conductor_obstruction :
    (∃ x y : ℤ, x^2-y^2=1) ∧
    (∃ x y : ℤ, x^2-5*y^2 = -5) ∧
    (∃ a b : ℤ, evalTwo a b = (1,5)) ∧
    (∃ a b : ℤ, evalTwo a b = (1,-5)) ∧
    ¬ ∃ a b c d : ℤ,
      (evalTwo a b).1^2 - (evalTwo c d).1^2 = 1 ∧
      (evalTwo a b).2^2 - 5*(evalTwo c d).2^2 = -5 := by
  exact ⟨⟨1,0,by norm_num⟩, ⟨0,1,by norm_num⟩,
    ⟨3,-2,by norm_num [evalTwo]⟩, ⟨-2,3,by norm_num [evalTwo]⟩,
    no_compatible_local_solutions⟩

theorem no_order_two_pell_in_printed_ring :
    ¬ ∃ x y : ℤ × ℤ × ℤ,
      sourceMulTwo x x-sourceMulTwo (1,-2,2) (sourceMulTwo y y) = (1,3,-3) := by
  rintro ⟨⟨a,b,c⟩,⟨d,e,f⟩,h⟩
  have h' := congrArg sourceEvalTwo h
  rw [sourceEvalTwo_sub,sourceEvalTwo_mul,sourceEvalTwo_mul,sourceEvalTwo_mul] at h'
  have h₁ := congrArg Prod.fst h'
  have h₂ := congrArg Prod.snd h'
  simp only [Prod.fst_sub,Prod.snd_sub] at h₁ h₂
  have h₃ : (evalTwo (a+c) b).1^2-(evalTwo (d+f) e).1^2=1 := by
    simp [sourceEvalTwo, evalTwo, pow_two] at h₁ ⊢
    linarith
  have h₄ : (evalTwo (a+c) b).2^2-5*(evalTwo (d+f) e).2^2 = -5 := by
    simp [sourceEvalTwo, evalTwo, pow_two] at h₂ ⊢
    linarith
  exact no_compatible_local_solutions ⟨a+c,b,d+f,e,h₃,h₄⟩


private theorem cast_dvd_iff {n : ℕ} (hn : n ≠ 0) (k : ℤ) :
    ((n : ℤ) ∣ k) ↔ ∃ q : ℤ, ((n : ℂ)⁻¹ * (k : ℂ)) = (q : ℂ) := by
  have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  constructor
  · rintro ⟨q,rfl⟩
    refine ⟨q,?_⟩
    push_cast
    rw [← mul_assoc, inv_mul_cancel₀ hnc, one_mul]
  · rintro ⟨q,hq⟩
    refine ⟨q,?_⟩
    apply Int.cast_injective (α := ℂ)
    push_cast
    calc
      (k : ℂ) = (n : ℂ) * ((n : ℂ)⁻¹ * (k : ℂ)) := by
        rw [← mul_assoc, mul_inv_cancel₀ hnc, one_mul]
      _ = _ := by rw [hq]

/-- The Fourier image of integral cyclic coefficients is characterized by
the modulus on every scaled inverse coefficient. -/
theorem fourier_integral_image {n : ℕ} [NeZero n] (b : ZMod n → ℂ)
    (numerator : ZMod n → ℤ)
    (hnumerator : ∀ j, ZMod.dft b (-j) = (numerator j : ℂ)) :
    (∃ c : ZMod n → ℤ, ZMod.dft (fun j ↦ (c j : ℂ)) = b) ↔
      ∀ j, (n : ℤ) ∣ numerator j := by
  constructor
  · rintro ⟨c,hc⟩ j
    refine (cast_dvd_iff (NeZero.ne n) _).mpr ⟨c j,?_⟩
    have hd := congrFun (ZMod.dft.symm_apply_apply (fun i ↦ (c i : ℂ))) j
    rw [hc, ZMod.invDFT_apply', smul_eq_mul, hnumerator] at hd
    exact hd
  · intro h
    choose c hc using fun j ↦ (cast_dvd_iff (NeZero.ne n) _).mp (h j)
    refine ⟨c,?_⟩
    apply ZMod.dft.symm.injective
    rw [ZMod.dft.symm_apply_apply]
    ext j
    rw [ZMod.invDFT_apply', smul_eq_mul, hnumerator]
    exact (hc j).symm

theorem divisibility_congr {I : Type*} {n : ℕ} (a b : I → ℤ)
    (h : ∀ j, (n : ℤ) ∣ a j - b j) :
    (∀ j, (n : ℤ) ∣ a j) ↔ (∀ j, (n : ℤ) ∣ b j) := by
  constructor
  · intro ha j
    simpa only [sub_sub_cancel] using dvd_sub (ha j) (h j)
  · intro hb j
    simpa only [sub_add_cancel] using dvd_add (h j) (hb j)

/-- Once integer traces are written in the integral power bases, changing
the local coordinates by multiples of the cycle size preserves membership
in the integral Fourier image. -/
theorem fourier_residue_invariant {n : ℕ} [NeZero n] {I : Type*} [Fintype I]
    (T : ZMod n → I → ℤ) (a b : I → ℤ) (A B : ZMod n → ℂ)
    (hA : ∀ j, ZMod.dft A (-j) = ((∑ i, T j i * a i : ℤ) : ℂ))
    (hB : ∀ j, ZMod.dft B (-j) = ((∑ i, T j i * b i : ℤ) : ℂ))
    (h : ∀ i, (n : ℤ) ∣ a i - b i) :
    (∃ c : ZMod n → ℤ, ZMod.dft (fun j ↦ (c j : ℂ)) = A) ↔
      ∃ c : ZMod n → ℤ, ZMod.dft (fun j ↦ (c j : ℂ)) = B := by
  rw [fourier_integral_image A (fun j ↦ ∑ i, T j i * a i) hA,
    fourier_integral_image B (fun j ↦ ∑ i, T j i * b i) hB]
  apply divisibility_congr
  intro j
  rw [← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro i _
  rw [← mul_sub]
  exact dvd_mul_of_dvd_right (h i) _

noncomputable def cyclicChar {n : ℕ} [NeZero n] (k : ZMod n) : AddChar (ZMod n) ℂ where
  toFun j := ZMod.stdAddChar (-(j*k))
  map_zero_eq_one' := by simp
  map_add_eq_mul' i j := by rw [add_mul, neg_add, AddChar.map_add_eq_mul]

noncomputable def cyclicEvaluation {n : ℕ} [NeZero n] :
    AddMonoidAlgebra ℤ (ZMod n) →+* (ZMod n → ℂ) :=
  RingHom.pi fun k ↦ (AddMonoidAlgebra.lift ℤ ℂ (ZMod n) (cyclicChar k).toMonoidHom).toRingHom

theorem cyclicEvaluation_eq_dft {n : ℕ} [NeZero n] (x : AddMonoidAlgebra ℤ (ZMod n)) :
    cyclicEvaluation x = ZMod.dft (fun i ↦ (x.coeff i : ℂ)) := by
  ext k
  rw [ZMod.dft_apply]
  change (AddMonoidAlgebra.lift ℤ ℂ (ZMod n) (cyclicChar k).toMonoidHom) x = _
  rw [AddMonoidAlgebra.lift_apply', Finsupp.sum_fintype]
  · apply Finset.sum_congr rfl
    intro j _
    simp [cyclicChar, smul_eq_mul, mul_comm]
  · simp

theorem cyclicEvaluation_injective {n : ℕ} [NeZero n] :
    Function.Injective (cyclicEvaluation (n := n)) := by
  intro x y h
  rw [cyclicEvaluation_eq_dft, cyclicEvaluation_eq_dft] at h
  have hc := ZMod.dft.injective h
  apply AddMonoidAlgebra.coeff_injective
  ext j
  exact Int.cast_injective (congrFun hc j)

/-- Finite lists of local representatives suffice for the global decision
when all members of each local family have its representative's residue. -/
theorem finite_residue_patterns {I : Type*} [Fintype I] [DecidableEq I] {X V : I → Type*}
    (residue : ∀ i, X i → V i) (allowed : (∀ i, V i) → Prop)
    (solution : ∀ i, X i → Prop)
    (Param : I → Type*) [∀ i, Fintype (Param i)]
    (family : ∀ i, Param i → X i → Prop)
    (base : ∀ i, Param i → X i)
    [DecidablePred (fun p : (∀ i, Param i) ↦ allowed (fun i ↦ residue i (base i (p i))))]
    (baseMem : ∀ i p, family i p (base i p))
    (cover : ∀ i x, solution i x ↔ ∃ p, family i p x)
    (stable : ∀ i p x, family i p x → residue i x = residue i (base i p)) :
    (∃ x : ∀ i, X i, (∀ i, solution i (x i)) ∧ allowed (fun i ↦ residue i (x i))) ↔
      (Finset.univ.filter
        (fun p : (∀ i, Param i) ↦ allowed (fun i ↦ residue i (base i (p i))))).Nonempty := by
  rw [Finset.nonempty_def]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨x,hs,ha⟩
    choose p hp using fun i ↦ (cover i (x i)).mp (hs i)
    have eqn : (fun i ↦ residue i (x i)) = fun i ↦ residue i (base i (p i)) :=
      funext fun i ↦ stable i (p i) (x i) (hp i)
    exact ⟨p,eqn ▸ ha⟩
  · rintro ⟨p,ha⟩
    exact ⟨fun i ↦ base i (p i), fun i ↦ (cover i _).mpr ⟨p i,baseMem i (p i)⟩,ha⟩

/-- Exact integral image of the cyclic group ring under character evaluation,
assuming the inverse Fourier numerators have been computed as integers. -/
theorem cyclicEvaluation_range {n : ℕ} [NeZero n] (b : ZMod n → ℂ)
    (numerator : ZMod n → ℤ)
    (hnumerator : ∀ j, ZMod.dft b (-j) = (numerator j : ℂ)) :
    (∃ x : AddMonoidAlgebra ℤ (ZMod n), cyclicEvaluation x = b) ↔
      ∀ j, (n : ℤ) ∣ numerator j := by
  rw [← fourier_integral_image b numerator hnumerator]
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨x.coeff, (cyclicEvaluation_eq_dft x).symm.trans hx⟩
  · rintro ⟨c,hc⟩
    let x := AddMonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm c)
    have hg : (fun j ↦ x.coeff j) = c := by
      change Finsupp.equivFunOnFinite (Finsupp.equivFunOnFinite.symm c) = c
      exact Equiv.apply_symm_apply _ _
    have hg' : (fun j ↦ (x.coeff j : ℂ)) = fun j ↦ (c j : ℂ) :=
      congrArg (fun f : ZMod n → ℤ ↦ fun j ↦ (f j : ℂ)) hg
    exact ⟨x, by rw [cyclicEvaluation_eq_dft, hg', hc]⟩

end CyclicPell
