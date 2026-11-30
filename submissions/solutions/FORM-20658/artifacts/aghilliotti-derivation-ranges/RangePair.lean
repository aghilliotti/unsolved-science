import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Tactic

noncomputable section

open scoped InnerProductSpace

namespace GeneralizedFinite

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

abbrev H (E : Type*) := WithLp 2 (E × E)
abbrev Op (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] := E →L[ℂ] E

def block (p q r s : Op E) : Op (H E) :=
  let f := WithLp.prodContinuousLinearEquiv 2 ℂ E E
  f.symm.toContinuousLinearMap.comp
    (((p.comp (ContinuousLinearMap.fst ℂ E E) +
        q.comp (ContinuousLinearMap.snd ℂ E E)).prod
      (r.comp (ContinuousLinearMap.fst ℂ E E) +
        s.comp (ContinuousLinearMap.snd ℂ E E))).comp f.toContinuousLinearMap)

@[simp] theorem block_apply (p q r s : Op E) (x : H E) :
    block p q r s x = WithLp.toLp 2 (p x.fst + q x.snd, r x.fst + s x.snd) := rfl

def raiseOp : Op (H E) := block (0 : Op E) 1 0 0
def lowerOp : Op (H E) := block (0 : Op E) 0 1 0

@[simp] theorem raise_apply (x : H E) :
    raiseOp x = WithLp.toLp 2 (x.snd, (0 : E)) := by simp [raiseOp]

@[simp] theorem lower_apply (x : H E) :
    lowerOp x = WithLp.toLp 2 ((0 : E), x.fst) := by simp [lowerOp]

theorem raise_adjoint [CompleteSpace E] : ContinuousLinearMap.adjoint (raiseOp : Op (H E)) = lowerOp := by
  symm
  refine (ContinuousLinearMap.eq_adjoint_iff _ _).2 fun x y => ?_
  simp [WithLp.prod_inner_apply]

private def eLeft : E →L[ℂ] H E :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ E E).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℂ E E)

private def eRight : E →L[ℂ] H E :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ E E).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℂ E E)

@[simp] private theorem left_apply (x : E) :
    eLeft x = WithLp.toLp 2 (x, (0 : E)) := rfl
@[simp] private theorem right_apply (x : E) :
    eRight x = WithLp.toLp 2 ((0 : E), x) := rfl

def b00 (t : Op (H E)) : Op E := (WithLp.fstL 2 ℂ E E).comp (t.comp eLeft)
def b01 (t : Op (H E)) : Op E := (WithLp.fstL 2 ℂ E E).comp (t.comp eRight)
def b10 (t : Op (H E)) : Op E := (WithLp.sndL 2 ℂ E E).comp (t.comp eLeft)
def b11 (t : Op (H E)) : Op E := (WithLp.sndL 2 ℂ E E).comp (t.comp eRight)

theorem block_reconstruct (t : Op (H E)) : block (b00 t) (b01 t) (b10 t) (b11 t) = t := by
  ext x
  have hx : eLeft x.fst + eRight x.snd = x := by
    apply (WithLp.prodContinuousLinearEquiv 2 ℂ E E).injective
    simp
    rfl
  apply (WithLp.prodContinuousLinearEquiv 2 ℂ E E).injective
  change ((t (eLeft x.fst)).fst + (t (eRight x.snd)).fst,
    (t (eLeft x.fst)).snd + (t (eRight x.snd)).snd) = (t x).ofLp
  conv_rhs => rw [← hx]
  rw [map_add]
  rfl

def delta (a b x : Op (H E)) : Op (H E) := a * x - x * b

theorem delta_raise_block (c : ℂ) (p q r s : Op E) :
    delta raiseOp (c • raiseOp) (block p q r s) =
      block r (s - c • p) 0 (-c • r) := by
  ext x
  apply (WithLp.prodContinuousLinearEquiv 2 ℂ E E).injective
  simp [delta, sub_eq_add_neg, add_comm, add_assoc]

theorem delta_lower_block (c : ℂ) (p q r s : Op E) :
    delta lowerOp (c • lowerOp) (block p q r s) =
      block (-c • q) 0 (p - c • s) q := by
  ext x
  apply (WithLp.prodContinuousLinearEquiv 2 ℂ E E).injective
  simp [delta, sub_eq_add_neg, add_left_comm, add_comm, add_assoc]

theorem add_block (a b c d p q r s : Op E) :
    block a b c d + block p q r s = block (a + p) (b + q) (c + r) (d + s) := by
  ext x
  apply (WithLp.prodContinuousLinearEquiv 2 ℂ E E).injective
  simp [add_add_add_comm]


theorem coordinate_blocks (a b c d : Op E) :
    b00 (block a b c d) = a ∧ b01 (block a b c d) = b ∧
      b10 (block a b c d) = c ∧ b11 (block a b c d) = d := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    ext x <;> simp [b00, b01, b10, b11, WithLp.fstL, WithLp.sndL]

/-- The joint range for the scalar 2 is the whole operator algebra. -/
theorem ranges_cover [CompleteSpace E] (t : Op (H E)) :
    ∃ x y : Op (H E), delta raiseOp ((2 : ℂ) • raiseOp) x +
      delta (ContinuousLinearMap.adjoint raiseOp)
        (ContinuousLinearMap.adjoint ((2 : ℂ) • raiseOp)) y = t := by
  let p := b00 t
  let q := b01 t
  let r := b10 t
  let s := b11 t
  let u : Op E := (-1 / 3 : ℂ) • (p + (2 : ℂ) • s)
  let v : Op E := (-1 / 3 : ℂ) • ((2 : ℂ) • p + s)
  refine ⟨block 0 0 u q, block r v 0 0, ?_⟩
  have hadj : ContinuousLinearMap.adjoint ((2 : ℂ) • (raiseOp : Op (H E))) =
      (2 : ℂ) • lowerOp := by
    rw [← ContinuousLinearMap.star_eq_adjoint, star_smul, ContinuousLinearMap.star_eq_adjoint,
      raise_adjoint]
    norm_num
  rw [hadj, raise_adjoint, delta_raise_block, delta_lower_block, add_block]
  simp only [smul_zero, sub_zero, add_zero, zero_add]
  have h₀ : u + -(2 : ℂ) • v = p := by
    dsimp [u,v]
    module
  have h₁ : -(2 : ℂ) • u + v = s := by
    dsimp [u,v]
    module
  rw [h₀, h₁]
  exact block_reconstruct t


private theorem left_isometry (u : E) : ‖eLeft u‖ = ‖u‖ := by
  apply sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp
  simp
private theorem right_isometry (u : E) : ‖eRight u‖ = ‖u‖ := by
  apply sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp
  simp

private theorem compress_left (x : Op (H E)) (u : E) (hu : ‖u‖ = 1) :
    ‖(x (eLeft u)).fst‖ ≤ ‖x‖ := by
  calc
    ‖(x (eLeft u)).fst‖ ≤ ‖x (eLeft u)‖ := WithLp.norm_fst_le E (x (eLeft u))
    _ ≤ ‖x‖ * ‖eLeft u‖ := x.le_opNorm _
    _ = ‖x‖ := by rw [left_isometry, hu, mul_one]

private theorem compress_right (x : Op (H E)) (u : E) (hu : ‖u‖ = 1) :
    ‖(x (eRight u)).snd‖ ≤ ‖x‖ := by
  calc
    ‖(x (eRight u)).snd‖ ≤ ‖x (eRight u)‖ := WithLp.norm_snd_le E (x (eRight u))
    _ ≤ ‖x‖ * ‖eRight u‖ := x.le_opNorm _
    _ = ‖x‖ := by rw [right_isometry, hu, mul_one]

private theorem identity_block :
    (1 : Op (H E)) = block (1 : Op E) 0 0 1 := by
  ext x
  apply (WithLp.prodContinuousLinearEquiv 2 ℂ E E).injective
  simp
  rfl

private theorem subtract_block (a b c d p q r s : Op E) :
    block a b c d - block p q r s = block (a - p) (b - q) (c - r) (d - s) := by
  ext x
  apply (WithLp.prodContinuousLinearEquiv 2 ℂ E E).injective
  simp [sub_eq_add_neg, add_add_add_comm, add_comm]

theorem distance_lower (u : E) (hu : ‖u‖ = 1) (c : ℂ) (x : Op (H E)) :
    ‖1 + c‖ / (1 + ‖c‖) ≤ ‖1 - delta raiseOp (c • raiseOp) x‖ := by
  let p := b00 x
  let q := b01 x
  let r := b10 x
  let s := b11 x
  have hx : block p q r s = x := block_reconstruct x
  let R : Op (H E) := 1 - delta raiseOp (c • raiseOp) x
  have hR : R = block (1 - r) (-(s - c • p)) 0 (1 + c • r) := by
    dsimp only [R]
    rw [identity_block, ← hx, delta_raise_block, subtract_block]
    simp [sub_eq_add_neg]
  have hl : ‖u - r u‖ ≤ ‖R‖ := by
    have hval : (R (eLeft u)).fst = u - r u := by
      rw [hR]
      simp
    exact hval ▸ compress_left R u hu
  have hr : ‖u + c • r u‖ ≤ ‖R‖ := by
    have hval : (R (eRight u)).snd = u + c • r u := by
      rw [hR]
      simp
    exact hval ▸ compress_right R u hu
  have hvec : (1 + c) • u = c • (u - r u) + (u + c • r u) := by module
  change _ ≤ ‖R‖
  apply (div_le_iff₀ (by positivity : 0 < 1 + ‖c‖)).2
  calc
    ‖1 + c‖ = ‖(1 + c) • u‖ := by rw [norm_smul, hu, mul_one]
    _ ≤ ‖c‖ * ‖u - r u‖ + ‖u + c • r u‖ := by
      rw [hvec, ← norm_smul c]
      exact norm_add_le _ _
    _ ≤ ‖c‖ * ‖R‖ + ‖R‖ := by gcongr
    _ = ‖R‖ * (1 + ‖c‖) := by ring

theorem is_generalized_finite_two (u : E) (hu : ‖u‖ = 1) (x : Op (H E)) :
    1 ≤ ‖1 - delta raiseOp ((2 : ℂ) • raiseOp) x‖ := by
  have hh := distance_lower u hu (2 : ℂ) x
  norm_num [Complex.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2),
    show (1 + (2 : ℂ)) = (3 : ℝ) by norm_num,
    Complex.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 3)] at hh
  exact hh


theorem scalar_diagonal_bound (a b : ℂ) :
    ‖block (a • (1 : Op E)) 0 0 (b • (1 : Op E))‖ ≤ max ‖a‖ ‖b‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (le_trans (norm_nonneg a) (le_max_left _ _))
  intro x
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
  simp only [block_apply, WithLp.toLp_fst, WithLp.toLp_snd,
    smul_apply, one_apply_eq_self,
    zero_apply, add_zero, zero_add, norm_smul, mul_pow]
  rw [mul_add]
  gcongr <;> first | exact le_max_left _ _ | exact le_max_right _ _

theorem scalar_witness_bound (c a : ℂ) :
    ‖1 - delta raiseOp (c • raiseOp) (block (0 : Op E) 0 (a • 1) 0)‖ ≤
      max ‖1 - a‖ ‖1 + c * a‖ := by
  rw [identity_block, delta_raise_block, subtract_block]
  have hl : (1 : Op E) - a • 1 = (1 - a) • (1 : Op E) := by
    rw [sub_smul, one_smul]
  have hr : (1 : Op E) - -c • a • 1 = (1 + c * a) • (1 : Op E) := by
    rw [add_smul, one_smul, ← mul_smul, neg_mul, neg_smul, sub_neg_eq_add]
  simp only [smul_zero, sub_self, hl, hr]
  exact scalar_diagonal_bound (1 - a) (1 + c * a)

theorem not_generalized_finite_neg_two :
    ∃ x : Op (H E), ‖1 - delta raiseOp ((-2 : ℂ) • raiseOp) x‖ ≤ 1 / 2 := by
  refine ⟨block 0 0 ((1 / 2 : ℂ) • 1) 0, ?_⟩
  have h := scalar_witness_bound (E := E) (-2 : ℂ) (1 / 2 : ℂ)
  have h₁ : (1 : ℂ) - 1 / 2 = ((1 / 2 : ℝ) : ℂ) := by norm_num
  have h₂ : (1 : ℂ) + (-2) * (1 / 2) = 0 := by norm_num
  rw [h₁, h₂, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), norm_zero,
    max_eq_left (by positivity)] at h
  exact h


/-- All complex parameters attain the lower bound. -/
theorem distance_upper (c : ℂ) :
    ∃ x : Op (H E), ‖1 - delta raiseOp (c • raiseOp) x‖ ≤ ‖1 + c‖ / (1 + ‖c‖) := by
  by_cases hc : c = 0
  · subst c
    refine ⟨block 0 0 (1 : Op E) 0, ?_⟩
    simpa using (scalar_witness_bound (E := E) 0 1)
  · have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    let t : ℝ := ‖c‖ / (1 + ‖c‖)
    let a : ℂ := 1 - (t : ℂ) * (1 + c) / c
    have ht : 0 ≤ t := by dsimp [t]; positivity
    have hdpos : 0 < 1 + ‖c‖ := by positivity
    have htl : 1 - t = 1 / (1 + ‖c‖) := by
      dsimp [t]
      field_simp
      ring
    have h₀ : ‖1 - a‖ = ‖1 + c‖ / (1 + ‖c‖) := by
      have h₀' : 1 - a = (t : ℂ) * (1 + c) / c := by simp [a]
      rw [h₀', norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht]
      dsimp [t]
      field_simp
    have h₁ : ‖1 + c * a‖ = ‖1 + c‖ / (1 + ‖c‖) := by
      have h₁' : 1 + c * a = (1 - (t : ℂ)) * (1 + c) := by
        dsimp [a]
        field_simp
        ring
      have hreal : 1 - (t : ℂ) = ((1 - t : ℝ) : ℂ) := by push_cast; ring
      rw [h₁', hreal, norm_mul, Complex.norm_real, Real.norm_eq_abs, htl,
        abs_of_nonneg (by positivity)]
      ring
    refine ⟨block 0 0 (a • (1 : Op E)) 0, ?_⟩
    simpa only [h₀, h₁, max_self] using scalar_witness_bound (E := E) c a

theorem optimum (u : E) (hu : ‖u‖ = 1) (c : ℂ) :
    IsLeast (Set.range fun x : Op (H E) => ‖1 - delta raiseOp (c • raiseOp) x‖)
      (‖1 + c‖ / (1 + ‖c‖)) := by
  obtain ⟨x,hx⟩ := distance_upper (E := E) c
  refine ⟨⟨x, le_antisymm hx (distance_lower u hu c x)⟩, ?_⟩
  rintro _ ⟨y,rfl⟩
  exact distance_lower u hu c y


theorem adjoint_smul_raise [CompleteSpace E] (c : ℂ) :
    ContinuousLinearMap.adjoint (c • (raiseOp : Op (H E))) = (star c) • lowerOp := by
  rw [← ContinuousLinearMap.star_eq_adjoint, star_smul, ContinuousLinearMap.star_eq_adjoint,
    raise_adjoint]

/-- Both adjoint-related ranges, including the singular case. -/
theorem joint_range [CompleteSpace E] (c : ℂ) (t : Op (H E)) :
    (∃ x y : Op (H E), delta raiseOp (c • raiseOp) x +
      delta (ContinuousLinearMap.adjoint raiseOp) (ContinuousLinearMap.adjoint (c • raiseOp)) y = t)
      ↔ (1 - star c * c ≠ 0 ∨ b11 t = (-c) • b00 t) := by
  let p := b00 t
  let q := b01 t
  let r := b10 t
  let s := b11 t
  constructor
  · rintro ⟨x,y,hxy⟩
    by_cases hk : 1 - star c * c = 0
    · right
      have hunit : c * star c = 1 := by
        rw [mul_comm]
        exact (sub_eq_zero.mp hk).symm
      rw [adjoint_smul_raise, raise_adjoint, ← block_reconstruct x, ← block_reconstruct y,
        delta_raise_block, delta_lower_block, add_block] at hxy
      obtain ⟨h00, _, _, h11⟩ := coordinate_blocks
        (b10 x + (-star c) • b01 y)
        (b11 x - c • b00 x + 0) (0 + (b00 y - star c • b11 y))
        ((-c) • b10 x + b01 y)
      rw [← hxy]
      rw [h00,h11]
      calc
        (-c) • b10 x + b01 y = (-c) • b10 x + (c * star c) • b01 y := by rw [hunit, one_smul]
        _ = (-c) • (b10 x + (-star c) • b01 y) := by module
    · exact Or.inl hk
  · rintro (hk | hs)
    · let d := (1 - star c * c)⁻¹
      let u := d • (p + (star c) • s)
      let v := d • (c • p + s)
      have hd : d * (1 - star c * c) = 1 := inv_mul_cancel₀ hk
      have hu : u + (-star c) • v = p := by
        calc
          u + (-star c) • v = (d * (1 - star c * c)) • p := by dsimp [u,v]; module
          _ = p := by rw [hd, one_smul]
      have hv : (-c) • u + v = s := by
        calc
          (-c) • u + v = (d * (1 - star c * c)) • s := by dsimp [u,v]; module
          _ = s := by rw [hd, one_smul]
      refine ⟨block 0 0 u q, block r v 0 0, ?_⟩
      rw [adjoint_smul_raise, raise_adjoint, delta_raise_block, delta_lower_block, add_block]
      simpa only [smul_zero, sub_zero, add_zero, zero_add, hu, hv] using block_reconstruct t
    · refine ⟨block 0 0 p q, block r 0 0 0, ?_⟩
      rw [adjoint_smul_raise, raise_adjoint, delta_raise_block, delta_lower_block, add_block]
      simp only [smul_zero, sub_zero, add_zero, zero_add]
      rw [← hs]
      exact block_reconstruct t

theorem joint_range_pivot_iff (c : ℂ) : 1 - star c * c ≠ 0 ↔ ‖c‖ ≠ 1 := by
  change 1 - (starRingEnd ℂ) c * c ≠ 0 ↔ _
  rw [Complex.conj_mul' c]
  constructor
  · intro h he
    apply h
    simp [he]
  · intro h he
    apply h
    have he' : (‖c‖ : ℂ)^2 = 1 := (sub_eq_zero.mp he).symm
    have hr : ‖c‖ ^ 2 = (1 : ℝ)^2 := by exact_mod_cast he'
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hr

def vectorFunctional (u : H E) : Op (H E) →L[ℂ] ℂ :=
  (innerSL ℂ u).comp (ContinuousLinearMap.apply ℂ (H E) u)

@[simp] theorem vectorFunctional_apply (u : H E) (x : Op (H E)) :
    vectorFunctional u x = inner ℂ u (x u) := rfl

def signedFunctional (u : E) : Op (H E) →L[ℂ] ℂ :=
  (2 : ℂ) • vectorFunctional (eLeft u) - vectorFunctional (eRight u)

theorem signedFunctional_hermitian [CompleteSpace E] (u : E) (x : Op (H E)) :
    signedFunctional u (ContinuousLinearMap.adjoint x) = star (signedFunctional u x) := by
  simp [signedFunctional, ContinuousLinearMap.adjoint_inner_right, inner_conj_symm]

theorem signedFunctional_normalized (u : E) (hu : ‖u‖ = 1) :
    signedFunctional u 1 = 1 := by
  norm_num [signedFunctional, inner_self_eq_norm_sq_to_K, hu]

theorem signedFunctional_annihilates (u : E) (x : Op (H E)) :
    signedFunctional u (delta raiseOp ((-2 : ℂ) • raiseOp) x) = 0 := by
  rw [← block_reconstruct x, delta_raise_block]
  simp [signedFunctional, WithLp.prod_inner_apply, inner_smul_right]


theorem squared_zero (c : ℂ) : (c • (raiseOp : Op (H E))) ^ 2 = 0 := by
  ext x
  simp [pow_two]

theorem question_4_2_algebra [CompleteSpace E] (u : E) (hu : ‖u‖ = 1) :
    ∃ (a b : Op (H E)) (f : Op (H E) →L[ℂ] ℂ),
      a ^ 2 = 0 ∧ b ^ 2 = 0 ∧
      f 1 = 1 ∧ (∀ x, f (ContinuousLinearMap.adjoint x) = star (f x)) ∧
      (∀ x, f (delta a b x) = 0) ∧
      (∃ x, ‖1 - delta a b x‖ ≤ 1 / 2) := by
  refine ⟨raiseOp, (-2 : ℂ) • raiseOp, signedFunctional u, ?_,
    squared_zero (-2 : ℂ), signedFunctional_normalized u hu,
    signedFunctional_hermitian u, signedFunctional_annihilates u,
    not_generalized_finite_neg_two⟩
  simpa using (squared_zero (E := E) (1 : ℂ))

theorem question_4_3 [CompleteSpace E] (u : E) (hu : ‖u‖ = 1) :
    ∃ a b : Op (H E),
      (∀ x, 1 ≤ ‖1 - delta a b x‖) ∧
      (∀ t, ∃ x y, delta a b x +
        delta (ContinuousLinearMap.adjoint a) (ContinuousLinearMap.adjoint b) y = t) :=
  ⟨raiseOp, (2 : ℂ) • raiseOp, is_generalized_finite_two u hu, ranges_cover⟩

abbrev CountableHilbert := lp (fun _ : ℕ => ℂ) 2
private def unitCoordinate : CountableHilbert := lp.single 2 0 1
private theorem unitCoordinate_norm : ‖unitCoordinate‖ = 1 := by
  rw [unitCoordinate, lp.norm_single (by norm_num)]
  simp

/-- The exact witness on the direct sum of two infinite-dimensional sequence Hilbert spaces. -/
theorem question_4_3_infinite :
    ∃ a b : Op (H CountableHilbert),
      (∀ x, 1 ≤ ‖1 - delta a b x‖) ∧
      (∀ t, ∃ x y, delta a b x +
        delta (ContinuousLinearMap.adjoint a) (ContinuousLinearMap.adjoint b) y = t) :=
  question_4_3 unitCoordinate unitCoordinate_norm


noncomputable def diagonalTest (c : ℂ) (u : E) : Op (H E) →L[ℂ] E :=
  (WithLp.sndL 2 ℂ E E).comp (ContinuousLinearMap.apply ℂ (H E) (eRight u)) +
    c • (WithLp.fstL 2 ℂ E E).comp (ContinuousLinearMap.apply ℂ (H E) (eLeft u))

theorem joint_range_not_dense [CompleteSpace E] (c : ℂ) (hc : ‖c‖ = 1) (u : E) (hu : ‖u‖ = 1) :
    ¬ Dense {t : Op (H E) | ∃ x y : Op (H E), delta raiseOp (c • raiseOp) x +
      delta (ContinuousLinearMap.adjoint raiseOp) (ContinuousLinearMap.adjoint (c • raiseOp)) y = t} := by
  let S := {t : Op (H E) | ∃ x y : Op (H E), delta raiseOp (c • raiseOp) x +
    delta (ContinuousLinearMap.adjoint raiseOp) (ContinuousLinearMap.adjoint (c • raiseOp)) y = t}
  let f := diagonalTest c u
  have hz : S ⊆ f ⁻¹' {0} := by
    intro t ht
    have hp : ¬ (1 - star c * c ≠ 0) := fun h => (joint_range_pivot_iff c).1 h hc
    have hre := ((joint_range c t).1 ht).resolve_left hp
    have h := congrArg (fun a : Op E => a u) hre
    change (t (eRight u)).snd + c • (t (eLeft u)).fst = 0
    change (t (eRight u)).snd = (-c) • (t (eLeft u)).fst at h
    rw [h, neg_smul, neg_add_cancel]
  intro hd
  have hclosed : IsClosed (f ⁻¹' ({0} : Set E)) := isClosed_singleton.preimage f.continuous
  have hfull := closure_minimal hz hclosed
  rw [hd.closure_eq] at hfull
  have ht := hfull (Set.mem_univ (block (1 : Op E) 0 0 0))
  change (block (1 : Op E) 0 0 0 (eRight u)).snd +
    c • (block (1 : Op E) 0 0 0 (eLeft u)).fst = 0 at ht
  simp at ht
  have hc₀ : c ≠ 0 := by
    intro he
    simp [he] at hc
  have hu₀ : u ≠ 0 := by
    intro he
    simp [he] at hu
  exact ht.elim hc₀ hu₀

theorem question_4_2_infinite :
    ∃ (a b : Op (H CountableHilbert)) (f : Op (H CountableHilbert) →L[ℂ] ℂ),
      a ^ 2 = 0 ∧ b ^ 2 = 0 ∧
      f 1 = 1 ∧ (∀ x, f (ContinuousLinearMap.adjoint x) = star (f x)) ∧
      (∀ x, f (delta a b x) = 0) ∧
      (∃ x, ‖1 - delta a b x‖ ≤ 1 / 2) :=
  question_4_2_algebra unitCoordinate unitCoordinate_norm


theorem countable_hilbert_infinite_dimension : ¬ Module.Finite ℂ (H CountableHilbert) := by
  intro inst
  let basis : HilbertBasis ℕ ℂ CountableHilbert := default
  have hi : Function.Injective (eLeft : CountableHilbert →L[ℂ] H CountableHilbert) := by
    intro x y h
    simpa using congrArg WithLp.fst h
  let embed : CountableHilbert →ₗ[ℂ] H CountableHilbert := eLeft.toLinearMap
  have hli := basis.orthonormal.linearIndependent.map' embed (LinearMap.ker_eq_bot.mpr hi)
  exact Module.Finite.not_linearIndependent_of_infinite _ hli

theorem question_4_3_reverse_infinite :
    ∃ a b : Op (H CountableHilbert),
      (∃ x, 1 - delta a b x = 0) ∧
      ¬ Dense {t : Op (H CountableHilbert) | ∃ x y, delta a b x +
        delta (ContinuousLinearMap.adjoint a) (ContinuousLinearMap.adjoint b) y = t} := by
  refine ⟨raiseOp, (-1 : ℂ) • raiseOp, ?_, ?_⟩
  · obtain ⟨x, hx⟩ := distance_upper (E := CountableHilbert) (-1 : ℂ)
    refine ⟨x, norm_eq_zero.mp (le_antisymm ?_ (norm_nonneg _))⟩
    simpa using hx
  · exact joint_range_not_dense (-1 : ℂ) (by simp) unitCoordinate unitCoordinate_norm

end GeneralizedFinite
