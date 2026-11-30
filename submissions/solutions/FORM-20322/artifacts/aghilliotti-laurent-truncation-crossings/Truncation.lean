import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

namespace LaurentTruncation

private noncomputable def a : ℂ := 9 / 10
noncomputable def exteriorMap (z : ℂ) : ℂ :=
  z * (1 + a / z^3) ^ ((2 : ℂ) / 3)

private theorem norm_a_squared : ‖a^2‖ = (81 : ℝ) / 100 := by
  rw [norm_pow]
  have ha : a = ((9 / 10 : ℝ) : ℂ) := by norm_num [a]
  rw [ha, Complex.norm_real, Real.norm_of_nonneg]
  · norm_num
  · norm_num

private theorem nonzero_on_exterior {z : ℂ} (hz : 1 ≤ ‖z‖) : z ≠ 0 := by
  intro h
  norm_num [h] at hz

private theorem small_div_cube {z : ℂ} (hz : 1 ≤ ‖z‖) : ‖a / z^3‖ < 1 := by
  rw [norm_div, norm_pow]
  have ha : a = ((9 / 10 : ℝ) : ℂ) := by norm_num [a]
  rw [ha, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  have hp : (1 : ℝ) ≤ ‖z‖^3 := by
    calc 1 = (1 : ℝ)^3 := by norm_num
      _ ≤ ‖z‖^3 := by gcongr
  exact (div_lt_iff₀ (by positivity)).2 (by linarith)

private theorem slit_base {z : ℂ} (hz : 1 ≤ ‖z‖) : 1 + a / z^3 ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_of_norm_lt_one (small_div_cube hz)

private theorem map_cube {z : ℂ} (hz : 1 ≤ ‖z‖) :
    exteriorMap z ^ 3 = z^3 + 2*a + a^2 / z^3 := by
  unfold exteriorMap
  rw [mul_pow, ← Complex.cpow_mul_nat, show (2 : ℂ) / 3 * (3 : ℕ) = 2 by norm_num,
    Complex.cpow_two]
  field_simp [nonzero_on_exterior hz]
  ring

theorem exteriorMap_inj : Set.InjOn exteriorMap {z : ℂ | 1 ≤ ‖z‖} := by
  intro z hz w hw he
  change 1 ≤ ‖z‖ at hz
  change 1 ≤ ‖w‖ at hw
  have hz0 := nonzero_on_exterior hz
  have hw0 := nonzero_on_exterior hw
  have hc := congrArg (fun u : ℂ => u^3) he
  rw [map_cube hz, map_cube hw] at hc
  have hp : (z^3 - w^3) * (z^3 * w^3 - a^2) = 0 := by
    field_simp [hz0, hw0] at hc
    linear_combination hc
  have hprod : z^3 * w^3 ≠ a^2 := by
    intro h
    have hlo : (1 : ℝ) ≤ ‖z^3*w^3‖ := by
      rw [norm_mul, norm_pow, norm_pow]
      calc 1 = (1 : ℝ)^3 * (1 : ℝ)^3 := by norm_num
        _ ≤ ‖z‖^3 * ‖w‖^3 := by gcongr
    rw [h, norm_a_squared] at hlo
    norm_num at hlo
  have hp' : z^3 = w^3 :=
    sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_right (sub_ne_zero.mpr hprod))
  have hpow : (1 + a / w^3) ^ ((2 : ℂ) / 3) ≠ 0 := by
    exact Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.slitPlane_ne_zero (slit_base hw)))
  unfold exteriorMap at he
  rw [hp'] at he
  exact mul_right_cancel₀ hpow he

theorem exteriorMap_derivative {z : ℂ} (hz : 1 ≤ ‖z‖) :
    HasDerivAt exteriorMap
      ((1 + a / z^3) ^ ((2 : ℂ)/3 - 1) * (1 - a / z^3)) z := by
  have hz0 := nonzero_on_exterior hz
  have hbase := slit_base hz
  have hd : HasDerivAt (fun w : ℂ => 1 + a / w^3) (-3*a / z^4) z := by
    convert (((hasDerivAt_const z a).div ((hasDerivAt_id z).pow 3)
      (pow_ne_zero _ hz0)).const_add 1) using 1
    · rfl
    · simp only [Pi.pow_apply, id_eq, zero_mul, zero_sub, mul_one, Nat.reduceSub]
      field_simp [hz0]
      ring
  have hpow : (1 + a / z^3) ^ ((2 : ℂ) / 3) =
      (1 + a / z^3) ^ ((2 : ℂ)/3 - 1) * (1 + a / z^3) := by
    simpa using Complex.cpow_add ((2 : ℂ)/3 - 1) 1 (Complex.slitPlane_ne_zero hbase)
  convert (hasDerivAt_id z).mul (hd.cpow_const (c := (2 : ℂ)/3) hbase) using 1
  · rfl
  · simp only [id_eq, one_mul]
    rw [hpow]
    field_simp [hz0]
    ring

theorem exteriorMap_regular {z : ℂ} (hz : 1 ≤ ‖z‖) : deriv exteriorMap z ≠ 0 := by
  rw [(exteriorMap_derivative hz).deriv]
  apply mul_ne_zero
  · exact Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.slitPlane_ne_zero (slit_base hz)))
  · intro h
    have he := sub_eq_zero.mp h
    have hp : ‖a / z^3‖ = 1 := by rw [← he, norm_one]
    linarith [small_div_cube hz]

-- With t = z⁻³ this is the auxiliary Taylor coefficient of exteriorMap(z)/z.
noncomputable def rootFactor (t : ℂ) : ℂ := (1 + a*t) ^ ((2 : ℂ) / 3)

theorem exterior_factorization (z : ℂ) : exteriorMap z = z * rootFactor ((z⁻¹)^3) := by
  simp [exteriorMap, rootFactor, div_eq_mul_inv, inv_pow]

theorem factor_at_zero : rootFactor 0 = 1 := by simp [rootFactor]

theorem derivative_at_zero : HasDerivAt rootFactor ((3 : ℂ) / 5) 0 := by
  have h : HasDerivAt (fun t : ℂ => 1 + a*t) a 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).const_mul a).const_add 1
  have hslit : (1 + a * (0 : ℂ)) ∈ Complex.slitPlane := by simp
  convert h.cpow_const (c := (2 : ℂ) / 3) hslit using 1
  · rfl
  · simp [a]
    norm_num

noncomputable def q : ℝ := Real.sqrt 11 / 6

private theorem q_pos : 0 < q := by unfold q; positivity
private theorem q_sq : q^2 = 11/36 := by
  unfold q
  rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 11)]
  norm_num

noncomputable def upper : ℂ := ⟨5/6, q⟩
noncomputable def lower : ℂ := ⟨5/6, -q⟩

theorem distinct_circle_points : upper ≠ lower ∧ ‖upper‖ = 1 ∧ ‖lower‖ = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h' : q = -q := congrArg Complex.im h
    linarith [q_pos]
  · apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [← Complex.normSq_eq_norm_sq]
    change (5/6 : ℝ) * (5/6) + q*q = 1^2
    nlinarith [q_sq]
  · apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [← Complex.normSq_eq_norm_sq]
    change (5/6 : ℝ) * (5/6) + (-q)*(-q) = 1^2
    nlinarith [q_sq]

noncomputable def truncation (z : ℂ) : ℂ := z + (3/5) * (z⁻¹)^2
noncomputable def angularTangent (z : ℂ) : ℂ := Complex.I * (z - (6/5) * (z⁻¹)^2)

private theorem conjugate_inverse (z : ℂ) (h : ‖z‖ = 1) :
    z⁻¹ = star z := by
  apply inv_eq_of_mul_eq_one_right
  have hh : Complex.normSq z = 1 := by rw [Complex.normSq_eq_norm_sq, h, one_pow]
  simpa [hh] using Complex.mul_conj z

private theorem upper_reciprocal : upper⁻¹ = (⟨5/6, -q⟩ : ℂ) := by
  rw [conjugate_inverse upper distinct_circle_points.2.1]
  rfl

private theorem lower_reciprocal : lower⁻¹ = (⟨5/6, q⟩ : ℂ) := by
  rw [conjugate_inverse lower distinct_circle_points.2.2]
  apply Complex.ext <;> simp [lower]

theorem exact_crossing : truncation upper = truncation lower := by
  simp only [truncation, upper_reciprocal, lower_reciprocal]
  apply Complex.ext
  · simp [Complex.mul_re, Complex.add_re, pow_two, upper, lower]
  · simp [Complex.mul_im, Complex.add_im, pow_two, upper, lower]
    ring

private theorem upper_tangent :
    (angularTangent upper).re = -3*q ∧ (angularTangent upper).im = 11/30 := by
  simp only [angularTangent, upper_reciprocal]
  constructor <;> simp [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    pow_two, upper] <;> nlinarith [q_sq]

private theorem lower_tangent :
    (angularTangent lower).re = 3*q ∧ (angularTangent lower).im = 11/30 := by
  simp only [angularTangent, lower_reciprocal]
  constructor <;> simp [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    pow_two, lower] <;> nlinarith [q_sq]

private theorem truncation_derivative {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt truncation (1 - (6/5) / z^3) z := by
  convert (hasDerivAt_id z).add (((hasDerivAt_inv hz).pow 2).const_mul (3/5)) using 1
  · rfl
  · simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    field_simp [hz]
    ring

set_option maxHeartbeats 1200000 in
theorem angularTangent_derivative {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (fun t : ℂ => truncation (z * Complex.exp (Complex.I * t)))
      (angularTangent z) 0 := by
  have hExp : HasDerivAt (fun t : ℂ => z * Complex.exp (Complex.I * t))
      (z * Complex.I) 0 := by
    have h : HasDerivAt (fun u : ℂ => Complex.I*u) Complex.I 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).const_mul Complex.I)
    have he := (Complex.hasDerivAt_exp (Complex.I*(0 : ℂ))).comp (0 : ℂ) h
    simpa using he.const_mul z
  have h := truncation_derivative hz
  have h' : HasDerivAt truncation (1 - (6/5) / z^3)
      ((fun t : ℂ => z * Complex.exp (Complex.I * t)) 0) := by simpa using h
  convert h'.comp 0 hExp using 1
  · rfl
  · unfold angularTangent
    rw [inv_pow]
    field_simp [hz]

theorem transverse_tangents :
    (angularTangent upper).re * (angularTangent lower).im -
      (angularTangent lower).re * (angularTangent upper).im ≠ 0 := by
  rw [upper_tangent.1, upper_tangent.2, lower_tangent.1, lower_tangent.2]
  linarith [q_pos]

end LaurentTruncation
