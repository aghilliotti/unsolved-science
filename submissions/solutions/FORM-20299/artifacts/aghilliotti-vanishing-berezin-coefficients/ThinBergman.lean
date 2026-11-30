import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

noncomputable section
open Set Filter MeasureTheory
open scoped Topology Interval

namespace ThinBergman

def nu (x y : ℝ) := 1-x^2-y^2

def denominator (u v x y : ℝ) :=
    (1-u*x-v*y)^2+(v*x-u*y)^2

def denominatorX (u v x y : ℝ) :=
    -2*u*(1-u*x-v*y)+2*v*(v*x-u*y)

def berezin (u v x y : ℝ) := (nu u v)^2 / (denominator u v x y)^2

def berezinX (u v x y : ℝ) :=
    -2*(nu u v)^2 * denominatorX u v x y / (denominator u v x y)^3

lemma denominator_identity (u v x y : ℝ) :
    denominator u v x y = nu u v * nu x y +(u-x)^2+(v-y)^2 := by
  unfold denominator nu
  ring

lemma denominator_lower {u v x y : ℝ} (hz : 0 < nu u v) (hw : 0 < nu x y) :
    0 < denominator u v x y := by
  rw [denominator_identity]
  positivity

lemma denominator_coercive {u v x y : ℝ} (hz : 0 < nu u v) (hw : 0 < nu x y) :
    (nu x y)^2 ≤ 4 * denominator u v x y := by
  have hxy : 0 ≤ x^2+y^2 := by positivity
  let r := Real.sqrt (x^2+y^2)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr : r^2 = x^2+y^2 := Real.sq_sqrt hxy
  have hr1 : r < 1 := by
    unfold nu at hw
    nlinarith
  have hcs : (u*x+v*y)^2 ≤ (u^2+v^2)*(x^2+y^2) := by
    nlinarith [sq_nonneg (v*x-u*y)]
  have hdp : u*x+v*y ≤ r := by
    by_contra! h
    have hpos := mul_pos (sub_pos.mpr h) (show 0 < u*x+v*y+r by linarith)
    unfold nu at hz
    nlinarith [mul_nonneg (show 0 ≤ 1-(u^2+v^2) by linarith) hxy]
  have hlow : (1-r)^2 ≤ (1-u*x-v*y)^2 := by
    apply sq_le_sq' <;> linarith
  have hnu : nu x y ≤ 2*(1-r) := by
    unfold nu
    nlinarith
  unfold denominator
  nlinarith [sq_le_sq' (show -(2*(1-r)) ≤ nu x y by linarith) hnu,
    sq_nonneg (v*x-u*y)]

lemma denominatorX_bound {u v x y : ℝ} (hz : 0 < nu u v) :
    (denominatorX u v x y)^2 ≤ 4*denominator u v x y := by
  have hq : 0 ≤ denominator u v x y := by unfold denominator; positivity
  have hn : u^2+v^2 ≤ 1 := by unfold nu at hz; linarith
  calc
    _ ≤ 4*(u^2+v^2)*denominator u v x y := by
      unfold denominatorX denominator
      nlinarith [sq_nonneg (v*(1-u*x-v*y)+u*(v*x-u*y))]
    _ ≤ _ := by nlinarith [mul_nonneg (sub_nonneg.mpr hn) hq]

lemma kernel_x_derivative {u v x y : ℝ} (hz : 0 < nu u v) (hw : 0 < nu x y) :
    HasDerivAt (fun xx => berezin u v xx y) (berezinX u v x y) x := by
  have hp : HasDerivAt (fun xx : ℝ => 1-u*xx-v*y) (-u) x := by
    convert (((hasDerivAt_const x (1:ℝ)).sub ((hasDerivAt_id x).const_mul u)).sub_const (v*y)) using 1 <;> simp
  have hq : HasDerivAt (fun xx : ℝ => v*xx-u*y) v x := by
    convert (((hasDerivAt_id x).const_mul v).sub_const (u*y)) using 1 <;> simp
  have hd : HasDerivAt (fun xx : ℝ => denominator u v xx y) (denominatorX u v x y) x := by
    convert (hp.pow 2 |>.add (hq.pow 2)) using 1
    · rfl
    · unfold denominatorX
      ring
  have hk := (hasDerivAt_const x ((nu u v)^2)).div (hd.pow 2)
    (pow_ne_zero 2 (denominator_lower hz hw).ne')
  convert hk using 1
  · rfl
  unfold berezinX
  change -2 * (nu u v)^2 * denominatorX u v x y / (denominator u v x y)^3 =
    (0 * (denominator u v x y)^2 - (nu u v)^2 * (2 * (denominator u v x y)^1 * denominatorX u v x y)) /
      ((denominator u v x y)^2)^2
  field_simp [(denominator_lower hz hw).ne']
  ring

lemma kernel_bound {u v x y : ℝ} (hz : 0 < nu u v) (hw : 0 < nu x y) :
    berezin u v x y ≤ (nu x y)⁻¹ ^ 2 := by
  have hh : nu u v * nu x y ≤ denominator u v x y := by
    rw [denominator_identity]
    nlinarith [sq_nonneg (u-x), sq_nonneg (v-y)]
  have hq := denominator_lower hz hw
  rw [berezin, ← div_pow, pow_le_pow_iff_left₀
    (div_nonneg hz.le hq.le) (inv_nonneg.mpr hw.le) (by decide : 2 ≠ 0)]
  apply (div_le_iff₀ (denominator_lower hz hw)).mpr
  rw [mul_comm, ← div_eq_mul_inv]
  exact (le_div_iff₀ hw).mpr hh

lemma kernel_x_bound {u v x y : ℝ} (hz : 0 < nu u v) (hw : 0 < nu x y) :
    nu x y * |berezinX u v x y| ≤ 8 * berezin u v x y := by
  have hq := denominator_lower hz hw
  have hx := denominatorX_bound (x:=x) (y:=y) hz
  have hc := denominator_coercive hz hw
  have hmul :
      (nu x y * |denominatorX u v x y|)^2 ≤ (4 * denominator u v x y)^2 := by
    rw [mul_pow, sq_abs]
    simpa only [pow_two] using mul_le_mul hc hx (sq_nonneg _) (by positivity)
  have hprod : nu x y * |denominatorX u v x y| ≤ 4 * denominator u v x y :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 2 ≠ 0)).mp hmul
  rw [berezinX, abs_div, abs_mul, abs_mul, abs_neg,
    abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2), abs_of_nonneg (sq_nonneg _),
    abs_of_pos (pow_pos hq _), berezin]
  have hf := mul_le_mul_of_nonneg_left hprod (show 0 ≤ 2 * (nu u v)^2 by positivity)
  calc
    _ = (2 * (nu u v)^2 * (nu x y * |denominatorX u v x y|)) /
        (denominator u v x y)^3 := by ring
    _ ≤ (2 * (nu u v)^2 * (4 * denominator u v x y)) /
        (denominator u v x y)^3 := div_le_div_of_nonneg_right hf (by positivity)
    _ = _ := by field_simp [hq.ne']; ring

def phi (x : ℝ) := (1-x^2)^2

def phiX (x : ℝ) := -4*x*(1-x^2)

lemma phi_bound {x : ℝ} (hx : x ∈ Set.Icc (-1:ℝ) 1) : |phi x| ≤ 1 := by
  unfold phi
  rw [abs_of_nonneg (sq_nonneg _)]
  have hb := abs_le.mpr hx
  have hx2 : x^2 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) (show 0 ≤ 1+x by linarith [hx.1])]
  have hh : 0 ≤ 1-x^2 := by linarith
  have h1 : 1-x^2 ≤ 1 := by nlinarith [sq_nonneg x]
  simpa using pow_le_pow_left₀ hh h1 2

lemma phiX_bound {x : ℝ} (hx : x ∈ Set.Icc (-1:ℝ) 1) : |phiX x| ≤ 4 := by
  have hb := abs_le.mpr hx
  have hx2 : x^2 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) (show 0 ≤ 1+x by linarith [hx.1])]
  unfold phiX
  rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ 1-x^2 by linarith)]
  rw [show |(-4:ℝ)| = 4 by norm_num]
  have hc := mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 4)
  simpa using mul_le_mul hc (show 1-x^2 ≤ 1 by nlinarith [sq_nonneg x])
    (show 0 ≤ 1-x^2 by linarith) (by norm_num : (0:ℝ) ≤ 4*1)

lemma hasDeriv_phi (x : ℝ) : HasDerivAt phi (phiX x) x := by
  convert (((hasDerivAt_id x).pow 2).const_sub 1).pow 2 using 1
  · rfl
  · simp only [phiX, Pi.pow_apply, id_eq]
    ring

def squareIntegral (f : ℝ → ℝ → ℝ) : ℝ :=
  ∫ x in (-1:ℝ)..1, ∫ y in (-1:ℝ)..1, f x y

lemma uIoc_unit_subset : Ι (-1:ℝ) 1 ⊆ Set.Icc (-1:ℝ) 1 := by
  rw [Set.uIoc_of_le (by norm_num)]
  exact fun _ h => ⟨h.1.le,h.2⟩

lemma squareIntegral_bound (f : ℝ → ℝ → ℝ) (C : ℝ)
    (h : ∀ x ∈ Set.Icc (-1:ℝ) 1, ∀ y ∈ Set.Icc (-1:ℝ) 1, |f x y| ≤ C) :
    |squareIntegral f| ≤ 4*C := by
  unfold squareIntegral
  have f1 (x : ℝ) (hx : x ∈ Ι (-1:ℝ) 1) :
      ‖∫ y in (-1:ℝ)..1, f x y‖ ≤ 2*C := by
    have hi := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := f x) (C := C) (a := (-1:ℝ)) (b := 1)
      (fun y hy => by simpa [Real.norm_eq_abs] using h x (uIoc_unit_subset hx) y (uIoc_unit_subset hy))
    norm_num at hi
    simpa [Real.norm_eq_abs, mul_comm] using hi
  have hf := intervalIntegral.norm_integral_le_of_norm_le_const f1
  norm_num [Real.norm_eq_abs] at hf
  linarith

def localPair (f0 fx fy : ℝ → ℝ → ℝ) (ratio : ℝ) : ℝ :=
  squareIntegral fun x y =>
    ratio * f0 x y * (phi x * phi y) +
      fx x y * (phiX x * phi y) + fy x y * (phi x * phiX y)

def obstruction : ℝ := squareIntegral fun x y => (phiX x * phi y)^2

lemma localPair_small (f0 fx fy : ℝ → ℝ → ℝ) (r ε : ℝ) (hr : r ∈ Set.Icc (0:ℝ) 1) (he : 0 ≤ ε)
    (h : ∀ x ∈ Set.Icc (-1:ℝ) 1, ∀ y ∈ Set.Icc (-1:ℝ) 1,
      |f0 x y| ≤ ε ∧ |fx x y| ≤ ε ∧ |fy x y| ≤ ε) :
    |localPair f0 fx fy r| ≤ 36*ε := by
  unfold localPair
  refine (squareIntegral_bound _ (9*ε) ?_).trans (by linarith)
  intro x hx y hy
  rcases h x hx y hy with ⟨h0,hx',hy'⟩
  rw [show 9*ε = ε*1 + ε*4 + ε*4 by ring]
  refine (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans ?_) ?_)
  · apply add_le_add <;>
    simp only [abs_mul, abs_of_nonneg hr.1]
    · have hb0 : |phi x| * |phi y| ≤ 1 := by
        nlinarith [mul_le_mul (phi_bound hx) (phi_bound hy) (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)]
      have hh : r*|f0 x y| ≤ ε := by
        simpa using mul_le_mul hr.2 h0 (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
      simpa using mul_le_mul hh hb0 (by positivity) he
    · have hb1 : |phiX x| * |phi y| ≤ 4 := by
        simpa using mul_le_mul (phiX_bound hx) (phi_bound hy) (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 4)
      exact mul_le_mul hx' hb1 (by positivity) he
  · simp only [abs_mul]
    have hb1 : |phi x| * |phiX y| ≤ 4 := by
      simpa using mul_le_mul (phi_bound hx) (phiX_bound hy) (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
    exact mul_le_mul hy' hb1 (by positivity) he

lemma interval_phi_sq : (∫ x in (-1:ℝ)..1, (phi x)^2) = 256/315 := by
  let P := fun x : ℝ => x - 4/3*x^3 + 6/5*x^5 - 4/7*x^7 + 1/9*x^9
  have hp (x : ℝ) : HasDerivAt P ((phi x)^2) x := by
    unfold P phi
    convert ((((hasDerivAt_id x).sub (((hasDerivAt_id x).pow 3).const_mul (4/3))).add
        (((hasDerivAt_id x).pow 5).const_mul (6/5))).sub
        (((hasDerivAt_id x).pow 7).const_mul (4/7))).add
        (((hasDerivAt_id x).pow 9).const_mul (1/9)) using 1
    · funext y
      simp only [Pi.sub_apply, Pi.add_apply, Pi.pow_apply, id_eq]
    · simp only [id_eq]
      ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hp x) ((by unfold phi; fun_prop : Continuous (fun x => (phi x)^2)).intervalIntegrable _ _)]
  norm_num [P]

lemma interval_phiX_sq : (∫ x in (-1:ℝ)..1, (phiX x)^2) = 256/105 := by
  let P := fun x : ℝ => 16/3*x^3 - 32/5*x^5 + 16/7*x^7
  have hp (x : ℝ) : HasDerivAt P ((phiX x)^2) x := by
    unfold P phiX
    convert ((((hasDerivAt_id x).pow 3).const_mul (16/3)).sub
      (((hasDerivAt_id x).pow 5).const_mul (32/5))).add
      (((hasDerivAt_id x).pow 7).const_mul (16/7)) using 1
    · funext y
      simp only [Pi.sub_apply, Pi.add_apply, Pi.pow_apply, id_eq]
    · simp only [id_eq]
      ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hp x) ((by unfold phiX; fun_prop : Continuous (fun x => (phiX x)^2)).intervalIntegrable _ _)]
  norm_num [P]

lemma obstruction_exact : obstruction = 65536/33075 := by
  unfold obstruction squareIntegral
  simp_rw [mul_pow, intervalIntegral.integral_const_mul, interval_phi_sq]
  rw [intervalIntegral.integral_mul_const, interval_phiX_sq]
  norm_num

/-- Exact normalized local test for first-order coefficient decompositions, with arbitrary
coefficient functions as witnesses. Null-set changes of coefficients are harmless. -/
theorem no_vanishing_coefficients
    (f0 fx fy : ℕ → ℝ → ℝ → ℝ) (r : ℕ → ℝ)
    (hr : ∀ j, r j ∈ Set.Icc (0:ℝ) 1)
    (hp : ∀ j, localPair (f0 j) (fx j) (fy j) (r j) = obstruction) :
    ¬ (∀ ε > 0, ∃ J : ℕ, ∀ j ≥ J,
        ∀ x ∈ Set.Icc (-1:ℝ) 1, ∀ y ∈ Set.Icc (-1:ℝ) 1,
          |f0 j x y| ≤ ε ∧ |fx j x y| ≤ ε ∧ |fy j x y| ≤ ε) := by
  intro h
  obtain ⟨J,hJ⟩ := h (1/100) (by norm_num)
  have hl := localPair_small (f0 J) (fx J) (fy J) (r J) (1/100)
    (hr J) (by norm_num) (hJ J le_rfl)
  rw [hp, obstruction_exact] at hl
  norm_num at hl

def gap (j : ℕ) : ℝ := (1/2)^(j+1)
def radius (j : ℕ) : ℝ := (gap j)^2/16
def patchX (j : ℕ) (x : ℝ) := 1-gap j+radius j*x
def patchY (j : ℕ) (y : ℝ) := radius j*y

lemma gap_pos (j : ℕ) : 0 < gap j := by unfold gap; positivity
lemma gap_le (j : ℕ) : gap j ≤ 1/2 := by
  unfold gap
  rw [pow_succ]
  exact mul_le_of_le_one_left (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))
lemma radius_pos (j : ℕ) : 0 < radius j := by
  unfold radius
  exact div_pos (pow_pos (gap_pos j) 2) (by norm_num)
lemma radius_le (j : ℕ) : radius j ≤ gap j/16 := by
  unfold radius
  exact div_le_div_of_nonneg_right
    (by nlinarith [mul_nonneg (gap_pos j).le (sub_nonneg.mpr ((gap_le j).trans (by norm_num : (1:ℝ)/2 ≤ 1)))])
    (by norm_num)
lemma patch_nu {j : ℕ} {x y : ℝ} (hx : x ∈ Icc (-1:ℝ) 1) (hy : y ∈ Icc (-1:ℝ) 1) :
    gap j/2 ≤ nu (patchX j x) (patchY j y) ∧ nu (patchX j x) (patchY j y) ≤ 4*gap j := by
  let t := gap j
  let d := radius j
  have ht : 0 < t := gap_pos j
  have ht1 : t ≤ 1/2 := gap_le j
  have hd : 0 < d := radius_pos j
  have hd1 : d ≤ t/16 := radius_le j
  have hx1 := mul_le_mul_of_nonneg_left hx.1 hd.le
  have hx2 := mul_le_mul_of_nonneg_left hx.2 hd.le
  have hy1 := mul_le_mul_of_nonneg_left hy.1 hd.le
  have hy2 := mul_le_mul_of_nonneg_left hy.2 hd.le
  change t/2 ≤ 1-(1-t+d*x)^2-(d*y)^2 ∧ 1-(1-t+d*x)^2-(d*y)^2 ≤ 4*t
  have hxb := sq_le_sq' (show -(1-t+d) ≤ 1-t+d*x by linarith) (show 1-t+d*x ≤ 1-t+d by linarith)
  have hyb := sq_le_sq' (show -d ≤ d*y by linarith) (show d*y ≤ d by linarith)
  have hxa := sq_le_sq' (show -(1-t+d*x) ≤ 1-t-d by linarith) (show 1-t-d ≤ 1-t+d*x by linarith)
  have htb : t^2 ≤ t/2 := by nlinarith [mul_nonneg ht.le (sub_nonneg.mpr ht1)]
  have hdsq : d^2 ≤ (t/16)^2 := sq_le_sq' (by linarith) hd1
  have htd : 0 ≤ t*d := by positivity
  constructor <;> nlinarith [sq_nonneg (d*y)]

lemma patch_weight_zero {j : ℕ} {x y : ℝ} (hx : x ∈ Icc (-1:ℝ) 1) (hy : y ∈ Icc (-1:ℝ) 1) :
    0 < nu (patchX j x) (patchY j y) :=
  lt_of_lt_of_le (div_pos (gap_pos j) (by norm_num)) (patch_nu hx hy).1

def patchTransform (u v : ℝ) (j : ℕ) : ℝ :=
  (radius j)^2 * gap j * squareIntegral fun x y =>
    phiX x * phi y * berezinX u v (patchX j x) (patchY j y)

lemma kernel_x_bound_simple {u v x y : ℝ} (hz : 0 < nu u v) (hw : 0 < nu x y) :
    |berezinX u v x y| ≤ 8 / (nu x y)^3 := by
  have hb := kernel_x_bound hz hw
  have h0 := kernel_bound hz hw
  apply (le_div_iff₀ (pow_pos hw 3)).mpr
  calc
    _ = ((nu x y) * |berezinX u v x y|) * (nu x y)^2 := by ring
    _ ≤ (8 * (((nu x y)⁻¹)^2)) * (nu x y)^2 :=
      mul_le_mul_of_nonneg_right (hb.trans (by linarith)) (by positivity)
    _ = _ := by field_simp [hw.ne']

lemma patch_uniform_bound {u v : ℝ} (hz : 0 < nu u v) (j : ℕ) :
    |patchTransform u v j| ≤ 4*(gap j)^2 := by
  have hg := gap_pos j
  have hd := radius_pos j
  have hC (x : ℝ) (hx : x ∈ Icc (-1:ℝ) 1) (y : ℝ) (hy : y ∈ Icc (-1:ℝ) 1) :
      |phiX x * phi y * berezinX u v (patchX j x) (patchY j y)| ≤ 256 / (gap j)^3 := by
    have hw := patch_weight_zero (j:=j) hx hy
    have hl := kernel_x_bound_simple hz hw
    have hn := (patch_nu (j:=j) hx hy).1
    have hden := pow_le_pow_left₀ (show 0 ≤ gap j / 2 by positivity) hn 3
    have hl2 : |berezinX u v (patchX j x) (patchY j y)| ≤ 64 / (gap j)^3 := by
      calc
        _ ≤ 8 / (nu (patchX j x) (patchY j y))^3 := hl
        _ ≤ 8 / (gap j/2)^3 :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hden
        _ = _ := by ring
    have ha : |phiX x| * |phi y| ≤ 4 := by
      simpa using mul_le_mul (phiX_bound hx) (phi_bound hy) (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 4)
    simp only [abs_mul]
    exact (mul_le_mul ha hl2 (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 4)).trans_eq (by ring)
  have hs := squareIntegral_bound _ _ hC
  rw [patchTransform, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (radius j)^2 * gap j)]
  calc
    _ ≤ (radius j)^2 * gap j * (4*(256 / (gap j)^3)) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by
      unfold radius
      field_simp [(gap_pos j).ne']
      ring

lemma kernel_x_bound_fixed {u v x y t : ℝ} (hz : 0 < nu u v) (ht : 0 < t) (htw : t/2 ≤ nu x y) :
    |berezinX u v x y| ≤ (32768/t^6)*(nu u v)^2 := by
  have hw : 0 < nu x y := (div_pos ht (by norm_num)).trans_le htw
  have hq := denominator_lower hz hw
  have hq1 : t^2/16 ≤ denominator u v x y := by
    have h1 := pow_le_pow_left₀ (show 0 ≤ t/2 by positivity) htw 2
    linarith [denominator_coercive hz hw]
  have hp := denominatorX_bound (x:=x) (y:=y) hz
  have hxq : |denominatorX u v x y| ≤ 4 := by
    have hcs : (u*x+v*y)^2 ≤ (u^2+v^2)*(x^2+y^2) := by
      nlinarith [sq_nonneg (v*x-u*y)]
    have hzz : u^2+v^2 ≤ 1 := by unfold nu at hz; linarith
    have hww : x^2+y^2 ≤ 1 := by unfold nu at hw; linarith
    have hmul := mul_le_mul hzz hww (show 0 ≤ x^2+y^2 by positivity) (by norm_num : (0:ℝ) ≤ 1)
    have hl : -1 ≤ u*x+v*y := by
      by_contra! hh
      nlinarith [mul_pos (sub_pos.mpr hh) (show 0 < -(u*x+v*y)+1 by linarith)]
    have hident : denominator u v x y = 1-2*(u*x+v*y)+(u^2+v^2)*(x^2+y^2) := by
      unfold denominator
      ring
    have hq4 : denominator u v x y ≤ 4 := by rw [hident]; linarith
    apply (pow_le_pow_iff_left₀ (abs_nonneg _) (by norm_num) (by decide : 2 ≠ 0)).mp
    rw [sq_abs]
    linarith
  have hfirst : |berezinX u v x y| ≤ 8*(nu u v)^2 / (denominator u v x y)^3 := by
    rw [berezinX, abs_div, abs_mul, abs_mul, abs_neg,
      abs_of_nonneg (by norm_num : (0:ℝ)≤2), abs_of_nonneg (sq_nonneg _), abs_of_pos (pow_pos hq _)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hxq (show 0 ≤ 2*(nu u v)^2 by positivity)]
  calc
    _ ≤ 8*(nu u v)^2 / (denominator u v x y)^3 := hfirst
    _ ≤ 8*(nu u v)^2 / ((t^2/16)^3) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ (by positivity) hq1 3)
    _ ≤ _ := by
      field_simp [ht.ne']
      nlinarith [sq_nonneg (nu u v)]

lemma patch_fixed_bound {u v : ℝ} (hz : 0 < nu u v) (j : ℕ) :
    |patchTransform u v j| ≤
      ((radius j)^2 * gap j * (16 * (32768/(gap j)^6)))*(nu u v)^2 := by
  have hg := gap_pos j
  have hd := radius_pos j
  have hC (x : ℝ) (hx : x ∈ Icc (-1:ℝ) 1) (y : ℝ) (hy : y ∈ Icc (-1:ℝ) 1) :
      |phiX x * phi y * berezinX u v (patchX j x) (patchY j y)| ≤
        4 * ((32768/(gap j)^6)*(nu u v)^2) := by
    have hl := kernel_x_bound_fixed hz (gap_pos j) (patch_nu (j:=j) hx hy).1
    have ha : |phiX x| * |phi y| ≤ 4 := by
      simpa using mul_le_mul (phiX_bound hx) (phi_bound hy) (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 4)
    simp only [abs_mul]
    exact mul_le_mul ha hl (abs_nonneg _) (by norm_num)
  have hs := squareIntegral_bound _ _ hC
  rw [patchTransform, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (radius j)^2 * gap j)]
  exact (mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq (by ring)

/-- The actual series of rescaled patch-kernel integrals converges to zero
at the circle, even along arbitrary interior filters. -/
theorem patch_transform_vanishes {α : Type*} {f : Filter α} (u v : α → ℝ)
    (hdisc : ∀ᶠ a in f, 0 < nu (u a) (v a))
    (hnu : Tendsto (fun a => nu (u a) (v a)) f (𝓝 0)) :
    Tendsto (fun a => ∑' j, patchTransform (u a) (v a) j) f (𝓝 0) := by
  have hsum : Summable (fun j : ℕ => 4*(gap j)^2) := by
    convert (summable_geometric_of_lt_one (by norm_num : 0 ≤ ((1:ℝ)/2)^2)
        (by norm_num : ((1:ℝ)/2)^2 < 1)).mul_left (4*((1:ℝ)/2)^2) using 1
    funext j
    unfold gap
    rw [show ((((1:ℝ)/2)^(j+1))^2) = (((1:ℝ)/2)^2)^(j+1) by
      rw [← pow_mul, ← pow_mul, Nat.mul_comm (j+1) 2] ]
    rw [pow_succ (((1:ℝ)/2)^2)]
    ring
  have hpoint (j : ℕ) : Tendsto (fun a => patchTransform (u a) (v a) j) f (𝓝 0) := by
    let C := (radius j)^2 * gap j * (16 * (32768/(gap j)^6))
    have hzero : Tendsto (fun a => C*(nu (u a) (v a))^2) f (𝓝 0) := by
      have hc : Tendsto (fun _ : α => C) f (𝓝 C) := tendsto_const_nhds
      simpa using hc.mul (hnu.pow 2)
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero' (Eventually.of_forall fun a => norm_nonneg _)
      (hdisc.mono fun a ha => by simpa [Real.norm_eq_abs, C] using patch_fixed_bound ha j) hzero
  simpa using tendsto_tsum_of_dominated_convergence (g := fun _ : ℕ => (0:ℝ)) hsum hpoint
    (hdisc.mono fun a ha j => by simpa [Real.norm_eq_abs] using patch_uniform_bound ha j)

lemma gap_succ (j : ℕ) : gap (j+1) = gap j / 2 := by
  simp [gap, pow_succ, div_eq_mul_inv]

lemma gap_antitone : Antitone gap :=
  antitone_nat_of_succ_le fun j => by rw [gap_succ]; linarith [gap_pos j]

lemma patchX_disjoint {i j : ℕ} (hij : i < j) {x y : ℝ}
    (hx : x ∈ Icc (-1:ℝ) 1) (hy : y ∈ Icc (-1:ℝ) 1) :
    patchX i x < patchX j y := by
  have hj : gap j ≤ gap i / 2 := by
    rw [← gap_succ]
    exact gap_antitone (show i+1 ≤ j by omega)
  have h1 := mul_le_mul_of_nonneg_left hx.2 (radius_pos i).le
  have h2 := mul_le_mul_of_nonneg_left hy.1 (radius_pos j).le
  unfold patchX
  linarith [gap_pos i, radius_le i, radius_le j]

def rectangularIntegral (a b c d : ℝ) (f : ℝ → ℝ → ℝ) : ℝ :=
  ∫ x in a..b, ∫ y in c..d, f x y

def physicalIntegral (j : ℕ) (f : ℝ → ℝ → ℝ) : ℝ :=
  rectangularIntegral (patchX j (-1)) (patchX j 1) (patchY j (-1)) (patchY j 1) f

lemma squareIntegral_affine (d h k : ℝ) (f : ℝ → ℝ → ℝ) :
    d^2 * squareIntegral (fun x y => f (d*x+h) (d*y+k)) =
      rectangularIntegral (d*(-1)+h) (d*1+h) (d*(-1)+k) (d*1+k) f := by
  unfold squareIntegral rectangularIntegral
  rw [pow_two, mul_assoc, ← intervalIntegral.integral_const_mul]
  have hh (x : ℝ) :
      d * (∫ y in (-1:ℝ)..1, f (d*x+h) (d*y+k)) =
      ∫ y in d*(-1)+k..d*1+k, f (d*x+h) y :=
    intervalIntegral.smul_integral_comp_mul_add (a := (-1:ℝ)) (b := 1)
      (fun y => f (d*x+h) y) d k
  simp_rw [hh]
  exact intervalIntegral.smul_integral_comp_mul_add (a := (-1:ℝ)) (b := 1)
    (fun x => ∫ y in d*(-1)+k..d*1+k, f x y) d h

lemma physicalIntegral_affine (j : ℕ) (f : ℝ → ℝ → ℝ) :
    physicalIntegral j f =
      (radius j)^2 * squareIntegral fun x y => f (patchX j x) (patchY j y) := by
  simpa [physicalIntegral, patchX, patchY, add_comm (1-gap j)] using
    (squareIntegral_affine (radius j) (1-gap j) 0 f).symm

def coordX (j : ℕ) (x : ℝ) := (x-(1-gap j))/radius j
def coordY (j : ℕ) (y : ℝ) := y/radius j

lemma patchX_cancel (j : ℕ) (x : ℝ) : coordX j (patchX j x) = x := by
  unfold coordX patchX
  field_simp [(radius_pos j).ne']
  ring

lemma patchY_cancel (j : ℕ) (y : ℝ) : coordY j (patchY j y) = y := by
  unfold coordY patchY
  simp [(radius_pos j).ne']

lemma patchTransform_physical (j : ℕ) (u v : ℝ) :
    patchTransform u v j = physicalIntegral j
      (fun x y => gap j * phiX (coordX j x) * phi (coordY j y) * berezinX u v x y) := by
  rw [physicalIntegral_affine]
  simp only [patchX_cancel, patchY_cancel]
  unfold patchTransform squareIntegral
  simp_rw [mul_assoc (gap j), intervalIntegral.integral_const_mul]
  ring

lemma test_pair_physical (j : ℕ) :
    physicalIntegral j (fun x y =>
      (gap j * phiX (coordX j x) * phi (coordY j y)) *
      (phiX (coordX j x) * phi (coordY j y) / radius j)) =
      gap j * radius j * obstruction := by
  rw [physicalIntegral_affine]
  simp only [patchX_cancel, patchY_cancel]
  have h (x y : ℝ) :
      (gap j * phiX x * phi y) * (phiX x * phi y / radius j) =
      (gap j / radius j) * (phiX x * phi y)^2 := by ring
  simp_rw [h]
  unfold obstruction squareIntegral
  simp_rw [intervalIntegral.integral_const_mul]
  field_simp [(radius_pos j).ne']

def physicalPair (j : ℕ) (f0 fx fy : ℝ → ℝ → ℝ) : ℝ :=
  physicalIntegral j fun x y =>
    f0 x y * (phi (coordX j x) * phi (coordY j y)) +
    fx x y * (phiX (coordX j x) * phi (coordY j y)) / radius j +
    fy x y * (phi (coordX j x) * phiX (coordY j y)) / radius j

lemma physicalPair_affine (j : ℕ) (f0 fx fy : ℝ → ℝ → ℝ) :
    physicalPair j f0 fx fy =
      (gap j * radius j) * localPair
        (fun x y => f0 (patchX j x) (patchY j y))
        (fun x y => fx (patchX j x) (patchY j y) / gap j)
        (fun x y => fy (patchX j x) (patchY j y) / gap j)
        (radius j / gap j) := by
  rw [physicalPair, physicalIntegral_affine]
  unfold localPair squareIntegral
  simp only [patchX_cancel, patchY_cancel]
  simp_rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x _
  apply intervalIntegral.integral_congr
  intro y _
  field_simp [(gap_pos j).ne', (radius_pos j).ne']

def coefficientTest (j : ℕ) : ℝ :=
  physicalIntegral j (fun x y =>
    (gap j * phiX (coordX j x) * phi (coordY j y)) *
    (phiX (coordX j x) * phi (coordY j y) / radius j))

/-- In physical coordinates, the three coefficients of a first-order
representation cannot reproduce the explicit thin-patch symbol's pairings
while tending to zero in their respective weighted suprema. -/
theorem physical_no_vanishing_representation
    (f0 fx fy : ℝ → ℝ → ℝ)
    (hPair : ∀ j, physicalPair j f0 fx fy = coefficientTest j) :
    ¬ (∀ ε > 0, ∃ J : ℕ, ∀ j ≥ J,
        ∀ x ∈ Set.Icc (-1:ℝ) 1, ∀ y ∈ Set.Icc (-1:ℝ) 1,
          |f0 (patchX j x) (patchY j y)| ≤ ε ∧
          |fx (patchX j x) (patchY j y)| ≤ ε * nu (patchX j x) (patchY j y) ∧
          |fy (patchX j x) (patchY j y)| ≤ ε * nu (patchX j x) (patchY j y)) := by
  let g0 := fun j x y => f0 (patchX j x) (patchY j y)
  let gx := fun j x y => fx (patchX j x) (patchY j y) / gap j
  let gy := fun j x y => fy (patchX j x) (patchY j y) / gap j
  let r := fun j => radius j / gap j
  have hr (j : ℕ) : r j ∈ Icc (0:ℝ) 1 := by
    unfold r
    refine ⟨div_nonneg (radius_pos j).le (gap_pos j).le, (div_le_iff₀ (gap_pos j)).mpr ?_⟩
    simpa using (radius_le j).trans (by linarith [gap_pos j])
  have hp (j : ℕ) : localPair (g0 j) (gx j) (gy j) (r j) = obstruction := by
    have h := hPair j
    rw [physicalPair_affine, coefficientTest, test_pair_physical] at h
    exact mul_left_cancel₀ (mul_pos (gap_pos j) (radius_pos j)).ne' h
  intro h
  apply no_vanishing_coefficients g0 gx gy r hr hp
  intro ε hε
  obtain ⟨J,hJ⟩ := h (ε/4) (by positivity)
  refine ⟨J,fun j hj x hx y hy => ?_⟩
  obtain ⟨h0,hx',hy'⟩ := hJ j hj x hx y hy
  refine ⟨h0.trans (by linarith), ?_, ?_⟩
  · unfold gx
    rw [abs_div, abs_of_pos (gap_pos j)]
    apply (div_le_iff₀ (gap_pos j)).mpr
    nlinarith [mul_le_mul_of_nonneg_left (patch_nu (j:=j) hx hy).2 (show 0 ≤ ε/4 by positivity)]
  · unfold gy
    rw [abs_div, abs_of_pos (gap_pos j)]
    apply (div_le_iff₀ (gap_pos j)).mpr
    nlinarith [mul_le_mul_of_nonneg_left (patch_nu (j:=j) hx hy).2 (show 0 ≤ ε/4 by positivity)]

end ThinBergman
