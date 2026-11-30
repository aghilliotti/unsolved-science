import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

open Filter Set Finset
open scoped BigOperators Topology

namespace FreudEnergy

noncomputable section

/-- The source's quartic field after cancellation of the double root at zero. -/
def classicalField (a x : ℝ) : ℝ := x^4 / 2 + Real.log (x^2 + a) / 2

def classicalSlope (a x : ℝ) : ℝ := 2*x^3 + x/(x^2+a)

theorem classical_derivative (a x : ℝ) (ha : 0 < a) :
    HasDerivAt (classicalField a) (classicalSlope a x) x := by
  have hx : 0 < x^2+a := by positivity
  have h1 := ((hasDerivAt_pow 4 x).div_const 2)
  have h2 := ((hasDerivAt_pow 2 x).add_const a).log (ne_of_gt hx)
  unfold classicalField classicalSlope
  convert h1.add (h2.div_const 2) using 1
  simp only [Nat.reduceSub, Nat.cast_ofNat]
  ring

theorem classical_slope_derivative (a x : ℝ) (ha : 0 < a) :
    HasDerivAt (classicalSlope a) (6*x^2+(a-x^2)/(x^2+a)^2) x := by
  have hx : 0 < x^2+a := by positivity
  have h1 := ((hasDerivAt_pow 3 x).const_mul 2)
  have h2 := (hasDerivAt_id x).div ((hasDerivAt_pow 2 x).add_const a)
    (ne_of_gt hx)
  unfold classicalSlope
  convert h1.add h2 using 1
  · rfl
  · simp only [id_eq, Nat.reduceSub, Nat.cast_ofNat]
    field_simp
    ring

theorem classical_strictly_convex (a : ℝ) (ha : 0 < a) (ha2 : 1 ≤ 6*a^2) :
    StrictConvexOn ℝ univ (classicalField a) := by
  apply strictConvexOn_of_deriv2_pos' convex_univ
  · exact (continuous_iff_continuousAt.mpr fun x => (classical_derivative a x ha).continuousAt).continuousOn
  · intro x hx
    have hfun : deriv (classicalField a) = classicalSlope a :=
      funext fun x => (classical_derivative a x ha).deriv
    change 0 < deriv (deriv (classicalField a)) x
    rw [hfun, (classical_slope_derivative a x ha).deriv]
    have hden : 0 < (x^2+a)^2 := by positivity
    have hsq : a^2 ≤ (x^2+a)^2 := by nlinarith [sq_nonneg x, mul_nonneg ha.le (sq_nonneg x)]
    have hlow : x^2 ≤ 6*x^2*(x^2+a)^2 := by
      have hm := mul_le_mul_of_nonneg_left (ha2.trans (mul_le_mul_of_nonneg_left hsq (by norm_num : (0:ℝ) ≤ 6))) (sq_nonneg x)
      convert hm using 1 <;> ring
    have hpos : -(6*x^2) < (a-x^2)/(x^2+a)^2 := (lt_div_iff₀ hden).2 (by linarith)
    linarith

/-- The sum of two successive recurrence coefficients exceeds the convexity threshold. -/
theorem string_bound (n a b c : ℝ) (hn : 2 ≤ n) (ha : 0 < a) (_hb : 0 ≤ b)
    (hc : 0 ≤ c) (hab : b ≤ a)
    (heqn : n+1 = 4*b*(a+c)) (hc2 : 4*c^2 ≤ n+2) :
    1 < 6*a^2 := by
  by_contra! hsmall
  have hnn : 0 ≤ n+2 := by linarith
  have h1 : 4*a^2 ≤ 2/3 := by linarith
  have h2 : (4*a*c)^2 ≤ (2/3)*(n+2) := by
    calc
      (4*a*c)^2 = (4*a^2)*(4*c^2) := by ring
      _ ≤ (2/3)*(n+2) := mul_le_mul h1 hc2 (by positivity) (by norm_num)
  have h3 : n+1 ≤ 4*a*(a+c) := by
    rw [heqn]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hab (by norm_num)) (by positivity)
  have h4 : n+1/3 ≤ 4*a*c := by nlinarith
  have h5 : (n+1/3)^2 ≤ (4*a*c)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h4) (show 0 ≤ 4*a*c+(n+1/3) by positivity)]
  nlinarith [sq_nonneg (n-2)]

def pairs (n : ℕ) : Finset (Fin n × Fin n) :=
  univ.filter fun p => p.1 < p.2

def gap {n : ℕ} (x : Fin n → ℝ) (p : Fin n × Fin n) : ℝ := x p.2 - x p.1

def energy {n : ℕ} (V : ℝ → ℝ) (x : Fin n → ℝ) : ℝ :=
  (∑ i, V (x i)) - ∑ p ∈ pairs n, Real.log (gap x p)

/-- The gradient equation (2.6) in its equivalent directional finite-sum form. -/
def Critical {n : ℕ} (a : ℝ) (x : Fin n → ℝ) : Prop :=
  ∀ d : Fin n → ℝ, (∑ i, d i * classicalSlope a (x i)) =
      ∑ p ∈ pairs n, gap d p / gap x p

private theorem tangent_field (a x y : ℝ) (ha : 0 < a) (ha2 : 1 ≤ 6*a^2)
    (hxy : x ≠ y) :
    (y-x)*classicalSlope a x < classicalField a y-classicalField a x := by
  have hc := classical_strictly_convex a ha ha2
  rcases lt_or_gt_of_ne hxy with h | h
  · have hh := hc.lt_slope_of_hasDerivAt (Set.mem_univ x) (Set.mem_univ y) h
      (classical_derivative a x ha)
    rw [slope_def_field] at hh
    simpa [mul_comm] using (lt_div_iff₀ (sub_pos.mpr h)).mp hh
  · have hh := hc.slope_lt_of_hasDerivAt (Set.mem_univ y) (Set.mem_univ x) h
      (classical_derivative a x ha)
    rw [slope_def_field] at hh
    nlinarith [(div_lt_iff₀ (sub_pos.mpr h)).mp hh]

private theorem tangent_log (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    Real.log y - Real.log x ≤ (y-x)/x := by
  have hh := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [Real.log_div (ne_of_gt hy) (ne_of_gt hx)] at hh
  convert hh using 1
  field_simp

/-- At every classical critical ordered configuration the exact (n)-particle energy
has a strict global minimum. Ordering only removes permutations. -/
theorem unique_classical_min {n : ℕ} (a : ℝ) (x y : Fin n → ℝ)
    (ha : 0 < a) (ha2 : 1 ≤ 6*a^2) (hx : StrictMono x) (hy : StrictMono y)
    (hcrit : Critical a x) (hxy : x ≠ y) :
    energy (classicalField a) x < energy (classicalField a) y := by
  let d : Fin n → ℝ := fun i => y i-x i
  have hw : ∃ i, x i ≠ y i := by
    by_contra! h
    exact hxy (funext h)
  obtain ⟨i, hi⟩ := hw
  have hterm (j : Fin n) : d j * classicalSlope a (x j) ≤
      classicalField a (y j)-classicalField a (x j) := by
    by_cases h : x j = y j
    · simp [d, h]
    · exact (tangent_field a (x j) (y j) ha ha2 h).le
  have hs : (∑ j, d j * classicalSlope a (x j)) <
      ∑ j, (classicalField a (y j)-classicalField a (x j)) :=
    sum_lt_sum (fun j _ => hterm j) ⟨i, mem_univ _, tangent_field a (x i) (y i) ha ha2 hi⟩
  have hp (p) (h : p ∈ pairs n) : 0 < gap x p ∧ 0 < gap y p := by
    have hl : p.1 < p.2 := (mem_filter.mp h).2
    exact ⟨sub_pos.mpr (hx hl), sub_pos.mpr (hy hl)⟩
  have hpair : (∑ p ∈ pairs n, (Real.log (gap y p)-Real.log (gap x p))) ≤
      ∑ p ∈ pairs n, gap d p / gap x p := by
    apply sum_le_sum
    intro p hm
    have he : gap y p-gap x p = gap d p := by simp [gap, d]; ring
    simpa only [he] using tangent_log _ _ (hp p hm).1 (hp p hm).2
  rw [hcrit d, sum_sub_distrib] at hs
  rw [sum_sub_distrib] at hpair
  unfold energy
  linarith

/-- This is (4.4), since the quartic factors as a positive constant times
`(x-r)(x+r)(x²+b)` and `Real.log` includes the absolute value. -/
def ghostField (r b x : ℝ) : ℝ :=
  x^4/2 + Real.log ((x-r)*(x+r)*(x^2+b)/x^2)/2

def remainder (r b x : ℝ) : ℝ :=
  x^4/2 + (Real.log (x+r)+Real.log (x^2+b)-2*Real.log x)/2

theorem ghost_split (r b x : ℝ) (hb : 0 < b)
    (h1 : x ≠ r) (h2 : x ≠ -r) (h0 : x ≠ 0) :
    ghostField r b x = Real.log (x-r)/2 + remainder r b x := by
  have hp : x^2+b ≠ 0 := by positivity
  have hs : x+r ≠ 0 := by
    intro he
    exact h2 (by linarith)
  unfold ghostField remainder
  rw [Real.log_div (by positivity : (x-r)*(x+r)*(x^2+b) ≠ 0) (pow_ne_zero _ h0),
    Real.log_mul (mul_ne_zero (sub_ne_zero.mpr h1) hs) hp,
    Real.log_mul (sub_ne_zero.mpr h1) hs, Real.log_pow]
  push_cast
  ring

theorem remainder_cont (r b : ℝ) (hr : r ≠ 0) (hb : 0 < b) :
    ContinuousAt (remainder r b) r := by
  have hp : r^2+b ≠ 0 := by positivity
  have hs : r+r ≠ 0 := by
    intro he
    exact hr (by linarith)
  have h1 : ContinuousAt (fun x : ℝ => Real.log (x+r)) r :=
    (continuousAt_id.add continuousAt_const).log hs
  have h2 : ContinuousAt (fun x : ℝ => Real.log (x^2+b)) r :=
    ((continuousAt_id.pow 2).add continuousAt_const).log hp
  have h3 : ContinuousAt (fun x : ℝ => Real.log x) r := continuousAt_id.log hr
  unfold remainder
  fun_prop

theorem log_offset (r : ℝ) :
    Tendsto (fun x : ℝ => Real.log (x-r)/2) (𝓝[≠] r) atBot := by
  have h : Tendsto (fun x : ℝ => x-r) (𝓝[≠] r) (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hcont : ContinuousAt (fun x : ℝ => x-r) r := continuousAt_id.sub continuousAt_const
      have ht : Tendsto (fun x : ℝ => x-r) (𝓝 r) (𝓝 (r-r)) := hcont.tendsto
      simpa only [sub_self] using ht.mono_left (nhdsWithin_le_nhds (s := {r}ᶜ))
    · filter_upwards [self_mem_nhdsWithin (a := r) (s := {r}ᶜ)] with x hx
      simpa only [mem_compl_iff, mem_singleton_iff, sub_eq_zero] using hx
  exact (Real.tendsto_log_nhdsNE_zero.comp h).atBot_div_const (by norm_num)

def replaceOne {n : ℕ} (x : Fin n → ℝ) (i : Fin n) (v : ℝ) : Fin n → ℝ :=
  Function.update x i v

def regular {n : ℕ} (r : ℝ) (x : Fin n → ℝ) : Prop :=
  StrictMono x ∧ ∀ i, x i ≠ 0 ∧ x i ≠ r ∧ x i ≠ -r

theorem continuous_replace {n : ℕ} (x : Fin n → ℝ) (i j : Fin n) :
    Continuous (fun v => replaceOne x i v j) := by
  by_cases h : j = i
  · subst j
    simp only [replaceOne, Function.update_self]
    change Continuous (id : ℝ → ℝ)
    exact continuous_id
  · simpa [replaceOne, h] using (continuous_const : Continuous fun _ : ℝ => x j)

private theorem continuous_sum_at {ι : Type*} (w : Finset ι) (f : ι → ℝ → ℝ) (r : ℝ)
    (h : ∀ i ∈ w, ContinuousAt (f i) r) :
    ContinuousAt (fun v => ∑ i ∈ w, f i v) r := by
  classical
  induction w using Finset.induction_on with
  | empty => simpa using (continuousAt_const : ContinuousAt (fun _ : ℝ => (0:ℝ)) r)
  | insert i w hi ih =>
    simp_rw [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

/-- Move one particle to the same real ghost from either side. The remaining
particles stay fixed and the entire actual pairwise energy tends to `-∞`. -/
theorem energy_to_ghost {n : ℕ} (x : Fin n → ℝ) (i : Fin n) (r b : ℝ)
    (hr : r ≠ 0) (hb : 0 < b) (hordered : StrictMono (replaceOne x i r)) :
    Tendsto (fun v => energy (ghostField r b) (replaceOne x i v)) (𝓝[≠] r) atBot := by
  let S : ℝ → ℝ := fun v => ∑ p ∈ pairs n, Real.log (gap (replaceOne x i v) p)
  have hS : ContinuousAt S r := by
    unfold S
    apply continuous_sum_at
    intro p hp
    have hg : 0 < gap (replaceOne x i r) p := sub_pos.mpr
      (hordered (mem_filter.mp hp).2)
    exact (((continuous_replace x i p.2).sub (continuous_replace x i p.1)).continuousAt).log
      (ne_of_gt hg)
  let c : ℝ := ∑ j ∈ univ.erase i, ghostField r b (x j)
  let R : ℝ → ℝ := fun v => remainder r b v + c - S v
  have hR : ContinuousAt R r := ((remainder_cont r b hr hb).add continuousAt_const).sub hS
  have hlim : Tendsto (fun v => R v + Real.log (v-r)/2) (𝓝[≠] r) atBot :=
    (hR.tendsto.mono_left nhdsWithin_le_nhds).add_atBot (log_offset r)
  apply hlim.congr'
  have hrneg : r ≠ -r := by
    intro he
    exact hr (by linarith)
  filter_upwards [self_mem_nhdsWithin (a := r) (s := {r}ᶜ),
    eventually_ne_nhdsWithin hr, eventually_ne_nhdsWithin hrneg] with v hvr hv0 hvneg
  have hsum : (∑ j, ghostField r b (replaceOne x i v j)) =
      ghostField r b v + c := by
    calc
      _ = ghostField r b (replaceOne x i v i) +
          ∑ j ∈ univ.erase i, ghostField r b (replaceOne x i v j) :=
        (add_sum_erase univ _ (mem_univ i)).symm
      _ = ghostField r b v + c := by
        simp only [replaceOne, Function.update_self, c]
        congr 1
        apply sum_congr rfl
        intro j hj
        rw [Function.update_of_ne (ne_of_mem_erase hj)]
  unfold energy
  rw [hsum, ghost_split r b v hb hvr hvneg hv0]
  unfold R S
  ring

/-- A nearest particle in any interval containing a ghost can reach the ghost's
position without meeting another particle, if the ghost position itself is
temporarily allowed as the limit. -/
theorem nearest_has_clear_segment {n : ℕ} (x : Fin n → ℝ) (hx : StrictMono x)
    (r : ℝ) (J : Set ℝ) (hJ : Set.OrdConnected J) (hrJ : r ∈ J)
    (hsing : ∀ i, x i ≠ r) (hn : ∃ j, x j ∈ J) :
    ∃ i, x i ∈ J ∧ StrictMono (replaceOne x i r) := by
  classical
  let w : Finset (Fin n) := univ.filter fun j => x j ∈ J
  have hw : w.Nonempty := by
    obtain ⟨j, hj⟩ := hn
    exact ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩
  obtain ⟨i, hi, hn⟩ := w.exists_min_image (fun j => |x j-r|) hw
  have hiJ : x i ∈ J := (mem_filter.mp hi).2
  refine ⟨i, hiJ, ?_⟩
  intro j k hjk
  rcases eq_or_ne j i with rfl | hji
  · have hki : k ≠ j := (ne_of_lt hjk).symm
    simp only [replaceOne, Function.update_self, Function.update_of_ne hki]
    by_contra! he
    have hkr : x k < r := lt_of_le_of_ne he (hsing k)
    have hki' := hx hjk
    have hkJ : x k ∈ J := hJ.out hiJ hrJ ⟨hki'.le, hkr.le⟩
    have habs := hn k (mem_filter.mpr ⟨mem_univ _, hkJ⟩)
    rw [abs_of_neg (sub_neg.mpr (hki'.trans hkr)), abs_of_neg (sub_neg.mpr hkr)] at habs
    linarith
  · rcases eq_or_ne k i with rfl | hki
    · simp only [replaceOne, Function.update_self, Function.update_of_ne hji]
      by_contra! he
      have hjr : r < x j := lt_of_le_of_ne he (hsing j).symm
      have hji' := hx hjk
      have hjJ : x j ∈ J := hJ.out hrJ hiJ ⟨hjr.le, hji'.le⟩
      have habs := hn j (mem_filter.mpr ⟨mem_univ _, hjJ⟩)
      rw [abs_of_pos (sub_pos.mpr (hjr.trans hji')), abs_of_pos (sub_pos.mpr hjr)] at habs
      linarith
    · simpa [replaceOne, Function.update_of_ne hji, Function.update_of_ne hki] using hx hjk

theorem eventually_regular_replace {n : ℕ} (x : Fin n → ℝ) (i : Fin n) (r : ℝ)
    (hr : r ≠ 0) (hx : regular r x) (hordered : StrictMono (replaceOne x i r)) :
    ∀ᶠ v in 𝓝[≠] r, regular r (replaceOne x i v) := by
  have hp : ∀ p ∈ pairs n, ∀ᶠ v in 𝓝[≠] r, 0 < gap (replaceOne x i v) p := by
    intro p h
    have hg : 0 < gap (replaceOne x i r) p :=
      sub_pos.mpr (hordered (mem_filter.mp h).2)
    exact nhdsWithin_le_nhds ((isOpen_lt (by fun_prop)
      ((continuous_replace x i p.2).sub (continuous_replace x i p.1))).mem_nhds hg)
  have hrr : r ≠ -r := fun h => hr (by linarith)
  filter_upwards [(eventually_all_finset (pairs n)).2 hp,
    self_mem_nhdsWithin (a := r) (s := {r}ᶜ), eventually_ne_nhdsWithin hr,
    eventually_ne_nhdsWithin hrr] with v hv hn h0 hneg
  refine ⟨?_, ?_⟩
  · intro j k hjk
    exact sub_pos.mp (hv (j,k) (mem_filter.mpr ⟨mem_univ _, hjk⟩))
  · intro j
    by_cases hj : j = i
    · subst j
      simpa [replaceOne] using And.intro h0 (And.intro hn hneg)
    · simpa [replaceOne, hj] using hx.2 j

private theorem find_smaller_between (f : ℝ → ℝ) (p : ℝ → Prop) (a r L : ℝ)
    (har : a ≠ r) (hlim : Tendsto f (𝓝[≠] r) atBot)
    (hp : ∀ᶠ v in 𝓝[≠] r, p v) :
    ∃ v ∈ uIoo a r, p v ∧ f v < L := by
  have hE : ∀ᶠ v in 𝓝[≠] r, p v ∧ f v < L :=
    hp.and (hlim.eventually (eventually_lt_atBot L))
  rcases lt_or_gt_of_ne har with h | h
  · have hle : 𝓝[<] r ≤ 𝓝[≠] r := nhdsWithin_mono _ (fun z hz => ne_of_lt hz)
    have hI : ∀ᶠ v in 𝓝[<] r, v ∈ uIoo a r := by
      rw [uIoo_of_lt h]
      filter_upwards [nhdsWithin_le_nhds (eventually_gt_nhds h),
        self_mem_nhdsWithin (a := r) (s := Iio r)] with v hl hr
      exact ⟨hl, hr⟩
    obtain ⟨v, hv, hv'⟩ := (hI.and (hE.filter_mono hle)).exists
    exact ⟨v, hv, hv'⟩
  · have hle : 𝓝[>] r ≤ 𝓝[≠] r := nhdsWithin_mono _ (fun z hz => ne_of_gt hz)
    have hI : ∀ᶠ v in 𝓝[>] r, v ∈ uIoo a r := by
      rw [uIoo_of_gt h]
      filter_upwards [self_mem_nhdsWithin (a := r) (s := Ioi r),
        nhdsWithin_le_nhds (eventually_lt_nhds h)] with v hl hr
      exact ⟨hl, hr⟩
    obtain ⟨v, hv, hv'⟩ := (hI.and (hE.filter_mono hle)).exists
    exact ⟨v, hv, hv'⟩

theorem ghostField_neg (r b : ℝ) : ghostField (-r) b = ghostField r b := by
  funext x
  simp only [ghostField, sub_neg_eq_add, ← sub_eq_add_neg, mul_comm (x+r) (x-r)]

theorem regular_neg {n : ℕ} (r : ℝ) (x : Fin n → ℝ) :
    regular (-r) x ↔ regular r x := by
  simp only [regular, neg_neg]
  constructor
  · intro h
    exact ⟨h.1, fun i => ⟨(h.2 i).1, (h.2 i).2.2, (h.2 i).2.1⟩⟩
  · intro h
    exact ⟨h.1, fun i => ⟨(h.2 i).1, (h.2 i).2.2, (h.2 i).2.1⟩⟩

/-- A single coordinate suffices for arbitrarily large decreases from every
admissible configuration. It moves toward a ghost on its own side of zero. -/
theorem no_nash_with_ghosts {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) (r b : ℝ)
    (hr : 0 < r) (hb : 0 < b) (hx : regular r x) :
    ∃ i : Fin n, ∃ a : ℝ, (a = r ∨ a = -r) ∧ (0 < a ↔ 0 < x i) ∧
      ∀ L : ℝ, ∃ v ∈ uIoo (x i) a,
        regular r (replaceOne x i v) ∧ energy (ghostField r b) (replaceOne x i v) < L := by
  let first : Fin n := ⟨0, hn⟩
  have hpos (a : ℝ) (J : Set ℝ) (hJ : Set.OrdConnected J)
      (haJ : a ∈ J) (hfJ : x first ∈ J) (ha : a ≠ 0)
      (he : a = r ∨ a = -r)
      (hs : ∀ z ∈ J, (0 < a ↔ 0 < z)) :
      ∃ i : Fin n, (0 < a ↔ 0 < x i) ∧
        ∀ L : ℝ, ∃ v ∈ uIoo (x i) a, regular r (replaceOne x i v) ∧
          energy (ghostField r b) (replaceOne x i v) < L := by
    have hxa : regular a x := by
      rcases he with h | h
      · simpa [h] using hx
      · rwa [h, regular_neg]
    obtain ⟨i, hiJ, hi⟩ :=
      nearest_has_clear_segment x hx.1 a J hJ haJ (fun i => (hxa.2 i).2.1) ⟨first, hfJ⟩
    refine ⟨i, hs (x i) hiJ, fun L => ?_⟩
    have hreg := eventually_regular_replace x i a ha hxa hi
    have hlim := energy_to_ghost x i a b ha hb hi
    rcases he with h | h
    · subst a
      exact find_smaller_between _ _ (x i) r L (hxa.2 i).2.1 hlim hreg
    · subst a
      simpa only [regular_neg, ghostField_neg] using
        find_smaller_between _ _ (x i) (-r) L (hxa.2 i).2.1 hlim hreg
  rcases lt_or_gt_of_ne (hx.2 first).1 with hf | hf
  · obtain ⟨i, hi, h⟩ := hpos (-r) (Iio 0) ordConnected_Iio (by simpa using neg_lt_zero.mpr hr)
      hf (neg_ne_zero.mpr hr.ne') (Or.inr rfl)
      (fun z hz => by simp [not_lt.mpr hr.le, not_lt.mpr (le_of_lt (show z < 0 from hz))])
    exact ⟨i, -r, Or.inr rfl, hi, h⟩
  · obtain ⟨i, hi, h⟩ := hpos r (Ioi 0) ordConnected_Ioi hr hf hr.ne' (Or.inl rfl)
      (fun z hz => by simp [hr, show 0 < z from hz])
    exact ⟨i, r, Or.inl rfl, hi, h⟩

/-- Direct finite certificate for the recurrence-to-convexity bridge. The
string equation and the degree-one moment bound are published inputs. -/
theorem classical_recurrence_convex (β : ℕ → ℝ) (hzero : β 0 = 0)
    (hpos : ∀ j, 0 < j → 0 < β j) (hone : β 1 < 1/2)
    (hstring : ∀ j : ℕ, 0 < j →
      (j:ℝ) = 4*β j*(β (j-1)+β j+β (j+1)))
    (n : ℕ) (hn : 0 < n) : 1 < 6*(β n+β (n+1))^2 := by
  have hβ : ∀ j, 0 ≤ β j := by
    intro j
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp [hzero]
    · exact (hpos j hj).le
  rcases eq_or_ne n 1 with rfl | hn1
  · have h := hstring 1 (by decide)
    norm_num [hzero] at h
    have ha : 0 ≤ β 1 + β 2 := add_nonneg (hβ 1) (hβ 2)
    have hm := mul_lt_mul_of_pos_right hone (show 0 < β 1 + β 2 by
      exact add_pos (hpos 1 (by decide)) (hpos 2 (by decide)))
    have hhalf : 1/2 < β 1+β 2 := by linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hhalf.le) (add_nonneg ha (by norm_num : (0:ℝ) ≤ 1/2))]
  · have htwo : 2 ≤ n := by omega
    have h := hstring (n+1) (by omega)
    push_cast at h
    change (n:ℝ)+1 = 4 * β (n+1) * (β n + β (n+1) + β (n+2)) at h
    have h' := hstring (n+2) (by omega)
    push_cast at h'
    have hnext : 4 * β (n+2)^2 ≤ (n:ℝ)+2 := by
      rw [h']
      have hh : β (n+2) ≤ β (n+1)+β (n+2)+β (n+2+1) :=
        by linarith [hβ (n+1), hβ (n+2+1)]
      simpa only [pow_two, mul_assoc] using
        mul_le_mul_of_nonneg_left hh (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (hβ (n+2)))
    exact string_bound n (β n+β (n+1)) (β (n+1)) (β (n+2)) (by exact_mod_cast htwo)
      (add_pos (hpos n hn) (hpos (n+1) (by omega))) (hβ (n+1)) (hβ (n+2))
      (by linarith [hβ n]) h hnext

theorem positive_quartic_factors (a c : ℝ) (ha : 0 < a) (hc : 0 < c) :
    ∃ r b : ℝ, 0 < r ∧ 0 < b ∧
      ∀ x : ℝ, 4*x^4+4*a*x^2-c = 4*((x-r)*(x+r)*(x^2+b)) := by
  let s := Real.sqrt (a^2+c)
  have hss : s^2 = a^2+c := Real.sq_sqrt (by positivity)
  have hs : a < s := by
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (add_nonneg ha.le hs0)]
  let r := Real.sqrt ((s-a)/2)
  let b := (s+a)/2
  have hr2 : r^2 = (s-a)/2 := Real.sq_sqrt (by linarith)
  have hb : 0 < b := by dsimp [b]; linarith
  have hr : 0 < r := Real.sqrt_pos.2 (by linarith)
  have hsub : b-r^2 = a := by dsimp [b]; rw [hr2]; ring
  have hmul : 4*(r^2*b) = c := by dsimp [b]; rw [hr2]; nlinarith
  refine ⟨r, b, hr, hb, fun x => ?_⟩
  calc
    _ = 4*x^4+4*(b-r^2)*x^2-4*(r^2*b) := by rw [hsub, hmul]
    _ = _ := by ring

def rawField (a c x : ℝ) : ℝ :=
  x^4/2 + Real.log ((4*x^4+4*a*x^2-c)/x^2)/2

theorem rawField_eq {a c r b x : ℝ} (hb : 0 < b)
    (hfactor : 4*x^4+4*a*x^2-c = 4*((x-r)*(x+r)*(x^2+b)))
    (h0 : x ≠ 0) (h1 : x ≠ r) (h2 : x ≠ -r) :
    rawField a c x = ghostField r b x + Real.log 4 / 2 := by
  have hxb : x^2+b ≠ 0 := by positivity
  have hxr : x+r ≠ 0 := by
    intro he
    exact h2 (by linarith)
  have hprod : (x-r)*(x+r)*(x^2+b)/x^2 ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr h1) hxr) hxb) (pow_ne_zero _ h0)
  unfold rawField ghostField
  rw [hfactor, mul_div_assoc, Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) hprod]
  ring

theorem source_energy_eq {n : ℕ} {a c r b : ℝ} (hb : 0 < b)
    (hfactor : ∀ x : ℝ, 4*x^4+4*a*x^2-c = 4*((x-r)*(x+r)*(x^2+b)))
    (x : Fin n → ℝ) (hx : regular r x) :
    energy (rawField a c) x = energy (ghostField r b) x+n*(Real.log 4/2) := by
  unfold energy
  rw [show (∑ i, rawField a c (x i)) = ∑ i, (ghostField r b (x i)+Real.log 4/2) from
    sum_congr rfl (fun i _ =>
      rawField_eq hb (hfactor _) (hx.2 i).1 (hx.2 i).2.1 (hx.2 i).2.2)]
  simp only [sum_add_distrib, sum_const, card_fin, nsmul_eq_mul]
  ring

/-- The source's quartic coefficient form, including its additive constant.
Every admissible configuration fails the one-coordinate Nash test. -/
theorem source_even_energy_unbounded {n : ℕ} (hn : 0 < n) (a c : ℝ)
    (ha : 0 < a) (hc : 0 < c) :
    ∃ r > 0, ∀ x : Fin n → ℝ, regular r x →
      ∃ i : Fin n, ∃ g : ℝ, (g = r ∨ g = -r) ∧ (0 < g ↔ 0 < x i) ∧
        ∀ L : ℝ, ∃ v ∈ uIoo (x i) g,
          regular r (replaceOne x i v) ∧ energy (rawField a c) (replaceOne x i v) < L := by
  obtain ⟨r, b, hr, hb, hf⟩ := positive_quartic_factors a c ha hc
  refine ⟨r, hr, fun x hx => ?_⟩
  obtain ⟨i, g, hg, hsign, ho⟩ := no_nash_with_ghosts hn x r b hr hb hx
  refine ⟨i, g, hg, hsign, fun L => ?_⟩
  obtain ⟨v, hv, hreg, h⟩ := ho (L - n*(Real.log 4/2))
  refine ⟨v, hv, hreg, ?_⟩
  rw [source_energy_eq hb hf _ hreg]
  linarith

/-- Eq. (2.6) written coordinate by coordinate. The diagonal summand is zero in
Lean's field convention, equivalent to omitting it. -/
def CoordinateCritical {n : ℕ} (a : ℝ) (x : Fin n → ℝ) : Prop :=
  ∀ i, classicalSlope a (x i) = ∑ j, 1/(x i-x j)

theorem directional_of_coordinate {n : ℕ} (a : ℝ) (x : Fin n → ℝ)
    (h : CoordinateCritical a x) : Critical a x := by
  intro d
  let A : Fin n → Fin n → ℝ := fun i j => if i < j then d j/(x j-x i) else 0
  let B : Fin n → Fin n → ℝ := fun i j => if i < j then d i/(x i-x j) else 0
  have hpair (i j : Fin n) :
      (if i < j then gap d (i,j)/gap x (i,j) else 0) = A i j+B i j := by
    by_cases hij : i < j
    · simp only [hij, ite_true, A, B, gap, sub_div]
      rw [show x i-x j = -(x j-x i) by ring, div_neg, sub_eq_add_neg]
    · simp [hij, A, B]
  have hz : (∑ p ∈ pairs n, gap d p / gap x p) =
      (∑ i, ∑ j, (A i j + B i j)) := by
    unfold pairs
    rw [sum_filter, ← univ_product_univ, sum_product]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => hpair i j
  rw [hz]
  simp_rw [sum_add_distrib]
  rw [sum_comm (f := A)]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rw [h j, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rcases lt_trichotomy i j with ht | ht | ht
  · simp [A, B, ht, not_lt.mpr ht.le, div_eq_mul_inv]
  · subst i
    simp [A, B]
  · simp [A, B, ht, not_lt.mpr ht.le, div_eq_mul_inv]

/-- The positive branch with the published classical Freud string and critical
equations as inputs. Includes all positive degrees. -/
theorem source_classical_min (β : ℕ → ℝ) (hzero : β 0 = 0)
    (hpos : ∀ j, 0 < j → 0 < β j) (hone : β 1 < 1/2)
    (hstring : ∀ j : ℕ, 0 < j →
      (j:ℝ) = 4*β j*(β (j-1)+β j+β (j+1)))
    (n : ℕ) (hn : 0 < n) (x : Fin n → ℝ) (hx : StrictMono x)
    (hcrit : CoordinateCritical (β n+β (n+1)) x) :
    ∀ y : Fin n → ℝ, StrictMono y → x ≠ y →
      energy (classicalField (β n+β (n+1))) x <
        energy (classicalField (β n+β (n+1))) y := by
  intro y hy hxy
  apply unique_classical_min _ _ _ _ _ hx hy (directional_of_coordinate _ _ hcrit) hxy
  · exact add_pos (hpos n hn) (hpos (n+1) (by omega))
  · exact (classical_recurrence_convex β hzero hpos hone hstring n hn).le

/-- The global infimum is \(-\infty\) in the even case, in addition to the
stronger one-particle result for each existing configuration. -/
theorem source_even_no_lower_bound {n : ℕ} (hn : 0 < n) (a c : ℝ)
    (ha : 0 < a) (hc : 0 < c) :
    ∃ r > 0, ∀ L : ℝ, ∃ y : Fin n → ℝ,
      regular r y ∧ energy (rawField a c) y < L := by
  obtain ⟨r, hr, h⟩ := source_even_energy_unbounded (n := n) hn a c ha hc
  refine ⟨r, hr, fun L => ?_⟩
  let x : Fin n → ℝ := fun i => r+(i.val:ℝ)+1
  have hreg : regular r x := by
    constructor
    · intro i j hij
      have hd : (i.val:ℝ) < j.val := by exact_mod_cast hij
      dsimp [x]
      linarith
    · intro i
      have hi : (0:ℝ) ≤ i.val := by positivity
      dsimp [x]
      exact ⟨by linarith, by linarith, by linarith⟩
  obtain ⟨i, g, _, _, hbound⟩ := h x hreg
  obtain ⟨v, _, hv, hL⟩ := hbound L
  exact ⟨replaceOne x i v, hv, hL⟩

end

end FreudEnergy

#print axioms FreudEnergy.source_classical_min
#print axioms FreudEnergy.source_even_energy_unbounded
#print axioms FreudEnergy.source_even_no_lower_bound
