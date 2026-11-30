import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Data.Multiset.Replicate
import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Topology.UniformSpace.OfCompactT2

open Set Polynomial Filter MeasureTheory
open scoped Topology Uniformity

namespace GapObstruction

theorem finite_fiber (p : ℂ[X]) (hp : 0 < p.natDegree) (a : ℂ) :
    {z | p.eval z = a}.Finite := by
  have hne : p - C a ≠ 0 := by
    intro h
    have := congrArg natDegree h
    rw [natDegree_sub_C, natDegree_zero] at this
    omega
  simpa [Polynomial.IsRoot, sub_eq_zero] using finite_setOfPred_isRoot hne

theorem regular_level_another_root (p : ℂ[X]) (hp : 2 ≤ p.natDegree) (x : ℂ)
    (hx : p.derivative.eval x ≠ 0) :
    ∃ y, y ≠ x ∧ p.eval y = p.eval x := by
  classical
  by_contra! h
  let q := p - C (p.eval x)
  have hqdeg : q.natDegree = p.natDegree := natDegree_sub_C
  have hq : q ≠ 0 := by
    intro hq
    rw [hq, natDegree_zero] at hqdeg
    omega
  have hr : q.roots = Multiset.replicate q.roots.card x := by
    apply Multiset.eq_replicate_of_mem
    intro y hy
    by_contra hne
    apply h y hne
    have hy' := (mem_roots hq).mp hy
    simpa [q, Polynomial.IsRoot, sub_eq_zero] using hy'
  have hfact : q = C q.leadingCoeff * (X - C x) ^ q.natDegree := by
    conv_lhs => rw [(IsAlgClosed.splits q).eq_prod_roots]
    rw [hr, Multiset.map_replicate, Multiset.prod_replicate, ← (IsAlgClosed.splits q).natDegree_eq_card_roots]
  have hder : q.derivative = p.derivative := by simp [q]
  have hpred : q.natDegree - 1 ≠ 0 := by omega
  apply hx
  rw [← hder, hfact, derivative_C_mul, derivative_pow]
  simp [hpred]

/-- The real derivative of the rescaled Green pullback on the open exterior. -/
theorem pullback_derivative
    (p : ℂ[X]) (K : Set ℂ) (hclosed : IsClosed K) (g h : ℂ → ℝ)
    (hvalues : ∀ z ∉ K, g z = h (p.eval z) / p.natDegree)
    (z : ℂ) (hz : z ∉ K) (hdiff : DifferentiableAt ℝ h (p.eval z)) :
    fderiv ℝ g z =
      ((↑p.natDegree : ℝ)⁻¹ • fderiv ℝ h (p.eval z)) ∘SL
        (ContinuousLinearMap.toSpanSingleton ℂ (p.derivative.eval z)).restrictScalars ℝ := by
  have hpoly := (p.hasDerivAt z).hasFDerivAt.restrictScalars ℝ
  have hscaled := hdiff.hasFDerivAt.const_smul (↑p.natDegree : ℝ)⁻¹
  apply HasFDerivAt.fderiv
  apply (hscaled.comp z hpoly).congr_of_eventuallyEq
  filter_upwards [hclosed.isOpen_compl.mem_nhds hz] with w hw
  change g w = (↑p.natDegree : ℝ)⁻¹ * h (p.eval w)
  rw [hvalues w hw, div_eq_inv_mul]

/-- A polynomial pullback cannot have infinitely many exterior stationary points
with pairwise distinct values. The hypotheses are the actual pullback identity
and differentiability of the tail function on its exterior. -/
theorem no_polynomial_pullback
    (p : ℂ[X]) (hp : 2 ≤ p.natDegree)
    (K L : Set ℂ) (hclosed : IsClosed K) (g h : ℂ → ℝ)
    (hset : K = p.eval ⁻¹' L)
    (hvalues : ∀ z ∉ K, g z = h (p.eval z) / p.natDegree)
    (hdiff : ∀ w ∉ L, DifferentiableAt ℝ h w)
    (hstationary : {z | z ∉ K ∧ fderiv ℝ g z = 0}.Infinite)
    (hunique : ∀ x y, x ∉ K → y ∉ K → fderiv ℝ g x = 0 → fderiv ℝ g y = 0 →
      g x = g y → x = y) :
    False := by
  have hdeg : 0 < p.natDegree := by omega
  have hder : p.derivative ≠ 0 := derivative_ne_zero.mpr (by omega)
  have hcritical : {z | p.derivative.eval z = 0}.Finite :=
    finite_setOfPred_isRoot hder
  let bad := p.eval '' {z | p.derivative.eval z = 0}
  have hbad : bad.Finite := hcritical.image _
  have hbadpre : (p.eval ⁻¹' bad).Finite := by
    rw [← biUnion_preimage_singleton]
    exact hbad.biUnion fun a _ => finite_fiber p hdeg a
  obtain ⟨x, hx, hxb⟩ := hstationary.exists_notMem_finset hbadpre.toFinset
  have hxc : p.eval x ∉ bad := by simpa using hxb
  have hxder : p.derivative.eval x ≠ 0 := fun hzero =>
    hxc ⟨x, hzero, rfl⟩
  obtain ⟨y, hyne, hy⟩ := regular_level_another_root p hp x hxder
  have hxoutside : p.eval x ∉ L := by
    simpa [hset] using hx.1
  have hyoutside : y ∉ K := by
    rw [hset, mem_preimage, hy]
    exact hxoutside
  have hDx := pullback_derivative p K hclosed g h hvalues x hx.1 (hdiff _ hxoutside)
  rw [hx.2] at hDx
  have ht : (↑p.natDegree : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))
  have htail : fderiv ℝ h (p.eval x) = 0 := by
    ext v
    have hzero := congrArg (fun f : ℂ →L[ℝ] ℝ => f (v / p.derivative.eval x)) hDx
    have hc : v / p.derivative.eval x * p.derivative.eval x = v := div_mul_cancel₀ v hxder
    simpa [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, hc, ht, eq_comm (a := (0 : ℝ))]
      using hzero
  have hyzero := pullback_derivative p K hclosed g h hvalues y hyoutside (hdiff _ (hy ▸ hxoutside))
  rw [hy, htail, smul_zero, ContinuousLinearMap.zero_comp] at hyzero
  have hyval : g x = g y := by rw [hvalues x hx.1, hvalues y hyoutside, hy]
  exact hyne (hunique x y hx.1 hyoutside hx.2 hyzero hyval).symm

/-- The dyadic slit heights give infinitely many stationary points and
a single point at each stationary height. -/
theorem dyadic_comb_stationary_data
    (K : Set ℂ) (g : ℂ → ℝ) (critical : ℕ → ℂ)
    (hcritical : ∀ z, z ∉ K ∧ fderiv ℝ g z = 0 ↔ ∃ j, critical j = z)
    (hheight : ∀ j, g (critical j) = (1 / 2 : ℝ) ^ (j + 1)) :
    {z | z ∉ K ∧ fderiv ℝ g z = 0}.Infinite ∧
    Set.InjOn g {z | z ∉ K ∧ fderiv ℝ g z = 0} := by
  have hinj : Function.Injective (fun j : ℕ => (1 / 2 : ℝ) ^ (j + 1)) := by
    intro i j heq
    have h := pow_right_injective₀ (show (0 : ℝ) < 1 / 2 by norm_num)
      (show (1 / 2 : ℝ) ≠ 1 by norm_num) heq
    omega
  have hcriticalInj : Function.Injective critical := by
    intro i j hij
    exact hinj ((hheight i).symm.trans ((congrArg g hij).trans (hheight j)))
  have hrange : {z | z ∉ K ∧ fderiv ℝ g z = 0} = range critical := by
    ext z
    exact hcritical z
  constructor
  · rw [hrange]
    exact infinite_range_of_injective hcriticalInj
  · intro x hx y hy heq
    obtain ⟨i, rfl⟩ := (hcritical x).mp hx
    obtain ⟨j, rfl⟩ := (hcritical y).mp hy
    rw [hheight, hheight] at heq
    exact congrArg critical (hinj heq)

/-- The normalized slit abscissas are rational, indexed from zero. -/
theorem dyadic_comb_gap_labels (j : ℕ) :
    ∃ q : ℚ, (q : ℝ) = (1 / 2 : ℝ) ^ (j + 2) := by
  refine ⟨(1 / 2 : ℚ) ^ (j + 2), ?_⟩
  push_cast
  rfl

/-- The logarithmic energy kernel. On the diagonal its value is immaterial
for a nonatomic probability measure. -/
noncomputable def logKernel (xy : ℝ × ℝ) : ℝ := -Real.log |xy.1 - xy.2|

def FiniteEnergyProbability (E : Set ℝ) (μ : Measure ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ NoAtoms μ ∧ μ Eᶜ = 0 ∧ Integrable logKernel (μ.prod μ)

def Nonpolar (E : Set ℝ) : Prop := ∃ μ, FiniteEnergyProbability E μ

def Equilibrium (E : Set ℝ) (μ : Measure ℝ) : Prop :=
  FiniteEnergyProbability E μ ∧
    ∀ ν, FiniteEnergyProbability E ν →
      ∫ xy, logKernel xy ∂(μ.prod μ) ≤ ∫ xy, logKernel xy ∂(ν.prod ν)

def complexCopy (E : Set ℝ) : Set ℂ := Complex.ofReal '' E

/-- Green function with pole at infinity for a regular full compact set.
The positive harmonic function on the exterior has logarithmic coefficient one. -/
def RegularGreen (K : Set ℂ) (g : ℂ → ℝ) : Prop :=
  Continuous g ∧ (∀ z ∈ K, g z = 0) ∧
  (∀ z ∉ K, 0 < g z) ∧ InnerProductSpace.HarmonicOnNhd g Kᶜ ∧
  ∃ c : ℝ, Tendsto (fun z : ℂ => g z - Real.log ‖z‖) (cocompact ℂ) (𝓝 c)

/-- The data of the compact real comb correspondence in Eremenko–Yuditskii
§4 and Volberg–Yuditskii §§1.2 and 2.1. The hull is affinely normalized
to [0,1]. A slit at -πω(j) corresponds to right equilibrium mass ω(j). -/
structure CombRealization (ω height : ℕ → ℝ) where
  E : Set ℝ
  compact : IsCompact E
  hull : E ⊆ Icc 0 1
  zero_mem : 0 ∈ E
  one_mem : 1 ∈ E
  μ : Measure ℝ
  equilibrium : Equilibrium E μ
  green : ℂ → ℝ
  regular : RegularGreen (complexCopy E) green
  left : ℕ → ℝ
  right : ℕ → ℝ
  gaps : Icc (0 : ℝ) 1 \ E = ⋃ j, Ioo (left j) (right j)
  gap_mass : ∀ j x, x ∈ Ioo (left j) (right j) → μ.real (Ioi x) = ω j
  tip : ℕ → ℂ
  stationary : ∀ z, z ∉ complexCopy E ∧ fderiv ℝ green z = 0 ↔ ∃ j, tip j = z
  tip_height : ∀ j, green (tip j) = height j

/-- Published real comb realization, with the gap and critical-point
identifications. It enters the checked specialization as an explicit theorem
parameter. The cited construction permits any distinct frequencies in (0,1)
and positive summable slit heights. -/
def CombCorrespondence : Prop :=
  ∀ ω height : ℕ → ℝ, Function.Injective ω → (∀ j, ω j ∈ Ioo (0 : ℝ) 1) →
    (∀ j, 0 < height j) → Summable height → Nonempty (CombRealization ω height)

/-- Published Green transformation for polynomial inverse images of compact
sets (Christiansen–Eichinger–Rubin, §1, equation (1.11)). Only the exterior pullback and exterior
differentiability of the target Green function are used below. -/
def GreenPullback : Prop :=
  ∀ (E : Set ℝ) (g : ℂ → ℝ), IsCompact E → Nonpolar E → RegularGreen (complexCopy E) g →
    ∀ (p : ℂ[X]) (L : Set ℂ), 2 ≤ p.natDegree → IsCompact L →
      complexCopy E = p.eval ⁻¹' L →
      ∃ h : ℂ → ℝ, (∀ z ∉ complexCopy E, g z = h (p.eval z) / p.natDegree) ∧
        (∀ w ∉ L, DifferentiableAt ℝ h w)

noncomputable def slitHeight (j : ℕ) : ℝ := (1 / 2 : ℝ) ^ (j + 1)

noncomputable def slitFrequency (j : ℕ) : ℝ := 1 - (1 / 2 : ℝ) ^ (j + 2)

theorem slit_frequency_injective : Function.Injective slitFrequency := by
  intro i j h
  unfold slitFrequency at h
  have hp : (1 / 2 : ℝ) ^ (i + 2) = (1 / 2 : ℝ) ^ (j + 2) := by linarith
  have hi := pow_right_injective₀ (show (0 : ℝ) < 1 / 2 by norm_num)
    (show (1 / 2 : ℝ) ≠ 1 by norm_num) hp
  omega

theorem slit_frequency_bounds (j : ℕ) : slitFrequency j ∈ Ioo (0 : ℝ) 1 := by
  have hp : (0 : ℝ) < (1 / 2) ^ (j + 2) := by positivity
  have hu : (1 / 2 : ℝ) ^ (j + 2) < 1 :=
    pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  exact ⟨by unfold slitFrequency; linarith, by unfold slitFrequency; linarith⟩

theorem slit_height_summable : Summable slitHeight :=
  (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (by norm_num) (by norm_num))

theorem dyadic_comb_realization (comb : CombCorrespondence) :
    Nonempty (CombRealization slitFrequency slitHeight) :=
  comb _ _ slit_frequency_injective slit_frequency_bounds
    (fun j => pow_pos (by norm_num) _) slit_height_summable

theorem CombRealization.rational_gap_masses
    (r : CombRealization slitFrequency slitHeight) :
    ∀ x ∉ r.E, ∃ q : ℚ, (q : ℝ) = r.μ.real (Icc 0 x) := by
  intro x hx
  have := r.equilibrium.1.1
  have hnull : r.μ.real r.Eᶜ = 0 := by
    rw [measureReal_def, r.equilibrium.1.2.2.1, ENNReal.toReal_zero]
  rcases lt_or_ge x 0 with hbelow | habove
  · refine ⟨0, ?_⟩
    rw [Icc_eq_empty (not_le.mpr hbelow)]
    simp
  have hleft : r.μ.real (Icc 0 x) = r.μ.real (Iic x) := by
    have hsubset : Iic x \ Ici (0 : ℝ) ⊆ r.Eᶜ := by
      intro y hy hyK
      exact hy.2 (r.hull hyK).1
    have hzero := measureReal_mono_null hsubset hnull
    have hsplit := measureReal_inter_add_sdiff₀ (μ := r.μ) (s := Iic x)
      (measurableSet_Ici : MeasurableSet (Ici (0 : ℝ))).nullMeasurableSet
    have hinter : Iic x ∩ Ici (0 : ℝ) = Icc 0 x := by ext y; simp [and_comm]
    rwa [hinter, hzero, add_zero] at hsplit
  rcases le_or_gt x 1 with hinside | houtside
  · have hxg : x ∈ Icc (0 : ℝ) 1 \ r.E := ⟨⟨habove, hinside⟩, hx⟩
    rw [r.gaps, mem_iUnion] at hxg
    obtain ⟨j, hj⟩ := hxg
    have hmass := measureReal_add_measureReal_compl (μ := r.μ)
      (measurableSet_Iic : MeasurableSet (Iic x))
    rw [compl_Iic, r.gap_mass j x hj, probReal_univ] at hmass
    obtain ⟨q, hq⟩ := dyadic_comb_gap_labels j
    refine ⟨q, ?_⟩
    rw [hq, hleft]
    unfold slitFrequency at hmass
    linarith
  · have hsubset : Ioi x ⊆ r.Eᶜ := by
      intro y hy hyK
      exact (not_lt_of_ge (r.hull hyK).2) (houtside.trans hy)
    have hzero := measureReal_mono_null hsubset hnull
    have hmass := measureReal_add_measureReal_compl (μ := r.μ)
      (measurableSet_Iic : MeasurableSet (Iic x))
    rw [compl_Iic, hzero, add_zero, probReal_univ] at hmass
    exact ⟨1, by simpa [hleft] using hmass.symm⟩

theorem CombRealization.no_nonlinear_preimage
    (r : CombRealization slitFrequency slitHeight) (pullback : GreenPullback) :
    ∀ (p : ℂ[X]) (L : Set ℂ), 2 ≤ p.natDegree → IsCompact L →
      complexCopy r.E ≠ p.eval ⁻¹' L := by
  intro p L hp hL heq
  obtain ⟨h, hvalues, hdiff⟩ :=
    pullback r.E r.green r.compact ⟨r.μ, r.equilibrium.1⟩ r.regular p L hp hL heq
  have hK : IsCompact (complexCopy r.E) := r.compact.image Complex.continuous_ofReal
  obtain ⟨hinfinite, hinjective⟩ :=
    dyadic_comb_stationary_data _ r.green r.tip r.stationary r.tip_height
  exact no_polynomial_pullback p hp _ L hK.isClosed r.green h heq hvalues hdiff hinfinite
    (fun _ _ hx hy hxd hyd heq' => hinjective ⟨hx, hxd⟩ ⟨hy, hyd⟩ heq')

/-- The n-fold composition, with stage zero the identity. -/
def composition (f : ℕ → ℂ[X]) : ℕ → ℂ → ℂ
  | 0 => id
  | n + 1 => (f n).eval ∘ composition f n

theorem composition_first (f : ℕ → ℂ[X]) (n : ℕ) :
    composition f (n + 1) = composition (fun k => f (k + 1)) n ∘ (f 0).eval := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [composition, ih, composition]
    rfl

theorem CombRealization.no_nested_presentation
    (r : CombRealization slitFrequency slitHeight) (pullback : GreenPullback)
    (f : ℕ → ℂ[X]) (degree : 2 ≤ (f 0).natDegree) :
    complexCopy r.E ≠ ⋂ n, composition f (n + 1) ⁻¹' complexCopy (Icc (-1) 1) := by
  let I := complexCopy (Icc (-1) 1)
  let L := ⋂ n, composition (fun k => f (k + 1)) n ⁻¹' I
  have hI : IsCompact I := isCompact_Icc.image Complex.continuous_ofReal
  have hcont (n : ℕ) : Continuous (composition (fun k => f (k + 1)) n) := by
    induction n with
    | zero => exact continuous_id
    | succ n ih => exact (f (n + 1)).continuous.comp ih
  have hcompact : IsCompact L :=
    hI.of_isClosed_subset (isClosed_iInter fun n => hI.isClosed.preimage (hcont n))
      (fun _ hz => mem_iInter.mp hz 0)
  intro heq
  apply r.no_nonlinear_preimage pullback _ L degree hcompact
  rw [heq]
  ext z
  simp only [L, I, mem_iInter, mem_preimage, composition_first, Function.comp_apply]

section Normality

variable {B : Type*} [UniformSpace B] [T2Space B]

/-- Normality expressed by locally uniform subsequential convergence. For
holomorphic functions into the Riemann sphere, this is Montel normality. -/
def NormalOn (F : ℕ → ℂ → B) (U : Set ℂ) : Prop :=
  ∀ a : ℕ → ℕ, ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ g : ℂ → B,
    TendstoLocallyUniformlyOn (fun n => F (a (σ n))) g atTop U

theorem normalOn_precompose {F : ℕ → ℂ → B} {U : Set ℂ} {p : ℂ → ℂ}
    (hU : IsOpen U) (hc : Continuous p) (ho : IsOpenMap p) :
    NormalOn (fun n => F n ∘ p) U ↔ NormalOn F (p '' U) := by
  constructor
  · intro h a
    obtain ⟨σ, hσ, g, hg⟩ := h a
    classical
    let lift (w : ℂ) : ℂ := if hw : w ∈ p '' U then Classical.choose hw else 0
    have hlift {w : ℂ} (hw : w ∈ p '' U) : lift w ∈ U ∧ p (lift w) = w := by
      simpa only [lift, dite_eq_left hw] using Classical.choose_spec hw
    have hsame {x y : ℂ} (hx : x ∈ U) (hy : y ∈ U) (heq : p x = p y) :
        g x = g y := by
      apply tendsto_nhds_unique (hg.tendsto_at hx)
      simpa only [Function.comp_apply, heq] using hg.tendsto_at hy
    refine ⟨σ, hσ, g ∘ lift, ?_⟩
    intro V hV w hw
    obtain ⟨x, hx, rfl⟩ := hw
    obtain ⟨S, hS, H⟩ := hg V hV x hx
    have hn : S ∩ U ∈ 𝓝 x :=
      inter_mem ((hU.nhdsWithin_eq hx) ▸ hS) (hU.mem_nhds hx)
    obtain ⟨T, hTsub, hTopen, hxT⟩ := mem_nhds_iff.mp hn
    have hW : IsOpen (p '' U) := ho U hU
    refine ⟨p '' T, (hW.nhdsWithin_eq ⟨x, hx, rfl⟩) ▸
      (ho T hTopen).mem_nhds ⟨x, hxT, rfl⟩, ?_⟩
    filter_upwards [H] with n hn w hw
    obtain ⟨y, hyT, rfl⟩ := hw
    have hy := hTsub hyT
    have hy' : p y ∈ p '' U := ⟨y, hy.2, rfl⟩
    simpa only [Function.comp_apply, hsame (hlift hy').1 hy.2 (hlift hy').2]
      using hn y hy.1
  · intro h a
    obtain ⟨σ, hσ, g, hg⟩ := h a
    exact ⟨σ, hσ, g ∘ p, hg.comp p (mapsTo_image _ _) hc.continuousOn⟩

omit [T2Space B] in
theorem normalOn_drop_first {F : ℕ → ℂ → B} {U : Set ℂ} :
    NormalOn F U ↔ NormalOn (fun n => F (n + 1)) U := by
  constructor
  · intro h a
    exact h (fun n => a n + 1)
  · intro h a
    by_cases hz : ∃ᶠ n in atTop, a n = 0
    · obtain ⟨σ, hσ, h0⟩ := extraction_of_frequently_atTop hz
      refine ⟨σ, hσ, F 0, ?_⟩
      intro V hV x hx
      exact ⟨U, self_mem_nhdsWithin, Eventually.of_forall fun n y _ =>
        by simpa [h0 n] using (refl_mem_uniformity hV : (F 0 y, F 0 y) ∈ V)⟩
    · obtain ⟨σ, hσ, g, hg⟩ := h (fun n => a n - 1)
      refine ⟨σ, hσ, g, ?_⟩
      have ha : ∀ᶠ n in atTop, a (σ n) ≠ 0 := hσ.tendsto_atTop.eventually (not_frequently.mp hz)
      intro V hV x hx
      obtain ⟨S, hS, h⟩ := hg V hV x hx
      refine ⟨S, hS, ?_⟩
      filter_upwards [h, ha] with n hn hn0 y hy
      have hindex : a (σ n) - 1 + 1 = a (σ n) := by omega
      simpa only [hindex] using hn y hy

end Normality

noncomputable local instance : UniformSpace (OnePoint ℂ) := uniformSpaceOfCompactR1

/-- The source's Fatou set of a polynomial sequence, using spherical normality. -/
def Fatou (f : ℕ → ℂ[X]) : Set ℂ :=
  {z | ∃ U : Set ℂ, IsOpen U ∧ z ∈ U ∧
    NormalOn (fun n w => (composition f (n + 1) w : OnePoint ℂ)) U}

def Julia (f : ℕ → ℂ[X]) : Set ℂ := (Fatou f)ᶜ

theorem polynomial_eval_surjective (p : ℂ[X]) (degree : 0 < p.natDegree) :
    Function.Surjective p.eval := by
  intro w
  have hdeg : 0 < (p - C w).natDegree := by rwa [natDegree_sub_C]
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (p - C w) (ne_of_gt (natDegree_pos_iff_degree_pos.mp hdeg))
  exact ⟨z, by simpa [IsRoot, sub_eq_zero] using hz⟩

theorem julia_first (f : ℕ → ℂ[X]) (degree : 0 < (f 0).natDegree) :
    Julia f = (f 0).eval ⁻¹' Julia (fun n => f (n + 1)) := by
  let p := f 0
  let F : ℕ → ℂ → OnePoint ℂ := fun n w =>
    (composition (fun k => f (k + 1)) n w : OnePoint ℂ)
  have hc : Continuous p.eval := p.continuous
  have ho : IsOpenMap p.eval := by
    refine (AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) p).is_constant_or_isOpenMap.resolve_left ?_
    rintro ⟨w, hw⟩
    obtain ⟨z, hz⟩ := polynomial_eval_surjective p degree (w + 1)
    have heq := (hw z).symm.trans hz
    exact (by norm_num : (1 : ℂ) ≠ 0) (add_left_cancel (show w + 1 = w + 0 by simpa using heq.symm))
  have hFatou : Fatou f = p.eval ⁻¹' Fatou (fun n => f (n + 1)) := by
    ext z
    constructor
    · rintro ⟨U, hu, hz, hn⟩
      have hnormal : NormalOn (fun n => F n ∘ p.eval) U := by
        change NormalOn (fun n w => F n (p.eval w)) U
        simpa only [F, p, composition_first, Function.comp_apply] using hn
      exact ⟨p.eval '' U, ho U hu, ⟨z, hz, rfl⟩,
        normalOn_drop_first.mp ((normalOn_precompose hu hc ho).mp hnormal)⟩
    · rintro ⟨V, hv, hz, hn⟩
      let U := p.eval ⁻¹' V
      have hu : IsOpen U := hv.preimage hc
      have hnormal : NormalOn F (p.eval '' U) := by
        have himg : p.eval '' U = V :=
          (polynomial_eval_surjective p degree).image_preimage V
        rw [himg]
        exact normalOn_drop_first.mpr hn
      refine ⟨U, hu, hz, ?_⟩
      have hpre := (normalOn_precompose hu hc ho).mpr hnormal
      change NormalOn (fun n w => F n (p.eval w)) U at hpre
      simpa only [F, p, composition_first, Function.comp_apply] using hpre
  rw [Julia, Julia, hFatou, preimage_compl]

theorem CombRealization.no_polynomial_julia
    (r : CombRealization slitFrequency slitHeight) (pullback : GreenPullback)
    (f : ℕ → ℂ[X]) (degree : 2 ≤ (f 0).natDegree) : complexCopy r.E ≠ Julia f := by
  intro heq
  have hdegree : 0 < (f 0).natDegree := by omega
  have hpre := heq.trans (julia_first f hdegree)
  have htail : IsCompact (Julia (fun n => f (n + 1))) := by
    rw [← (polynomial_eval_surjective (f 0) hdegree).image_preimage
      (Julia (fun n => f (n + 1))), ← hpre]
    exact (r.compact.image Complex.continuous_ofReal).image (f 0).continuous
  exact r.no_nonlinear_preimage pullback _ _ degree htail hpre

/-- The two negative answers to DRNA Problem 9, using the published comb
correspondence and Green function pullback as explicit external inputs. -/
theorem alpan_goncharov_problem_9 (comb : CombCorrespondence) (pullback : GreenPullback) :
    ∃ (E : Set ℝ) (μ : Measure ℝ) (g : ℂ → ℝ),
      IsCompact E ∧ IsLeast E 0 ∧ Nonpolar E ∧ Equilibrium E μ ∧ RegularGreen (complexCopy E) g ∧
      (∀ c ∉ E, ∃ q : ℚ, (q : ℝ) = μ.real (Icc 0 c)) ∧
      (∀ f : ℕ → ℂ[X], 2 ≤ (f 0).natDegree → complexCopy E ≠ Julia f) ∧
      (∀ f : ℕ → ℂ[X], 2 ≤ (f 0).natDegree →
        complexCopy E ≠ ⋂ n, composition f (n + 1) ⁻¹' complexCopy (Icc (-1) 1)) := by
  obtain ⟨r⟩ := dyadic_comb_realization comb
  exact ⟨r.E, r.μ, r.green, r.compact, ⟨r.zero_mem, fun _ hx => (r.hull hx).1⟩,
    ⟨r.μ, r.equilibrium.1⟩, r.equilibrium, r.regular, r.rational_gap_masses,
    r.no_polynomial_julia pullback, r.no_nested_presentation pullback⟩

end GapObstruction
