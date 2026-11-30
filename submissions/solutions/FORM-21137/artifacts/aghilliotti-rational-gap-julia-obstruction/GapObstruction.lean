import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Data.Multiset.Replicate

open Set Polynomial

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

/-- The explicit dyadic slit heights are distinct, and their critical points
give the obstruction once the comb correspondence is supplied. -/
theorem dyadic_comb_no_polynomial_pullback
    (K : Set ℂ) (hclosed : IsClosed K) (g : ℂ → ℝ)
    (critical : ℕ → ℂ)
    (hcritical : ∀ z, z ∉ K ∧ fderiv ℝ g z = 0 ↔ ∃ j, critical j = z)
    (hheight : ∀ j, g (critical j) = (1 / 2 : ℝ) ^ (j + 1))
    (p : ℂ[X]) (hp : 2 ≤ p.natDegree)
    (L : Set ℂ) (h : ℂ → ℝ)
    (hset : K = p.eval ⁻¹' L)
    (hvalues : ∀ z ∉ K, g z = h (p.eval z) / p.natDegree)
    (hdiff : ∀ w ∉ L, DifferentiableAt ℝ h w) :
    False := by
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
  apply no_polynomial_pullback p hp K L hclosed g h hset hvalues hdiff
  · rw [hrange]
    exact infinite_range_of_injective hcriticalInj
  · intro x y hx hy hxd hyd heq
    obtain ⟨i, rfl⟩ := (hcritical x).mp ⟨hx, hxd⟩
    obtain ⟨j, rfl⟩ := (hcritical y).mp ⟨hy, hyd⟩
    rw [hheight, hheight] at heq
    exact congrArg critical (hinj heq)

/-- The normalized slit abscissas are rational, indexed from zero. -/
theorem dyadic_comb_gap_labels (j : ℕ) :
    ∃ q : ℚ, (q : ℝ) = (1 / 2 : ℝ) ^ (j + 2) := by
  refine ⟨(1 / 2 : ℚ) ^ (j + 2), ?_⟩
  push_cast
  rfl

end GapObstruction
