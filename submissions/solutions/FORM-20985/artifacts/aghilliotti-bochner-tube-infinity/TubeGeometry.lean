import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Tactic

open Set Filter Topology
namespace BochnerGraft

noncomputable section

abbrev C2 := ℂ × ℂ
abbrev C3 := C2 × ℂ

def q : C2 := (1, 0)

def disc : Set ℂ := {w | ‖w‖ < 1}

def corridor : Set ℂ :=
  {w | -(1/4 : ℝ) < w.re ∧ w.re < 17/4 ∧ |w.im| < 1/4}

def tube : Set C3 :=
  {p | (p.1.1.re - 1)^2 + p.1.2.re^2 + (p.2.re - 4)^2 < (1/4 : ℝ)^2}

def graft (Ω P : Set C2) : Set C3 :=
  tube ∪ (P ×ˢ corridor) ∪ (Ω ×ˢ disc)

def imSquared (p : C3) : ℝ := p.1.1.im^2 + p.1.2.im^2 + p.2.im^2

theorem re_first_pos {p : C3} (hp : p ∈ tube) : 0 < p.1.1.re := by
  change (p.1.1.re - 1)^2 + p.1.2.re^2 + (p.2.re - 4)^2 < (1/4 : ℝ)^2 at hp
  by_contra! h
  nlinarith [sq_nonneg p.1.2.re, sq_nonneg (p.2.re - 4),
    mul_nonneg (show 0 ≤ -p.1.1.re by linarith) (show 0 ≤ 2 - p.1.1.re by linarith)]

theorem tube_disjoint_disc {p : C3} (hp : p ∈ tube) : p.2 ∉ disc := by
  change (p.1.1.re - 1)^2 + p.1.2.re^2 + (p.2.re - 4)^2 < (1/4 : ℝ)^2 at hp
  intro hd
  have h : p.2.re < 1 := lt_of_le_of_lt (Complex.re_le_norm _) hd
  nlinarith [sq_nonneg (p.1.1.re - 1), sq_nonneg p.1.2.re,
    mul_nonneg (show 0 ≤ 1 - p.2.re by linarith) (show 0 ≤ 7 - p.2.re by linarith)]

theorem corridor_meets_both (Ω P : Set C2) (hP : q ∈ P) (hsub : P ⊆ Ω) :
    (q, (0 : ℂ)) ∈ (P ×ˢ corridor) ∩ (Ω ×ˢ disc) ∧
    (q, (4 : ℂ)) ∈ (P ×ˢ corridor) ∩ tube := by
  have hΩ := hsub hP
  constructor
  · change (q ∈ P ∧ (0 : ℂ) ∈ corridor) ∧ q ∈ Ω ∧ (0 : ℂ) ∈ disc
    exact ⟨⟨hP, by norm_num [corridor]⟩, hΩ, by norm_num [disc]⟩
  · change (q ∈ P ∧ (4 : ℂ) ∈ corridor) ∧ (q, (4 : ℂ)) ∈ tube
    exact ⟨⟨hP, by norm_num [corridor]⟩, by norm_num [tube, q]⟩

theorem disc_overlap (Ω P : Set C2) (hsub : P ⊆ Ω) :
    graft Ω P ∩ {p | p.2 ∈ disc} = Ω ×ˢ disc := by
  ext p
  constructor
  · rintro ⟨(ht | hc) | hs, hd⟩
    · exact (tube_disjoint_disc ht hd).elim
    · exact ⟨hsub hc.1, hd⟩
    · exact hs
  · intro h
    exact ⟨Or.inr h, h.2⟩

theorem agrees_outside (Ω P : Set C2) (hsub : P ⊆ Ω) (B : ℝ)
    (hB : ∀ z ∈ Ω, z.1.im^2 + z.2.im^2 ≤ B) :
    graft Ω P ∩ {p | B + 1 < imSquared p} =
      tube ∩ {p | B + 1 < imSquared p} := by
  ext p
  have hbound : ∀ w : ℂ, |w.im| < 1 → w.im^2 ≤ 1 := by
    intro w hw
    have hwneg := (abs_lt.mp hw).1
    have hwpos := (abs_lt.mp hw).2
    nlinarith [mul_nonneg (show 0 ≤ 1 - w.im by linarith)
      (show 0 ≤ 1 + w.im by linarith)]
  constructor
  · rintro ⟨(ht | hc) | hs, hout⟩
    · exact ⟨ht, hout⟩
    · have h := hB p.1 (hsub hc.1)
      have him : |p.2.im| < 1 := lt_trans hc.2.2.2 (by norm_num)
      have := hbound p.2 him
      change B + 1 < p.1.1.im^2 + p.1.2.im^2 + p.2.im^2 at hout
      exfalso
      linarith
    · have h := hB p.1 hs.1
      have := hbound p.2 (lt_of_le_of_lt (Complex.abs_im_le_norm _) hs.2)
      change B + 1 < p.1.1.im^2 + p.1.2.im^2 + p.2.im^2 at hout
      exfalso
      linarith
  · rintro ⟨ht, hout⟩
    exact ⟨Or.inl (Or.inl ht), hout⟩

def realCoordinates (p : C3) : EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm ![p.1.1.re, p.1.2.re, p.2.re]

def imaginaryCoordinates (p : C3) : EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm ![p.1.1.im, p.1.2.im, p.2.im]

theorem imaginary_norm_sq (p : C3) : ‖imaginaryCoordinates p‖^2 = imSquared p := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp [imaginaryCoordinates, imSquared]

def center : EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm ![1, 0, 4]

theorem tube_is_ball_preimage :
    tube = realCoordinates ⁻¹' Metric.ball center (1/4 : ℝ) := by
  ext p
  have hs : ‖realCoordinates p - center‖ ^ 2 =
      (p.1.1.re - 1)^2 + p.1.2.re^2 + (p.2.re - 4)^2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp [realCoordinates, center]
  rw [mem_preimage, Metric.mem_ball, dist_eq_norm]
  change (p.1.1.re - 1)^2 + p.1.2.re^2 + (p.2.re - 4)^2 < (1/4 : ℝ)^2 ↔ _
  rw [← hs, sq_lt_sq₀ (norm_nonneg _) (by norm_num : 0 ≤ (1/4 : ℝ))]

theorem tube_type_boundary :
    frontier (Metric.ball center (1/4 : ℝ)) = Metric.sphere center (1/4 : ℝ) ∧
      IsConnected (Metric.sphere center (1/4 : ℝ)) ∧
      IsCompact (closure (Metric.ball center (1/4 : ℝ))) := by
  refine ⟨frontier_ball _ (by norm_num), ?_, ?_⟩
  · apply isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank ?_)
    · norm_num
    · norm_num [finrank_euclideanSpace]
  · apply (isCompact_closedBall center (1/4 : ℝ)).of_isClosed_subset isClosed_closure
    exact closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall

theorem tube_open : IsOpen tube := by
  change IsOpen {p : C3 | (p.1.1.re - 1)^2 + p.1.2.re^2 +
    (p.2.re - 4)^2 < (1/4 : ℝ)^2}
  exact isOpen_lt (by fun_prop) continuous_const

theorem corridor_open : IsOpen corridor := by
  change IsOpen ({w : ℂ | -(1/4 : ℝ) < w.re} ∩
    ({w : ℂ | w.re < 17/4} ∩ {w : ℂ | |w.im| < 1/4}))
  exact (isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_lt Complex.continuous_re continuous_const).inter
      (isOpen_lt (by fun_prop) continuous_const))

theorem disc_open : IsOpen disc :=
  isOpen_lt continuous_norm continuous_const

theorem graft_open (Ω P : Set C2) (hΩ : IsOpen Ω) (hP : IsOpen P) :
    IsOpen (graft Ω P) :=
  (tube_open.union (hP.prod corridor_open)).union (hΩ.prod disc_open)

def realCoordinatesLinear : C3 →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun := realCoordinates
  map_add' := by
    intro x y
    ext i
    fin_cases i <;> simp [realCoordinates, Complex.add_re]
  map_smul' := by
    intro c x
    ext i
    fin_cases i <;> simp [realCoordinates, Complex.real_smul]

theorem graft_connected (Ω P : Set C2) (hΩ : IsPreconnected Ω)
    (hP : IsPreconnected P) (hq : q ∈ P) (hsub : P ⊆ Ω) :
    IsConnected (graft Ω P) := by
  have ht : IsPreconnected tube := by
    rw [tube_is_ball_preimage]
    exact ((convex_ball center (1/4 : ℝ)).linear_preimage realCoordinatesLinear).isPreconnected
  have hc : IsPreconnected corridor := by
    have he : corridor =
        (Complex.reCLM.toLinearMap ⁻¹' Ioo (-(1/4 : ℝ)) (17/4)) ∩
          (Complex.imCLM.toLinearMap ⁻¹' Ioo (-(1/4 : ℝ)) (1/4)) := by
      ext w
      change -(1/4 : ℝ) < w.re ∧ w.re < 17/4 ∧ |w.im| < 1/4 ↔
        (-(1/4 : ℝ) < w.re ∧ w.re < 17/4) ∧ (-(1/4 : ℝ) < w.im ∧ w.im < 1/4)
      rw [abs_lt]
      tauto
    rw [he]
    exact (((convex_Ioo _ _).linear_preimage Complex.reCLM.toLinearMap).inter
      ((convex_Ioo _ _).linear_preimage Complex.imCLM.toLinearMap)).isPreconnected
  have hd : IsPreconnected disc := by
    rw [show disc = Metric.ball (0 : ℂ) 1 by ext w; simp [disc, Metric.mem_ball, dist_zero_right]]
    exact (convex_ball _ _).isPreconnected
  obtain ⟨hzero, hfour⟩ := corridor_meets_both Ω P hq hsub
  have htPc := ht.union (q, (4 : ℂ)) hfour.2 hfour.1 (hP.prod hc)
  have hpre := htPc.union (q, (0 : ℂ)) (Or.inr hzero.1) hzero.2 (hΩ.prod hd)
  exact ⟨⟨(q, (0 : ℂ)), Or.inr hzero.2⟩, hpre⟩

theorem branch_region (Ω : Set C2) (f : C2 → ℂ) (hΩ : IsOpen Ω) (hq : q ∈ Ω)
    (hf : AnalyticOnNhd ℂ f Ω) (hexp : ∀ z ∈ Ω, Complex.exp (f z) = z.1) :
    ∃ r > (0 : ℝ), Metric.ball q r ⊆ Ω ∧
      ∀ z ∈ Metric.ball q r, 0 < z.1.re ∧ f z = Complex.log z.1 + f q := by
  let g : C2 → ℂ := fun z => f z - Complex.log z.1 - f q
  have hgq : g q = 0 := by simp [g, q]
  have hg : ContinuousAt (fun z => |(g z).im|) q := by
    have hlog : ContinuousAt (fun z : C2 => Complex.log z.1) q :=
      ((analyticAt_clog (show q.1 ∈ Complex.slitPlane by simp [q])).continuousAt).comp
        continuous_fst.continuousAt
    exact continuous_abs.continuousAt.comp (Complex.continuous_im.continuousAt.comp
      (((hf q hq).continuousAt.sub hlog).sub continuousAt_const))
  have hstrip : ∀ᶠ z in 𝓝 q, |(g z).im| < Real.pi := by
    have hgt : Tendsto (fun z => |(g z).im|) (𝓝 q) (𝓝 |(g q).im|) := hg
    simp only [hgq, Complex.zero_im, abs_zero] at hgt
    exact hgt.eventually (gt_mem_nhds Real.pi_pos)
  have hpos : ∀ᶠ z : C2 in 𝓝 q, 0 < z.1.re := by
    exact (isOpen_lt continuous_const (Complex.continuous_re.comp continuous_fst)).mem_nhds
      (show 0 < (q.1).re by norm_num [q])
  have hΩevent : ∀ᶠ z in 𝓝 q, z ∈ Ω := hΩ.mem_nhds hq
  have hall := hΩevent.and (hpos.and hstrip)
  obtain ⟨r, hr, hrball⟩ := Metric.mem_nhds_iff.mp hall
  refine ⟨r, hr, ?_, ?_⟩
  · exact fun z hz => (hrball hz).1
  · intro z hz
    rcases hrball hz with ⟨hzΩ, hzpos, hzstrip⟩
    refine ⟨hzpos, ?_⟩
    have hz0 : z.1 ≠ 0 := by
      intro eq
      simp [eq] at hzpos
    have hzexp : Complex.exp (g z) = Complex.exp 0 := by
      have hqexp : Complex.exp (f q) = 1 := hexp q hq
      simp [g, Complex.exp_sub, hexp z hzΩ, hqexp, Complex.exp_log hz0, hz0]
    have heq : g z = 0 := Complex.exp_inj_of_neg_pi_lt_of_le_pi
      (abs_lt.mp hzstrip).1 (abs_lt.mp hzstrip).2.le (by simpa using Real.pi_pos)
      (by simpa using Real.pi_pos.le) hzexp
    change f z - Complex.log z.1 - f q = 0 at heq
    linear_combination heq

theorem grafted_logarithm (Ω P : Set C2) (f : C2 → ℂ)
    (hΩ : IsOpen Ω) (hPo : IsOpen P)
    (hf : AnalyticOnNhd ℂ f Ω) (hP : ∀ z ∈ P, 0 < z.1.re ∧ f z = Complex.log z.1 + f q) :
    ∃ F : C3 → ℂ, AnalyticOnNhd ℂ F (graft Ω P) ∧ ∀ z ∈ Ω, F (z, 0) = f z := by
  classical
  let F : C3 → ℂ := fun p =>
    if p ∈ Ω ×ˢ disc then f p.1 else Complex.log p.1.1 + f q
  have hF1 : ∀ p ∈ Ω ×ˢ disc, F p = f p.1 := by
    intro p hp
    exact ite_eq_left hp
  have hF2 : ∀ p ∈ tube ∪ (P ×ˢ corridor), F p = Complex.log p.1.1 + f q := by
    intro p hp
    by_cases hs : p ∈ Ω ×ˢ disc
    · rw [hF1 p hs]
      rcases hp with ht | hc
      · exact (tube_disjoint_disc ht hs.2).elim
      · exact (hP p.1 hc.1).2
    · exact ite_eq_right hs
  refine ⟨F, ?_, ?_⟩
  · intro p hpg
    rcases hpg with hp | hp
    · have hpos : 0 < p.1.1.re := by
        rcases hp with ht | hc
        · exact re_first_pos ht
        · exact (hP p.1 hc.1).1
      have hcoord : AnalyticAt ℂ (fun p : C3 => p.1.1) p :=
        analyticAt_fst.comp analyticAt_fst
      have ha : AnalyticAt ℂ (fun p : C3 => Complex.log p.1.1 + f q) p :=
        (hcoord.clog (Or.inl hpos)).add analyticAt_const
      apply ha.congr
      filter_upwards [(tube_open.union (hPo.prod corridor_open)).mem_nhds hp] with y hy
      exact (hF2 y hy).symm
    · have ha : AnalyticAt ℂ (fun p : C3 => f p.1) p :=
        (hf _ hp.1).comp analyticAt_fst
      apply ha.congr
      filter_upwards [(hΩ.prod disc_open).mem_nhds hp] with y hy
      exact (hF1 y hy).symm
  · intro z hz
    exact hF1 _ ⟨hz, by norm_num [disc]⟩

/-- The normalized seed has a geometric graft carrying its logarithm on the zero slice. -/
theorem graft_from_normalized_seed (Ω : Set C2) (f : C2 → ℂ) (B : ℝ)
    (hΩ : IsOpen Ω) (hΩconn : IsConnected Ω) (hq : q ∈ Ω)
    (hB : ∀ z ∈ Ω, z.1.im^2 + z.2.im^2 ≤ B)
    (hf : AnalyticOnNhd ℂ f Ω) (hexp : ∀ z ∈ Ω, Complex.exp (f z) = z.1) :
    ∃ (D : Set C3) (F : C3 → ℂ) (R : ℝ),
      0 < R ∧ IsOpen D ∧ IsConnected D ∧
      D ∩ {p | R < ‖imaginaryCoordinates p‖} =
        (realCoordinates ⁻¹' Metric.ball center (1/4 : ℝ)) ∩
          {p | R < ‖imaginaryCoordinates p‖} ∧
      (∀ z ∈ Ω, (z, (0 : ℂ)) ∈ D) ∧ AnalyticOnNhd ℂ F D ∧
      ∀ z ∈ Ω, F (z, 0) = f z := by
  obtain ⟨r, hr, hsub, hpatch⟩ := branch_region Ω f hΩ hq hf hexp
  let P := Metric.ball q r
  obtain ⟨F, hF, hFagree⟩ := grafted_logarithm Ω P f hΩ Metric.isOpen_ball hf hpatch
  have hBR : 0 < B + 1 := by
    linarith [hB q hq, sq_nonneg q.1.im, sq_nonneg q.2.im]
  refine ⟨graft Ω P, F, Real.sqrt (B + 1), Real.sqrt_pos.2 hBR,
    graft_open Ω P hΩ Metric.isOpen_ball,
    graft_connected Ω P hΩconn.2 (convex_ball q r).isPreconnected
      (Metric.mem_ball_self hr) hsub, ?_, ?_, hF, hFagree⟩
  · have hset : {p : C3 | Real.sqrt (B + 1) < ‖imaginaryCoordinates p‖} =
        {p | B + 1 < imSquared p} := by
      ext p
      change Real.sqrt (B + 1) < ‖imaginaryCoordinates p‖ ↔ B + 1 < imSquared p
      rw [← imaginary_norm_sq, ← Real.sq_sqrt hBR.le,
        sq_lt_sq₀ (Real.sqrt_nonneg _) (norm_nonneg _)]
      simp only [Real.sq_sqrt hBR.le]
    rw [hset, ← tube_is_ball_preimage]
    exact agrees_outside Ω P hsub B hB
  · intro z hz
    exact Or.inr ⟨hz, by norm_num [disc]⟩

/-- Distinct values of a single globally extended function force distinct lifts. -/
theorem infinite_fiber {Lift Base Value : Type*} (projection : Lift → Base)
    (value : Lift → Value) (p : Base) (points : ℕ → Lift)
    (hp : ∀ j, projection (points j) = p)
    (hvalue : Function.Injective (value ∘ points)) :
    Infinite {x : Lift // projection x = p} := by
  exact Infinite.of_injective (fun j => ⟨points j, hp j⟩)
    (fun _ _ h => hvalue (congrArg value (congrArg Subtype.val h)))

/-- A continuation map preserving the projection and a distinguishing value transfers a fiber. -/
theorem transfer_infinite_fiber {Seed Lift Base Value : Type*}
    (lift : Seed → Lift) (projection : Lift → Base) (value : Lift → Value)
    (seedValue : Seed → Value) (p : Base) (points : ℕ → Seed)
    (hp : ∀ j, projection (lift (points j)) = p)
    (hagree : ∀ x, value (lift x) = seedValue x)
    (hvalue : Function.Injective (seedValue ∘ points)) :
    Infinite {x : Lift // projection x = p} := by
  apply infinite_fiber projection value p (lift ∘ points) hp
  intro i j hij
  apply hvalue
  simpa only [Function.comp_apply, hagree] using hij

end
end BochnerGraft
