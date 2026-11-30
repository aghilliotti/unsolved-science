import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

open Filter Set
open scoped Topology

namespace CubeDistortion

abbrev UnitInterval := Set.Icc (0 : ℝ) 1
abbrev Cube := ℕ → UnitInterval

def origin : Cube := fun _ => ⟨0, by simp⟩

noncomputable def rho (s : ℕ → ℝ) (x y : Cube) : ℝ :=
  sSup (Set.range (fun i => s i * |(x i : ℝ) - (y i : ℝ)|))

def isDense (s : ℕ → ℝ) (A : Set Cube) : Prop :=
  ∀ x : Cube, ∀ r : ℝ, 0 < r → ∃ y ∈ A, rho s x y < r

def distortion (s : ℕ → ℝ) (low high : ℝ) (h : Cube → Cube) : Prop :=
  ∀ x y : Cube, low * rho s x y ≤ rho s (h x) (h y) ∧
    rho s (h x) (h y) ≤ high * rho s x y

theorem coord_sub_le_one (u v : UnitInterval) : |(u : ℝ) - (v : ℝ)| ≤ 1 := by
  have hu := u.property
  have hv := v.property
  rw [abs_le]
  exact ⟨by linarith [hu.1, hv.2], by linarith [hu.2, hv.1]⟩

theorem coord_le {s : ℕ → ℝ} (hs : ∀ i, 0 < s i) (mono : Antitone s)
    (x y : Cube) (i : ℕ) :
    s i * |(x i : ℝ) - (y i : ℝ)| ≤ rho s x y := by
  apply le_csSup _ (mem_range_self i)
  refine ⟨s 0, ?_⟩
  rintro z ⟨j,rfl⟩
  calc
    _ ≤ s j * 1 := mul_le_mul_of_nonneg_left (coord_sub_le_one _ _) (hs j).le
    _ ≤ _ := by simpa using mono (Nat.zero_le j)

theorem rho_le {s : ℕ → ℝ} (x y : Cube) (t : ℝ)
    (h : ∀ i, s i * |(x i : ℝ) - (y i : ℝ)| ≤ t) :
    rho s x y ≤ t := by
  apply csSup_le (range_nonempty _)
  rintro z ⟨i,rfl⟩
  exact h i

/-- Metric triangles based at a corner satisfy the strong triangle inequality. -/
theorem corner_bound {s : ℕ → ℝ} (hs : ∀ i, 0 < s i) (mono : Antitone s)
    (x y : Cube) :
    rho s x y ≤ max (rho s origin x) (rho s origin y) := by
  apply rho_le
  intro i
  have hx : 0 ≤ (x i : ℝ) := (x i).property.1
  have hy : 0 ≤ (y i : ℝ) := (y i).property.1
  have h : |(x i : ℝ) - (y i : ℝ)| ≤ max (x i : ℝ) (y i : ℝ) := by
    rw [abs_le]
    exact ⟨by linarith [le_max_right (x i : ℝ) (y i : ℝ)],
      by linarith [le_max_left (x i : ℝ) (y i : ℝ)]⟩
  have hx' := coord_le hs mono origin x i
  have hy' := coord_le hs mono origin y i
  simp [origin, abs_of_nonneg hx, abs_of_nonneg hy] at hx' hy'
  calc
    _ ≤ s i * max (x i : ℝ) (y i : ℝ) := mul_le_mul_of_nonneg_left h (hs i).le
    _ = max (s i * (x i : ℝ)) (s i * (y i : ℝ)) := mul_max_of_nonneg _ _ (hs i).le
    _ ≤ _ := max_le_max hx' hy'

theorem rho_symm (s : ℕ → ℝ) (x y : Cube) : rho s x y = rho s y x := by
  simp only [rho, abs_sub_comm]

theorem rho_self (s : ℕ → ℝ) (x : Cube) : rho s x x = 0 := by
  simp [rho]

theorem rho_attains_max {s : ℕ → ℝ} (hs : ∀ i, 0 < s i) (mono : Antitone s)
    (limit : Tendsto s atTop (𝓝 0)) (x y : Cube) :
    ∃ i : ℕ, rho s x y = s i * |(x i : ℝ) - (y i : ℝ)| := by
  by_cases hxy : x = y
  · subst y
    exact ⟨0, by simp [rho_self]⟩
  obtain ⟨i,hi⟩ := not_forall.mp (fun h : ∀ i, x i = y i => hxy (funext h))
  let coordinateDist := fun j => s j * |(x j : ℝ) - (y j : ℝ)|
  have hiPos : 0 < coordinateDist i := by
    have hu : (x i : ℝ) ≠ (y i : ℝ) := fun h => hi (Subtype.ext h)
    exact mul_pos (hs i) (abs_pos.mpr (sub_ne_zero.mpr hu))
  have tail : ∀ᶠ j in atTop, s j < coordinateDist i :=
    (tendsto_order.1 limit).2 _ hiPos
  obtain ⟨N,hN⟩ := eventually_atTop.1 tail
  let K := max N (i+1)
  have hiK : i ∈ Finset.range K :=
    Finset.mem_range.mpr ((Nat.lt_succ_self i).trans_le (le_max_right _ _))
  obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image (Finset.range K) coordinateDist
    ⟨i,hiK⟩
  refine ⟨j, le_antisymm (rho_le x y (coordinateDist j) ?_)
    (coord_le hs mono x y j)⟩
  intro m
  by_cases hm : m ∈ Finset.range K
  · exact hmax m hm
  · have hmK : K ≤ m := le_of_not_gt (fun h => hm (Finset.mem_range.mpr h))
    calc
      _ ≤ s m * 1 := mul_le_mul_of_nonneg_left (coord_sub_le_one _ _) (hs m).le
      _ ≤ coordinateDist i := by simpa using (hN m ((le_max_left _ _).trans hmK)).le
      _ ≤ coordinateDist j := hmax i hiK

theorem rho_triangle {s : ℕ → ℝ} (hs : ∀ i, 0 < s i) (mono : Antitone s)
    (x y z : Cube) : rho s x z ≤ rho s x y + rho s y z := by
  apply rho_le
  intro i
  calc
    _ ≤ s i * (|(x i : ℝ) - (y i : ℝ)| + |(y i : ℝ) - (z i : ℝ)|) :=
      mul_le_mul_of_nonneg_left (abs_sub_le _ _ _) (hs i).le
    _ = _ + _ := mul_add _ _ _
    _ ≤ _ := add_le_add (coord_le hs mono x y i) (coord_le hs mono y z i)

@[instance_reducible] noncomputable def weightedMetric {s : ℕ → ℝ} (hs : ∀ i, 0 < s i) (mono : Antitone s) :
    MetricSpace Cube where
  dist := rho s
  dist_self := rho_self s
  dist_comm := rho_symm s
  dist_triangle := rho_triangle hs mono
  eq_of_dist_eq_zero {x y} h := by
    apply funext
    intro i
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply abs_eq_zero.mp
    have h' := coord_le hs mono x y i
    rw [h] at h'
    exact le_antisymm (nonpos_of_mul_nonpos_right h' (hs i)) (abs_nonneg _)

theorem single_coord_dist {s : ℕ → ℝ} (hs : ∀ i, 0 < s i) (mono : Antitone s)
    (x y : Cube) (i : ℕ) (heq : ∀ j, j ≠ i → x j = y j) :
    rho s x y = s i * |(x i : ℝ) - (y i : ℝ)| := by
  apply le_antisymm _ (coord_le hs mono x y i)
  apply rho_le
  intro j
  by_cases h : j = i
  · simp [h]
  · simpa [heq j h] using mul_nonneg (hs i).le (abs_nonneg ((x i : ℝ) - (y i : ℝ)))

theorem midpoint_of_interior {s : ℕ → ℝ} (hs : ∀ i, 0 < s i) (mono : Antitone s)
    (b : Cube) (i : ℕ) (h0 : 0 < (b i : ℝ)) (h1 : (b i : ℝ) < 1) :
    ∃ u v : Cube, ∃ t : ℝ, 0 < t ∧ rho s b u = t ∧ rho s b v = t ∧ rho s u v = 2*t := by
  let r := min (b i : ℝ) (1 - (b i : ℝ))
  have hr : 0 < r := lt_min h0 (sub_pos.mpr h1)
  have hl : r ≤ (b i : ℝ) := min_le_left _ _
  have hu : r ≤ 1 - (b i : ℝ) := min_le_right _ _
  let a : UnitInterval := ⟨(b i : ℝ) - r, sub_nonneg.mpr hl, by linarith⟩
  let c : UnitInterval := ⟨(b i : ℝ) + r, by linarith, by linarith⟩
  let u := Function.update b i a
  let v := Function.update b i c
  refine ⟨u,v,s i * r,mul_pos (hs i) hr,?_,?_,?_⟩
  · rw [single_coord_dist hs mono b u i (fun j hj => by simp [u,hj])]
    simp only [u, Function.update_self]
    dsimp [a]
    rw [show (b i : ℝ) - ((b i : ℝ)-r) = r by ring, abs_of_pos hr]
  · rw [single_coord_dist hs mono b v i (fun j hj => by simp [v,hj])]
    simp only [v, Function.update_self]
    dsimp [c]
    rw [show (b i : ℝ) - ((b i : ℝ)+r) = -r by ring, abs_neg, abs_of_pos hr]
  · rw [single_coord_dist hs mono u v i (fun j hj => by simp [u,v,hj])]
    simp only [u,v,Function.update_self]
    dsimp [a,c]
    rw [show (b i : ℝ)-r-((b i : ℝ)+r) = -(2*r) by ring, abs_neg, abs_of_pos (by linarith : 0 < 2*r)]
    ring

theorem distortion_at_origin {s : ℕ → ℝ} (hs : ∀ i, 0 < s i) (mono : Antitone s)
    {low high : ℝ} (hl : 0 < low) (hh : 0 ≤ high) (h : Cube → Cube)
    (onto : Function.Surjective h) (bounds : distortion s low high h) (i : ℕ)
    (h0 : 0 < (h origin i : ℝ)) (h1 : (h origin i : ℝ) < 1) :
    2*low ≤ high := by
  obtain ⟨u,v,t,ht,hu,hv,hd⟩ := midpoint_of_interior hs mono (h origin) i h0 h1
  obtain ⟨a, rfl⟩ := onto u
  obtain ⟨b, rfl⟩ := onto v
  have ha := (bounds origin a).1.trans hu.le
  have hb := (bounds origin b).1.trans hv.le
  have hmax : low * rho s a b ≤ t := by
    calc
      _ ≤ low * max (rho s origin a) (rho s origin b) :=
        mul_le_mul_of_nonneg_left (corner_bound hs mono a b) hl.le
      _ = max (low * rho s origin a) (low * rho s origin b) :=
        mul_max_of_nonneg _ _ hl.le
      _ ≤ t := max_le ha hb
  have hdist := hd.ge.trans (bounds a b).2
  have hpositive : 0 < rho s a b := by
    by_contra! hp
    have hn := mul_nonpos_of_nonneg_of_nonpos hh hp
    linarith
  by_contra! hn
  have hstrict := mul_lt_mul_of_pos_right hn hpositive
  nlinarith

abbrev OpenRational := {q : ℚ // (0 : ℝ) < (q : ℝ) ∧ (q : ℝ) < 1}

noncomputable def rationalPrefix (p : Σ n : ℕ, Fin n → OpenRational) : Cube :=
  fun i => if hi : i < p.1 then
      ⟨(p.2 ⟨i,hi⟩ : ℚ), (p.2 ⟨i,hi⟩).property.1.le, (p.2 ⟨i,hi⟩).property.2.le⟩
    else ⟨(1 : ℝ)/2, by norm_num⟩

noncomputable def rationalDenseSet : Set Cube := Set.range rationalPrefix

theorem rationalDenseSet_countable : rationalDenseSet.Countable :=
  Set.countable_range _

theorem rationalPrefix_interior (p : Σ n : ℕ, Fin n → OpenRational) (i : ℕ) :
    0 < (rationalPrefix p i : ℝ) ∧ (rationalPrefix p i : ℝ) < 1 := by
  unfold rationalPrefix
  split
  · exact (p.2 _).property
  · norm_num

theorem nearby_open_rational (x : UnitInterval) {a : ℝ} (ha : 0 < a) :
    ∃ q : OpenRational, |(x : ℝ) - (q : ℚ)| < a := by
  have hx0 : 0 ≤ (x : ℝ) := x.property.1
  have hx1 : (x : ℝ) ≤ 1 := x.property.2
  have h : max 0 ((x : ℝ)-a) < min 1 ((x : ℝ)+a) := by
    apply lt_min
    · exact max_lt (by norm_num) (by linarith)
    · exact max_lt (by linarith) (by linarith)
  obtain ⟨q,hlo,hhi⟩ := exists_rat_btwn h
  refine ⟨⟨q, (le_max_left _ _).trans_lt hlo, hhi.trans_le (min_le_left _ _)⟩, ?_⟩
  change |(x : ℝ) - (q : ℝ)| < a
  rw [abs_lt]
  exact ⟨by linarith [hhi.trans_le (min_le_right 1 ((x : ℝ)+a))],
    by linarith [(le_max_right 0 ((x : ℝ)-a)).trans_lt hlo]⟩

theorem rationalDenseSet_dense {s : ℕ → ℝ} (hs : ∀ i, 0 < s i) (mono : Antitone s)
    (limit : Tendsto s atTop (𝓝 0)) : isDense s rationalDenseSet := by
  intro x r hr
  let a := r / (2 * (s 0 + 1))
  have ha : 0 < a := div_pos hr (by linarith [hs 0])
  have hat : s 0 * a ≤ r/2 := by
    dsimp [a]
    rw [← mul_div_assoc, div_le_iff₀ (by linarith [hs 0])]
    nlinarith
  have eventuallySmall : ∀ᶠ i in atTop, s i < r/2 := by
    exact (tendsto_order.1 limit).2 _ (by linarith)
  obtain ⟨N,hN⟩ := eventually_atTop.1 eventuallySmall
  choose q hq using fun i : Fin N => nearby_open_rational (x i) ha
  let b := rationalPrefix ⟨N,q⟩
  refine ⟨b, ⟨⟨N,q⟩,rfl⟩, ?_⟩
  have bound : rho s x b ≤ r/2 := by
    apply rho_le
    intro i
    by_cases hi : i < N
    · have hqi := (hq ⟨i,hi⟩).le
      calc
        _ ≤ s i * a := by
          apply mul_le_mul_of_nonneg_left _ (hs i).le
          simpa [b,rationalPrefix,hi] using hqi
        _ ≤ s 0 * a := mul_le_mul_of_nonneg_right (mono i.zero_le) ha.le
        _ ≤ _ := hat
    · calc
        _ ≤ s i * 1 := mul_le_mul_of_nonneg_left (coord_sub_le_one _ _) (hs i).le
        _ ≤ _ := by simpa using (hN i (le_of_not_gt hi)).le
  linarith

/-- Problem 29: the witnesses defeat even the non-strict distortion bounds
with a fixed tolerance of one quarter. -/
theorem question_29 {s : ℕ → ℝ} (hs : ∀ i, 0 < s i) (mono : Antitone s)
    (limit : Tendsto s atTop (𝓝 0)) :
    ∃ A B : Set Cube, A.Countable ∧ B.Countable ∧ isDense s A ∧ isDense s B ∧
      ¬ ∃ h : Cube → Cube, Function.Surjective h ∧ h '' A = B ∧
        distortion s (1-1/4) (1+1/4) h := by
  have hb := rationalDenseSet_dense hs mono limit
  refine ⟨insert origin rationalDenseSet,rationalDenseSet,
    rationalDenseSet_countable.insert _,rationalDenseSet_countable,?_,hb,?_⟩
  · intro x r hr
    obtain ⟨y,hy,hd⟩ := hb x r hr
    exact ⟨y,Or.inr hy,hd⟩
  · rintro ⟨h,onto,hAB,bounds⟩
    have hB : h origin ∈ rationalDenseSet := hAB ▸
      ⟨origin,Set.mem_insert _ _,rfl⟩
    obtain ⟨p,hp⟩ := hB
    have hcoord := rationalPrefix_interior p 0
    rw [hp] at hcoord
    have obstruction := distortion_at_origin hs mono (by norm_num) (by norm_num)
      h onto bounds 0 hcoord.1 hcoord.2
    norm_num at obstruction

/-- The countable sets in the counterexample are dense for the actual
weighted maximum metric, with the source's universal homeomorphism quantifier. -/
theorem question_29_metric {s : ℕ → ℝ} (hs : ∀ i, 0 < s i) (mono : Antitone s)
    (limit : Tendsto s atTop (𝓝 0)) :
    letI metric := weightedMetric hs mono
    letI : TopologicalSpace Cube := metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
    ∃ A B : Set Cube, A.Countable ∧ B.Countable ∧ Dense A ∧ Dense B ∧
      ¬ ∃ h : Cube ≃ₜ Cube, h '' A = B ∧ ∀ x y : Cube,
        (1-1/4) * dist x y ≤ dist (h x) (h y) ∧ dist (h x) (h y) ≤ (1+1/4) * dist x y := by
  letI metric := weightedMetric hs mono
  letI : TopologicalSpace Cube := metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  obtain ⟨A,B,hA,hB,hdA,hdB,hn⟩ := question_29 hs mono limit
  have dense_bridge (S : Set Cube) (hS : isDense s S) : Dense S := by
    apply Metric.dense_iff.mpr
    intro x r hr
    obtain ⟨y,hy,hd⟩ := hS x r hr
    refine ⟨y,?_ ,hy⟩
    change rho s y x < r
    simpa only [rho_symm s y x] using hd
  refine ⟨A,B,hA,hB,dense_bridge A hdA,dense_bridge B hdB,?_⟩
  rintro ⟨h,hab,hd⟩
  exact hn ⟨h,h.surjective,hab,hd⟩

/-- Every ball about the origin contains a destination that the same
distortion tolerance excludes, proving the standard-metric LSLH obstruction. -/
theorem question_22_local {s : ℕ → ℝ} (hs : ∀ i, 0 < s i) (mono : Antitone s)
    (r : ℝ) (hr : 0 < r) :
    ∃ b : Cube, rho s origin b < r ∧
      ¬ ∃ h : Cube → Cube, Function.Surjective h ∧ h origin = b ∧
        distortion s (1-1/4) (1+1/4) h := by
  let t := min (1/2 : ℝ) (r/(2*s 0))
  have hden := mul_pos (by norm_num : (0 : ℝ) < 2) (hs 0)
  have ht : 0 < t := lt_min (by norm_num) (div_pos hr hden)
  have ht1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
  let b := Function.update origin 0 ⟨t,ht.le,ht1.le⟩
  have hb : (b 0 : ℝ) = t := by simp [b]
  refine ⟨b,?_,?_⟩
  · rw [single_coord_dist hs mono origin b 0 (fun j hj => by simp [b,hj])]
    change s 0 * |0 - (b 0 : ℝ)| < r
    rw [hb, zero_sub, abs_neg, abs_of_pos ht]
    have hc := min_le_right (1/2 : ℝ) (r/(2*s 0))
    rw [le_div_iff₀ hden] at hc
    change t * (2*s 0) ≤ r at hc
    nlinarith
  · rintro ⟨h,onto,ho,bounds⟩
    have e : (h origin 0 : ℝ) = t := by rw [ho,hb]
    have obstruction := distortion_at_origin hs mono (by norm_num) (by norm_num)
      h onto bounds 0 (by simpa [e] using ht) (by simpa [e] using ht1)
    norm_num at obstruction

end CubeDistortion
