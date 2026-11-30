import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

namespace ReciprocalBasin

def arithmetic (α x y : ℝ) : ℝ := α * x + (1 - α) * y

noncomputable def harmonic (α x y : ℝ) : ℝ := (α / x + (1 - α) / y)⁻¹

theorem harmonic_as_convex
    {α x y : ℝ} (ha : 0 < α) (hb : α < 1) (hx : 0 < x) (hy : 0 < y) :
    harmonic α x y = arithmetic (α * y / (α * y + (1 - α) * x)) x y := by
  have hd : 0 < α * y + (1 - α) * x := by positivity
  have hp : 0 < α / x + (1 - α) / y := by positivity
  unfold harmonic arithmetic
  field_simp [ne_of_gt hx, ne_of_gt hy, ne_of_gt hd, ne_of_gt hp]
  ring

theorem harmonic_defect
    {α x y : ℝ} (ha : 0 < α) (hb : α < 1) (hx : 0 < x) (hy : 0 < y) :
    arithmetic α x y - harmonic α x y =
      α * (1 - α) * (x - y)^2 / (α * y + (1 - α) * x) := by
  have hd : 0 < α * y + (1 - α) * x := by positivity
  rw [harmonic_as_convex ha hb hx hy]
  unfold arithmetic
  field_simp [ne_of_gt hd]
  ring

theorem harmonic_convex_weight
    {α m M x y : ℝ} (ha : 0 < α) (hb : α < 1)
    (hm : 0 < m) (hx : x ∈ Set.Icc m M) (hy : y ∈ Set.Icc m M) :
    let δ := min α (1 - α) * m / M
    let w := α * y / (α * y + (1 - α) * x)
    δ ≤ w ∧ w ≤ 1 - δ := by
  dsimp
  have hβ : 0 < 1 - α := by linarith
  have hMd : 0 < M := hm.trans_le (hx.1.trans hx.2)
  have hxd : 0 < x := hm.trans_le hx.1
  have hyd : 0 < y := hm.trans_le hy.1
  have hd : 0 < α * y + (1 - α) * x := by positivity
  have hle : α * y + (1 - α) * x ≤ M := by
    nlinarith [mul_le_mul_of_nonneg_left hy.2 ha.le, mul_le_mul_of_nonneg_left hx.2 hβ.le]
  have hc : 0 ≤ min α (1 - α) * m := by positivity
  have h1 := mul_le_mul_of_nonneg_left hle hc
  have h2 : min α (1 - α) * m ≤ α * y := calc
    _ ≤ α * m := mul_le_mul_of_nonneg_right (min_le_left _ _) hm.le
    _ ≤ _ := mul_le_mul_of_nonneg_left hy.1 ha.le
  have h3 : min α (1 - α) * m ≤ (1 - α) * x := calc
    _ ≤ (1 - α) * m := mul_le_mul_of_nonneg_right (min_le_right _ _) hm.le
    _ ≤ _ := mul_le_mul_of_nonneg_left hx.1 hβ.le
  have h4 := mul_le_mul_of_nonneg_right h2 hMd.le
  have h5 := mul_le_mul_of_nonneg_right h3 hMd.le
  constructor
  · apply (div_le_div_iff₀ hMd hd).2
    exact h1.trans h4
  · have comp : 1 - α * y / (α * y + (1 - α) * x) =
          (1 - α) * x / (α * y + (1 - α) * x) := by
      field_simp [ne_of_gt hd]
      ring
    have h6 : min α (1 - α) * m / M ≤ 1 - α * y / (α * y + (1 - α) * x) := by
      rw [comp]
      exact (div_le_div_iff₀ hMd hd).2 (h1.trans h5)
    linarith

open Finset in
theorem window_telescopes (a b : ℕ) (y : ℤ → ℝ) (α : ℝ) (N : ℤ) :
    let P := fun n : ℤ => α * ∑ i ∈ range (a + 1), y (n - i)
                    + (1 - α) * ∑ i ∈ range (b + 1), y (n - i)
    P N - P (N - 1) = y N - arithmetic α (y (N - (a+1 : ℕ))) (y (N - (b+1 : ℕ))) := by
  dsimp [arithmetic]
  have diff (k : ℕ) :
      (∑ i ∈ range (k + 1), y (N - i)) - (∑ i ∈ range (k + 1), y (N - 1 - i)) =
        y N - y (N - (k+1 : ℕ)) := by
    rw [sum_range_succ' (fun i : ℕ => y (N - i)), sum_range_succ (fun i : ℕ => y (N - 1 - i))]
    simp only [Nat.cast_zero, sub_zero, Nat.cast_succ]
    have he : (∑ i ∈ range k, y (N - ((i : ℤ) + 1))) =
        ∑ i ∈ range k, y (N - 1 - i) := by
      apply sum_congr rfl
      intro i hi
      congr 1
      ring
    rw [he]
    ring_nf
  simp only [Nat.cast_add, Nat.cast_one] at diff
  nlinarith only [congrArg (α * ·) (diff a), congrArg ((1 - α) * ·) (diff b)]


theorem coprime_delay_paths (a b n : ℕ) (ha : 0 < a) (hab : a.Coprime b)
    (hn : (2 * a - 1) * b ≤ n) :
    ∃ e f e' f' : ℕ, n = e*a + f*b ∧ n = e'*a + f'*b ∧
      f' = f + a ∧ e = e' + b := by
  let _ : NeZero a := ⟨ne_of_gt ha⟩
  let u := ZMod.unitOfCoprime b hab.symm
  let f := ((n : ZMod a) * ↑u⁻¹).val
  have hf : f < a := ZMod.val_lt _
  have hm : f*b ≡ n [MOD a] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [Nat.cast_mul]
    have hu : (b : ZMod a) = ↑u := by rfl
    rw [hu, show ((f : ℕ) : ZMod a) = (n : ZMod a) * ↑u⁻¹ from ZMod.natCast_zmod_val _]
    simp [mul_assoc]
  have hle : (f+a)*b ≤ n :=
    (Nat.mul_le_mul_right b (by omega : f+a ≤ 2*a-1)).trans hn
  have hle₀ : f*b ≤ n := (Nat.mul_le_mul_right b (by omega : f ≤ f+a)).trans hle
  have hm' : (f+a)*b ≡ n [MOD a] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    push_cast
    rw [ZMod.natCast_self, add_zero]
    simpa only [Nat.cast_mul] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hm
  obtain ⟨e', he'⟩ := (Nat.modEq_iff_dvd' hle).mp hm'
  refine ⟨e' + b, f, e', f + a, ?_, ?_, rfl, rfl⟩
  · calc
      n = n - (f+a)*b + (f+a)*b := (Nat.sub_add_cancel hle).symm
      _ = (e'+b)*a + f*b := by rw [he']; ring
  · calc
      n = n - (f+a)*b + (f+a)*b := (Nat.sub_add_cancel hle).symm
      _ = e'*a + (f+a)*b := by rw [he', mul_comm a e']

private theorem convex_path_step
    {δ c w L U s x y : ℝ} (hδ : 0 ≤ δ) (hc : 0 ≤ c)
    (hw₀ : δ ≤ w) (hw₁ : δ ≤ 1-w) (hs : s ∈ Set.Icc L U)
    (hx : x ∈ Set.Icc (c*s+(1-c)*L) (c*s+(1-c)*U))
    (hy : y ∈ Set.Icc L U) :
    arithmetic w x y ∈ Set.Icc ((δ*c)*s+(1-δ*c)*L) ((δ*c)*s+(1-δ*c)*U) := by
  have hw₀' : 0 ≤ w := hδ.trans hw₀
  have hw₁' : 0 ≤ 1-w := hδ.trans hw₁
  have hc' : 0 ≤ (w-δ)*c := mul_nonneg (sub_nonneg.mpr hw₀) hc
  constructor
  · change _ ≤ w*x + (1-w)*y
    nlinarith only [mul_le_mul_of_nonneg_left hx.1 hw₀',
      mul_le_mul_of_nonneg_left hy.1 hw₁',
      mul_le_mul_of_nonneg_left hs.1 hc']
  · change w*x + (1-w)*y ≤ _
    nlinarith only [mul_le_mul_of_nonneg_left hx.2 hw₀',
      mul_le_mul_of_nonneg_left hy.2 hw₁',
      mul_le_mul_of_nonneg_left hs.2 hc']

private theorem arithmetic_swap (w x y : ℝ) :
    arithmetic w x y = arithmetic (1-w) y x := by unfold arithmetic; ring

/-- Common-ancestor estimate with channel swaps, including the single-channel case. -/
theorem common_ancestor
    {S : Type*} (flip : S → S)
    (v : ℤ → S → ℝ) (a b : ℕ) (ha : 0 < a) (hab : a ≤ b)
    (N : ℤ) (δ L U : ℝ) (hδ₀ : 0 ≤ δ)
    (bounds : ∀ i : ℤ, N + 1 - b ≤ i → ∀ s, v i s ∈ Set.Icc L U)
    (rule : ∀ i : ℤ, N < i → ∀ s, ∃ w : ℝ, δ ≤ w ∧ δ ≤ 1-w ∧
      v i s = arithmetic w (v (i-a) (flip s)) (v (i-b) (flip s))) :
    ∀ e f : ℕ, ∀ s,
      let c := δ^(e+f)
      let y := v N (flip^[e+f] s)
      v (N + (e*a : ℕ) + (f*b : ℕ)) s ∈ Set.Icc (c*y+(1-c)*L) (c*y+(1-c)*U) := by
  intro e
  induction e with
  | zero =>
    intro f
    induction f with
    | zero => intro s; simp
    | succ f ih =>
      intro s
      let i : ℤ := N + ((f+1)*b : ℕ)
      have hi : N < i := by
        have hpos : (0 : ℤ) < ((f+1)*b : ℕ) := by exact_mod_cast Nat.mul_pos (Nat.succ_pos _) (ha.trans_le hab)
        exact lt_add_of_pos_right N hpos
      obtain ⟨w, hw, hcw, hr⟩ := rule i hi s
      have hn : (0 : ℤ) ≤ ((f+1)*b : ℕ) := Int.natCast_nonneg _
      have hbnd := bounds (i-a) (by omega) (flip s)
      have hidx : i - b = N + (f*b : ℕ) := by dsimp [i]; ring
      have he := ih (flip s)
      have hs := bounds N (by omega) (flip^[f+1] s)
      simp only [Nat.zero_add, Nat.zero_mul, Nat.cast_zero, add_zero] at he ⊢
      change _ ∈ Set.Icc _ _
      rw [hr, arithmetic_swap, hidx]
      simpa only [pow_succ', Function.iterate_succ_apply] using
        convex_path_step hδ₀ (pow_nonneg hδ₀ f) hcw (by linarith) hs he hbnd
  | succ e ih =>
    intro f s
    let i : ℤ := N + ((e+1)*a : ℕ) + (f*b : ℕ)
    have hi : N < i := by
      have hpos : (0 : ℤ) < ((e+1)*a : ℕ) := by exact_mod_cast Nat.mul_pos (Nat.succ_pos _) ha
      have hnon : (0 : ℤ) ≤ (f*b : ℕ) := Int.natCast_nonneg _
      exact lt_of_lt_of_le (lt_add_of_pos_right N hpos) (le_add_of_nonneg_right hnon)
    obtain ⟨w, hw, hcw, hr⟩ := rule i hi s
    have hbnd := bounds (i-b) (by omega) (flip s)
    have hidx : i - a = N + (e*a : ℕ) + (f*b : ℕ) := by dsimp [i]; ring
    have he := ih f (flip s)
    have hs := bounds N (by omega) (flip^[e+1+f] s)
    have hLen : e+1+f = e+f+1 := by omega
    change v i s ∈ Set.Icc _ _
    rw [hr, hidx, hLen]
    rw [hLen, Function.iterate_succ_apply] at hs
    simpa only [pow_succ', Function.iterate_succ_apply, hLen] using
      convex_path_step hδ₀ (pow_nonneg hδ₀ (e+f)) hw hcw hs he hbnd


def TailBounds {S : Type*} (v : ℤ → S → ℝ) (b : ℕ) (N : ℤ) (L U : ℝ) :=
  ∀ i : ℤ, N + 1 - b ≤ i → ∀ s, v i s ∈ Set.Icc L U

def Update {S : Type*} (v : ℤ → S → ℝ) (a b : ℕ) (flip : S → S) (δ : ℝ) :=
  ∀ i : ℤ, 0 < i → ∀ s, ∃ w : ℝ, δ ≤ w ∧ δ ≤ 1-w ∧
    v i s = arithmetic w (v (i-a) (flip s)) (v (i-b) (flip s))

theorem interval_invariant
    {S : Type*} {v : ℤ → S → ℝ} {a b : ℕ} {flip : S → S}
    (ha : 0 < a) (hab : a ≤ b) {δ L U : ℝ} (hδ : 0 ≤ δ)
    (rule : ∀ i : ℤ, 0 < i → ∀ s, v (i-a) (flip s) ∈ Set.Icc L U →
      v (i-b) (flip s) ∈ Set.Icc L U → ∃ w : ℝ, δ ≤ w ∧ δ ≤ 1-w ∧
      v i s = arithmetic w (v (i-a) (flip s)) (v (i-b) (flip s))) {N : ℤ} (hN : 0 ≤ N)
    (history : ∀ i : ℤ, i ∈ Set.Icc (N + 1 - b : ℤ) N → ∀ s, v i s ∈ Set.Icc L U) :
    TailBounds v b N L U := by
  let Q := fun n : ℕ => ∀ i : ℤ, N + 1 - b ≤ i → i - (N + 1 - b) = n →
      ∀ s, v i s ∈ Set.Icc L U
  have hall (n : ℕ) : Q n := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro i hi hn s
      by_cases h : i ≤ N
      · exact history _ ⟨hi,h⟩ s
      have ha' : N + 1 - ↑b ≤ i - ↑a := by omega
      have hb' : N + 1 - ↑b ≤ i - ↑b := by omega
      have hxa : 0 ≤ i - ↑a - (N + 1 - ↑b) := by omega
      have hxb : 0 ≤ i - ↑b - (N + 1 - ↑b) := by omega
      have h1 := Int.toNat_of_nonneg hxa
      have h2 := Int.toNat_of_nonneg hxb
      have hx := ih _ (by omega) _ ha' h1.symm (flip s)
      have hy := ih _ (by omega) _ hb' h2.symm (flip s)
      obtain ⟨w, hw₀, hw₁, hr⟩ := rule i (by omega) s hx hy
      rw [hr]
      unfold arithmetic
      exact ⟨by nlinarith only [mul_le_mul_of_nonneg_left hx.1 (hδ.trans hw₀),
        mul_le_mul_of_nonneg_left hy.1 (hδ.trans hw₁)],
        by nlinarith only [mul_le_mul_of_nonneg_left hx.2 (hδ.trans hw₀),
        mul_le_mul_of_nonneg_left hy.2 (hδ.trans hw₁)]⟩
  intro i hi s
  exact hall _ _ hi (Int.toNat_of_nonneg (by omega)).symm s

/-- One block contraction, with the exact old window endpoint as common ancestor. -/
theorem block_contract
    {S : Type*} {v : ℤ → S → ℝ} {a b h : ℕ} {flip : S → S} (s₀ : S)
    (ha : 0 < a) (hab : a ≤ b) (hbh : b ≤ h) {δ L U : ℝ}
    (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (rule : Update v a b flip δ) {N : ℤ} (hN : 0 ≤ N)
    (paths : ∀ ⦃n : ℕ⦄, h + 1 - b ≤ n → n ≤ h → ∀ s : S,
      ∃ e f : ℕ, n = e*a + f*b ∧ flip^[e+f] s = s₀)
    (old : TailBounds v b N L U) :
    let c := δ^h
    TailBounds v b (N + h) (c*v N s₀+(1-c)*L) (c*v N s₀+(1-c)*U) := by
  dsimp
  apply interval_invariant ha hab hδ (fun i hi s _ _ => rule i hi s) (by omega)
  intro i hi s
  let n := (i - N).toNat
  have hi₁ : N + (h : ℤ) + 1 - b ≤ i := hi.1
  have hi₂ : i ≤ N + h := hi.2
  have hn' : i - N = n := (Int.toNat_of_nonneg (by omega)).symm
  obtain ⟨e, f, hnf, hflip⟩ := paths (n:=n) (by omega) (by omega) s
  have hs := old N (by omega) s₀
  have step := common_ancestor flip v a b ha hab N δ L U hδ old
      (fun i hi s => rule i (hN.trans_lt hi) s) e f s
  dsimp at step
  rw [hflip] at step
  have he : e ≤ e*a := (Nat.le_mul_of_pos_right _ ha)
  have hf : f ≤ f*b := (Nat.le_mul_of_pos_right _ (ha.trans_le hab))
  have hpow : δ^h ≤ δ^(e+f) := pow_le_pow_of_le_one hδ hδ₁ (by omega)
  have hiEq : i = N + (e*a : ℕ) + (f*b : ℕ) := by
    have hh : (n : ℤ) = ↑(e*a) + ↑(f*b) := by exact_mod_cast hnf
    omega
  rw [hiEq]
  simp only [Nat.cast_mul]
  exact ⟨by nlinarith only [step.1, mul_nonneg (sub_nonneg.mpr hpow) (sub_nonneg.mpr hs.1)],
    by nlinarith only [step.2, mul_nonneg (sub_nonneg.mpr hpow) (sub_nonneg.mpr hs.2)]⟩


open Filter Topology in
theorem consensus
    {S : Type*} {v : ℤ → S → ℝ} {a b h : ℕ} {flip : S → S} (s₀ : S)
    (ha : 0 < a) (hab : a ≤ b) (hbh : b ≤ h) {δ L U : ℝ}
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (rule : Update v a b flip δ)
    (paths : ∀ ⦃n : ℕ⦄, h + 1 - b ≤ n → n ≤ h → ∀ s : S,
      ∃ e f : ℕ, n = e*a + f*b ∧ flip^[e+f] s = s₀)
    (old : TailBounds v b 0 L U) :
    ∃ l ∈ Set.Icc L U, ∀ s, Tendsto (fun n : ℕ => v n s) atTop (𝓝 l) := by
  let q := 1 - δ^h
  have hq₀ : 0 ≤ q := sub_nonneg.mpr (pow_le_one₀ hδ.le hδ₁)
  have hq₁ : q < 1 := sub_lt_self 1 (pow_pos hδ _)
  have envelopes (k : ℕ) : ∃ l u : ℝ, TailBounds v b (↑(k*h)) l u ∧
      u - l = q^k*(U-L) := by
    induction k with
    | zero => exact ⟨L, U, by simpa using old, by ring⟩
    | succ k ih =>
      obtain ⟨l,u,ht,hd⟩ := ih
      refine ⟨δ^h * v (↑(k*h)) s₀ + q*l, δ^h * v (↑(k*h)) s₀ + q*u, ?_, ?_⟩
      · simpa only [Nat.succ_mul, Nat.cast_add] using
          block_contract s₀ ha hab hbh hδ.le hδ₁ rule (by positivity) paths ht
      · rw [pow_succ]
        nlinarith only [congrArg (q * ·) hd]
  have q_tendsto : Tendsto (fun k : ℕ => q^k*(U-L)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq₀ hq₁).mul_const (U-L)
  have diameter (ε : ℝ) (hε : 0 < ε) :
      ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ s t,
        dist (v m s) (v n t) < ε := by
    obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp q_tendsto ε hε
    obtain ⟨l, u, ht, hd⟩ := envelopes k
    refine ⟨k*h, fun m hm n hn s t => ?_⟩
    have hx := ht m (by omega) s
    have hy := ht n (by omega) t
    have hh := hk k le_rfl
    rw [Real.dist_eq, sub_zero, ← hd] at hh
    rw [Real.dist_eq]
    have habs : |v m s - v n t| ≤ u-l := abs_le.mpr ⟨by linarith [hx.1,hy.2], by linarith [hx.2,hy.1]⟩
    exact habs.trans_lt ((le_abs_self _).trans_lt hh)
  have hC : CauchySeq (fun n : ℕ => v n s₀) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := diameter ε hε
    exact ⟨N, fun m hm n hn => hN m hm n hn s₀ s₀⟩
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete hC
  have limit_bounds : l ∈ Set.Icc L U := by
    refine ⟨ge_of_tendsto hl ?_, le_of_tendsto hl ?_⟩
    · exact Eventually.of_forall fun n => (old n (by omega) s₀).1
    · exact Eventually.of_forall fun n => (old n (by omega) s₀).2
  refine ⟨l, limit_bounds, fun s => Metric.tendsto_atTop.mpr ?_⟩
  intro ε hε
  obtain ⟨N, hN⟩ := diameter (ε/2) (by linarith)
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hl (ε/2) (by linarith)
  refine ⟨max N M, fun n hn => ?_⟩
  calc
    dist (v n s) l ≤ dist (v n s) (v n s₀) + dist (v n s₀) l := dist_triangle _ _ _
    _ < ε := by
      have h1 := hN n ((le_max_left _ _).trans hn) n ((le_max_left _ _).trans hn) s s₀
      have h2 := hM n ((le_max_right _ _).trans hn)
      linarith



theorem mean_lower_weight
    {α m M x y : ℝ} (ha : 0 < α) (hb : α < 1) (hm : 0 < m)
    (hx : x ∈ Set.Icc m M) (hy : y ∈ Set.Icc m M) (odd : Bool) :
    let δ := min α (1-α) * m/M
    ∃ w : ℝ, δ ≤ w ∧ δ ≤ 1-w ∧
      (if odd then harmonic α x y else arithmetic α x y) = arithmetic w x y := by
  dsimp
  have hMM := hx.1.trans hx.2
  have hM := hm.trans_le hMM
  have hmin : 0 < min α (1-α) := lt_min ha (by linarith)
  have h0 : min α (1-α)*m/M ≤ min α (1-α) := by
    apply (div_le_iff₀ hM).2
    exact mul_le_mul_of_nonneg_left hMM hmin.le
  cases odd
  · exact ⟨α, h0.trans (min_le_left _ _), h0.trans (min_le_right _ _), rfl⟩
  · obtain ⟨h1,h2⟩ := harmonic_convex_weight ha hb hm hx hy
    exact ⟨_, h1, by linarith, harmonic_as_convex ha hb (hm.trans_le hx.1) (hm.trans_le hy.1)⟩

theorem coprime_block_paths (a b : ℕ) (ha : 0 < a) (hab : a.Coprime b)
    {n : ℕ} (hn : 2*a*b+1-b ≤ n) :
    ∃ e f e' f' : ℕ, n = e*a + f*b ∧ n = e'*a + f'*b ∧ f'=f+a ∧ e=e'+b := by
  apply coprime_delay_paths a b n ha hab
  have hs : 1 ≤ 2*a := by omega
  have hs' : ((2*a)-1)*b + b = 2*a*b := by
    calc
      (2*a-1)*b + b = (2*a-1)*b + 1*b := by rw [one_mul]
      _ = 2*a*b := by rw [← Nat.add_mul, Nat.sub_add_cancel hs]
  omega

open Filter Topology in
theorem alternating_means_converge
    {a b : ℕ} (ha : 0 < a) (hle : a ≤ b) (hab : a.Coprime b)
    {α m M : ℝ} (hα : 0 < α) (hβ : α < 1) (hm : 0 < m) (hMM : m ≤ M)
    (y : ℤ → ℝ)
    (history : ∀ i : ℤ, i ∈ Set.Icc (1 - b : ℤ) 0 → y i ∈ Set.Icc m M)
    (rule : ∀ i : ℤ, 0 < i → y i =
      if i % 2 = 1 then harmonic α (y (i-a)) (y (i-b))
        else arithmetic α (y (i-a)) (y (i-b))) :
    ∃ l ∈ Set.Icc m M, Tendsto (fun n : ℕ => y n) atTop (𝓝 l) := by
  let v : ℤ → Unit → ℝ := fun i _ => y i
  let δ := min α (1-α)*m/M
  have hδ : 0 < δ := div_pos (mul_pos (lt_min hα (by linarith)) hm) (hm.trans_le hMM)
  have hδ₁ : δ ≤ 1 := by
    apply (div_le_iff₀ (hm.trans_le hMM)).2
    rw [one_mul]
    calc
      min α (1-α)*m ≤ 1*m := mul_le_mul_of_nonneg_right ((min_le_left _ _).trans hβ.le) hm.le
      _ = m := one_mul _
      _ ≤ M := hMM
  have local_rule (i : ℤ) (hi : 0 < i) (s : Unit)
      (hx : v (i-a) (id s) ∈ Set.Icc m M) (hy : v (i-b) (id s) ∈ Set.Icc m M) :
      ∃ w : ℝ, δ ≤ w ∧ δ ≤ 1-w ∧ v i s = arithmetic w (v (i-a) (id s)) (v (i-b) (id s)) := by
    obtain ⟨w, hw, hcw, hr⟩ := mean_lower_weight hα hβ hm hx hy (decide (i % 2 = 1))
    refine ⟨w, hw, hcw, ?_⟩
    change y i = _
    rw [rule i hi]
    simpa using hr
  have hist : TailBounds v b 0 m M := interval_invariant ha hle hδ.le local_rule le_rfl
    (by intro i hi s; apply history; simpa using hi)
  have global_rule : Update v a b id δ := by
    intro i hi s
    exact local_rule i hi s (hist _ (by omega) s) (hist _ (by omega) s)
  have hbh : b ≤ 2*a*b := by
    have hh : 1 ≤ 2*a := by omega
    simpa using Nat.mul_le_mul_right b hh
  obtain ⟨l, hl, ht⟩ := consensus () ha hle hbh hδ hδ₁ global_rule (by
    intro n hn _ s
    obtain ⟨e,f,_,_,hrep,_,_,_⟩ := coprime_block_paths a b ha hab hn
    exact ⟨e,f,hrep,by simp⟩) hist
  exact ⟨l, hl, ht ()⟩



theorem bool_block_paths (a b : ℕ) (ha : 0 < a) (hab : a.Coprime b)
    (hop : a % 2 ≠ b % 2) {n : ℕ} (hn : 2*a*b + 1 - b ≤ n) (s : Bool) :
    ∃ e f : ℕ, n = e*a + f*b ∧ Bool.not^[e+f] s = false := by
  obtain ⟨e,f,e',f',he,hf,he',hf'⟩ := coprime_block_paths a b ha hab hn
  have hnot : Function.Involutive Bool.not := by intro i; cases i <;> rfl
  have hpar : (e+f)%2 ≠ (e'+f')%2 := by omega
  cases s
  · by_cases h : (e+f)%2 = 0
    · exact ⟨e,f,he,by rw [hnot.iterate_even ⟨(e+f)/2, by omega⟩]; rfl⟩
    · exact ⟨e',f',hf,by rw [hnot.iterate_even ⟨(e'+f')/2, by omega⟩]; rfl⟩
  · by_cases h : (e+f)%2 = 1
    · exact ⟨e,f,he,by rw [hnot.iterate_odd ⟨(e+f)/2, by omega⟩]; rfl⟩
    · exact ⟨e',f',hf,by rw [hnot.iterate_odd ⟨(e'+f')/2, by omega⟩]; rfl⟩

open Filter Topology in
theorem reciprocal_channels_converge
    {a b : ℕ} (ha : 0 < a) (hle : a ≤ b) (hab : a.Coprime b) (hop : a % 2 ≠ b % 2)
    {α m M : ℝ} (hα : 0 < α) (hβ : α < 1) (hm : 0 < m) (hMM : m ≤ M)
    (u : ℤ → ℝ)
    (history : ∀ i : ℤ, i ∈ Set.Icc (1 - b : ℤ) 0 →
      u i ∈ Set.Icc m M ∧ (u i)⁻¹ ∈ Set.Icc m M)
    (rule : ∀ i : ℤ, 0 < i → u i = α / u (i-a) + (1-α) / u (i-b)) :
    Tendsto (fun n : ℕ => u n) atTop (𝓝 1) := by
  let v : ℤ → Bool → ℝ := fun i s => if s then (u i)⁻¹ else u i
  let δ := min α (1-α)*m/M
  have hδ : 0 < δ := div_pos (mul_pos (lt_min hα (by linarith)) hm) (hm.trans_le hMM)
  have hδ₁ : δ ≤ 1 := by
    apply (div_le_iff₀ (hm.trans_le hMM)).2
    rw [one_mul]
    calc
      min α (1-α)*m ≤ 1*m := mul_le_mul_of_nonneg_right ((min_le_left _ _).trans hβ.le) hm.le
      _ = m := one_mul _
      _ ≤ M := hMM
  have transformed (i : ℤ) (hi : 0 < i) (s : Bool) :
      v i s = if s then harmonic α (v (i-a) (!s)) (v (i-b) (!s))
              else arithmetic α (v (i-a) (!s)) (v (i-b) (!s)) := by
    cases s
    · simp [v, arithmetic, rule i hi, div_eq_mul_inv]
    · simp [v, harmonic, rule i hi]
  have local_rule (i : ℤ) (hi : 0 < i) (s : Bool)
      (hx : v (i-a) (!s) ∈ Set.Icc m M) (hy : v (i-b) (!s) ∈ Set.Icc m M) :
      ∃ w : ℝ, δ ≤ w ∧ δ ≤ 1-w ∧ v i s = arithmetic w (v (i-a) (!s)) (v (i-b) (!s)) := by
    obtain ⟨w, hw, hcw, hr⟩ := mean_lower_weight hα hβ hm hx hy s
    exact ⟨w,hw,hcw,(transformed i hi s).trans hr⟩
  have hist : TailBounds v b 0 m M := interval_invariant ha hle hδ.le local_rule le_rfl (by
    intro i hi s
    obtain ⟨hx,hy⟩ := history i (by simpa using hi)
    cases s <;> assumption)
  have global_rule : Update v a b Bool.not δ := by
    intro i hi s
    exact local_rule i hi s (hist _ (by omega) _) (hist _ (by omega) _)
  have hbh : b ≤ 2*a*b := by
    have hh : 1 ≤ 2*a := by omega
    simpa using Nat.mul_le_mul_right b hh
  obtain ⟨l, hl, ht⟩ := consensus false ha hle hbh hδ hδ₁ global_rule
      (fun _ hn _ => bool_block_paths a b ha hab hop hn) hist
  have hu : Tendsto (fun n : ℕ => u n) atTop (𝓝 l) := ht false
  have hv : Tendsto (fun n : ℕ => (u n)⁻¹) atTop (𝓝 l) := ht true
  have hlp : 0 < l := hm.trans_le hl.1
  have hl' : l⁻¹ = l := tendsto_nhds_unique (hu.inv₀ hlp.ne') hv
  have hone : l = 1 := by
    have h := inv_mul_cancel₀ hlp.ne'
    rw [hl'] at h
    nlinarith
  simpa only [hone] using hu



open Finset in
noncomputable def window (α : ℝ) (a b : ℕ) (y : ℤ → ℝ) (N : ℤ) : ℝ :=
  α * ∑ i ∈ range a, y (N-i) + (1-α) * ∑ i ∈ range b, y (N-i)

noncomputable def defect (α : ℝ) (a b : ℕ) (y : ℤ → ℝ) (N : ℤ) : ℝ :=
  if N % 2 = 1 then
    α*(1-α)*(y (N-a)-y (N-b))^2 / (α*y (N-b)+(1-α)*y (N-a))
  else 0

open Finset in
theorem exact_series_sum
    {α : ℝ} (hα : 0 < α) (hβ : α < 1) {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (y : ℤ → ℝ) (pos : ∀ i : ℤ, 1-b ≤ i → 0 < y i) (hab : a ≤ b)
    (rule : ∀ i : ℤ, 0 < i → y i =
      if i % 2 = 1 then harmonic α (y (i-a)) (y (i-b))
        else arithmetic α (y (i-a)) (y (i-b))) :
    ∀ N : ℕ, window α a b y N = window α a b y 0 -
      ∑ i ∈ range N, defect α a b y ((i : ℤ)+1) := by
  intro N
  induction N with
  | zero => simp
  | succ N ih =>
    have hs := window_telescopes (a-1) (b-1) y α ((N : ℤ)+1)
    have ha' : a - 1 + 1 = a := by omega
    have hb' : b - 1 + 1 = b := by omega
    dsimp at hs
    rw [ha', hb', add_sub_cancel_right] at hs
    have hac : ((a-1 : ℕ) : ℤ) + 1 = a := by omega
    have hbc : ((b-1 : ℕ) : ℤ) + 1 = b := by omega
    rw [hac, hbc] at hs
    change window α a b y ((N:ℤ)+1) - window α a b y N =
      y ((N:ℤ)+1) - arithmetic α (y ((N:ℤ)+1-a)) (y ((N:ℤ)+1-b)) at hs
    have hrule := rule ((N:ℤ)+1) (by omega)
    rw [hrule] at hs
    have sub_defect : window α a b y ((N:ℤ)+1) - window α a b y N =
        - defect α a b y ((N:ℤ)+1) := by
      unfold defect
      split_ifs at hs ⊢
      · have h1 := harmonic_defect hα hβ (pos ((N:ℤ)+1-a) (by omega))
          (pos ((N:ℤ)+1-b) (by omega))
        linarith
      · linarith
    rw [sum_range_succ, Nat.cast_succ, eq_sub_iff_add_eq]
    linarith

open Filter Topology Finset in
theorem window_limit
    {α : ℝ} (hα : 0 < α) (hβ : α < 1) {a b : ℕ} (ha : 0 < a)
    (y : ℤ → ℝ) {l : ℝ} (ht : Tendsto (fun n : ℕ => y n) atTop (𝓝 l)) :
    Tendsto (fun n : ℕ => window α a b y n / (α*a+(1-α)*b)) atTop (𝓝 l) := by
  have shift (i : ℕ) : Tendsto (fun n : ℕ => y ((n:ℤ)-i)) atTop (𝓝 l) := by
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp ht ε hε
    refine ⟨N+i, fun n hn => ?_⟩
    rw [← Int.ofNat_sub (by omega : i ≤ n)]
    exact hN (n-i) (by omega)
  have h1 (k : ℕ) :
      Tendsto (fun n : ℕ => ∑ i ∈ range k, y ((n:ℤ)-i)) atTop (𝓝 (k*l)) := by
    simpa using tendsto_finsetSum (range k) (fun i _ => shift i)
  have w := ((h1 a).const_mul α).add ((h1 b).const_mul (1-α))
  have hprod : α*(a*l)+(1-α)*(b*l) = l*(α*a+(1-α)*b) := by ring
  have hnzero : (α*(a:ℝ)+(1-α)*(b:ℝ)) ≠ 0 := by
    have hapos : (0:ℝ) < (a:ℝ) := by exact_mod_cast ha
    positivity
  have w' := w.div_const (α*a+(1-α)*b)
  rw [hprod, mul_div_cancel_right₀ _ hnzero] at w'
  exact w'

open Filter Topology Finset in
theorem basin_series
    {α : ℝ} (hα : 0 < α) (hβ : α < 1) {a b : ℕ} (ha : 0 < a) (hle : a ≤ b)
    (y : ℤ → ℝ) (pos : ∀ i : ℤ, 1-b ≤ i → 0 < y i)
    (rule : ∀ i : ℤ, 0 < i → y i =
      if i % 2 = 1 then harmonic α (y (i-a)) (y (i-b))
        else arithmetic α (y (i-a)) (y (i-b)))
    {l : ℝ} (ht : Tendsto (fun n : ℕ => y n) atTop (𝓝 l)) :
    Tendsto (fun N : ℕ => (window α a b y 0 -
      ∑ i ∈ range N, defect α a b y ((i:ℤ)+1))/(α*a+(1-α)*b)) atTop (𝓝 l) := by
  convert window_limit hα hβ ha y ht using 1
  funext N
  rw [exact_series_sum hα hβ ha (ha.trans_le hle) y pos hle rule N]


noncomputable def gauge (u : ℤ → ℝ) (i : ℤ) : ℝ :=
  if i % 2 = 1 then (u i)⁻¹ else u i

theorem gauge_recurrence
    {a b : ℕ} (hoa : a % 2 = 1) (hob : b % 2 = 1) (α : ℝ) (u : ℤ → ℝ)
    (rule : ∀ i : ℤ, 0 < i → u i = α / u (i-a) + (1-α) / u (i-b)) :
    ∀ i : ℤ, 0 < i → gauge u i =
      if i % 2 = 1 then harmonic α (gauge u (i-a)) (gauge u (i-b))
        else arithmetic α (gauge u (i-a)) (gauge u (i-b)) := by
  intro i hi
  have ma : (a : ℤ) % 2 = 1 := by exact_mod_cast hoa
  have mb : (b : ℤ) % 2 = 1 := by exact_mod_cast hob
  by_cases h : i % 2 = 1
  · have hia : (i-a) % 2 ≠ 1 := by omega
    have hib : (i-b) % 2 ≠ 1 := by omega
    simp [gauge, h, hia, hib, harmonic, rule i hi]
  · have hia : (i-a) % 2 = 1 := by omega
    have hib : (i-b) % 2 = 1 := by omega
    simp [gauge, h, hia, hib, arithmetic, rule i hi, div_eq_mul_inv]

theorem harmonic_scale (α r x y : ℝ) :
    harmonic α (r*x) (r*y) = r * harmonic α x y := by
  unfold harmonic
  have h : α / (r*x) + (1-α)/(r*y) = (α / x + (1-α)/y) / r := by
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [h, inv_div, div_eq_mul_inv]

open Filter Topology Finset in
theorem exact_coprime_basin
    {a b : ℕ} (ha : 0 < a) (hle : a ≤ b) (hab : a.Coprime b)
    (hoa : a % 2 = 1) (hob : b % 2 = 1)
    {α m M : ℝ} (hα : 0 < α) (hβ : α < 1) (hm : 0 < m) (hMM : m ≤ M)
    (u : ℤ → ℝ)
    (history : ∀ i : ℤ, i ∈ Set.Icc (1-b : ℤ) 0 → gauge u i ∈ Set.Icc m M)
    (pos : ∀ i : ℤ, 1-b ≤ i → 0 < u i)
    (rule : ∀ i : ℤ, 0 < i → u i = α / u (i-a) + (1-α) / u (i-b)) :
    ∃ l ∈ Set.Icc m M,
      Tendsto (fun n : ℕ => gauge u n) atTop (𝓝 l) ∧
      Tendsto (fun N : ℕ => (window α a b (gauge u) 0 -
        ∑ i ∈ range N, defect α a b (gauge u) ((i:ℤ)+1))/(α*a+(1-α)*b)) atTop (𝓝 l) ∧
      (∀ c : ℝ, Tendsto (fun n : ℕ => gauge u n) atTop (𝓝 c) ↔ c = l) := by
  have gauged_rule := gauge_recurrence hoa hob α u rule
  have ypos (i : ℤ) (hi : 1-b ≤ i) : 0 < gauge u i := by
    unfold gauge
    split_ifs
    · exact inv_pos.mpr (pos i hi)
    · exact pos i hi
  obtain ⟨l,hl,ht⟩ := alternating_means_converge ha hle hab hα hβ hm hMM (gauge u) history gauged_rule
  refine ⟨l,hl,ht,basin_series hα hβ ha hle (gauge u) ypos gauged_rule ht,fun c => ?_⟩
  exact ⟨fun hc => tendsto_nhds_unique hc ht,fun hc => hc ▸ ht⟩

open Filter Topology in
theorem even_odd_phase
    (u : ℤ → ℝ) {c : ℝ} (hc : 0 < c)
    (ht : Tendsto (fun n : ℕ => gauge u n) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => u (2*n : ℕ)) atTop (𝓝 c) ∧
    Tendsto (fun n : ℕ => u (2*n+1 : ℕ)) atTop (𝓝 c⁻¹) := by
  have htNat (i : ℕ) : Tendsto (fun n : ℕ => 2*n+i) atTop atTop := by
    refine tendsto_atTop.mpr (fun N => eventually_atTop.mpr ⟨N, fun n hn => ?_⟩)
    omega
  have he := ht.comp (htNat 0)
  have ho := (ht.inv₀ hc.ne').comp (htNat 1)
  constructor
  · convert he using 1
    funext n
    simp [gauge]
  · convert ho using 1
    funext n
    simp [gauge]



open Filter Topology in
theorem projective_basin_scale
    {a b : ℕ} (ha : 0 < a) (hle : a ≤ b) (α r : ℝ) (y z : ℤ → ℝ)
    (history : ∀ i : ℤ, i ∈ Set.Icc (1-b : ℤ) 0 → z i = r*y i)
    (hy : ∀ i : ℤ, 0 < i → y i =
      if i % 2 = 1 then harmonic α (y (i-a)) (y (i-b))
        else arithmetic α (y (i-a)) (y (i-b)))
    (hz : ∀ i : ℤ, 0 < i → z i =
      if i % 2 = 1 then harmonic α (z (i-a)) (z (i-b))
        else arithmetic α (z (i-a)) (z (i-b)))
    {l : ℝ} (hl : l ≠ 0) (ht : Tendsto (fun n : ℕ => y n) atTop (𝓝 l)) :
    ∀ c : ℝ, Tendsto (fun n : ℕ => z n) atTop (𝓝 c) ↔ r = c/l := by
  let Q (N : ℕ) := ∀ i : ℤ, 1-b ≤ i → i-(1-b) = N → z i = r*y i
  have hall (N : ℕ) : Q N := by
    induction N using Nat.strong_induction_on with
    | ind N ih =>
      intro i hi hn
      by_cases h : i ≤ 0
      · exact history i ⟨hi,h⟩
      have ha₀ : 1-(b:ℤ) ≤ i-(a:ℤ) := by omega
      have hb₀ : 1-(b:ℤ) ≤ i-(b:ℤ) := by omega
      have h1 : i-a-(1-(b:ℤ)) = (i-a-(1-(b:ℤ))).toNat :=
        (Int.toNat_of_nonneg (by omega)).symm
      have h2 : i-b-(1-(b:ℤ)) = (i-b-(1-(b:ℤ))).toNat :=
        (Int.toNat_of_nonneg (by omega)).symm
      have hza := ih _ (by omega) _ ha₀ h1
      have hzb := ih _ (by omega) _ hb₀ h2
      rw [hz i (by omega), hza, hzb, hy i (by omega)]
      split_ifs
      · exact harmonic_scale α r _ _
      · unfold arithmetic; ring
  have hz' : (fun n : ℕ => z n) = fun n : ℕ => r*y n := by
    funext n
    have hi : (1-(b:ℤ)) ≤ n := by omega
    exact hall _ _ hi (Int.toNat_of_nonneg (by omega)).symm
  intro c
  rw [hz']
  have ht' := ht.const_mul r
  refine ⟨fun hc => (eq_div_iff hl).2 (tendsto_nhds_unique ht' hc), ?_⟩
  intro hc
  exact ((eq_div_iff hl).mp hc) ▸ ht'

#print axioms exact_coprime_basin
#print axioms reciprocal_channels_converge
#print axioms even_odd_phase
#print axioms projective_basin_scale

end ReciprocalBasin
