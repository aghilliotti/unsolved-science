import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

namespace LineCompletion

/-- The scalar inequality used after applying the Euclidean triangle inequality. -/
theorem reverse_lorentz_bound {A B u v : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huA : u ≤ A) (hvB : v ≤ B) :
    Real.sqrt (A^2 - u^2) + Real.sqrt (B^2 - v^2) ≤
      Real.sqrt ((A+B)^2 - (u+v)^2) := by
  have hA : 0 ≤ A := le_trans hu huA
  have hB : 0 ≤ B := le_trans hv hvB
  have hAsq : 0 ≤ A^2-u^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr huA) (add_nonneg hA hu)]
  have hBsq : 0 ≤ B^2-v^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hvB) (add_nonneg hB hv)]
  have hsum : 0 ≤ (A+B)^2-(u+v)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr (add_le_add huA hvB))
      (add_nonneg (add_nonneg hA hB) (add_nonneg hu hv))]
  have hprod : 0 ≤ A*B-u*v := by
    exact sub_nonneg.mpr (mul_le_mul huA hvB hv hA)
  have ha := Real.sq_sqrt hAsq
  have hb := Real.sq_sqrt hBsq
  have hs := Real.sq_sqrt hsum
  have hcross : Real.sqrt (A^2-u^2) * Real.sqrt (B^2-v^2) ≤ A*B-u*v := by
    have hsq :
        (Real.sqrt (A^2-u^2) * Real.sqrt (B^2-v^2))^2 ≤ (A*B-u*v)^2 := by
      rw [mul_pow, ha, hb]
      nlinarith [sq_nonneg (A*v-B*u)]
    by_contra! h
    nlinarith [mul_pos (sub_pos.mpr h) (add_pos_of_pos_of_nonneg
      (lt_of_le_of_lt hprod h) hprod)]
  have ha0 := Real.sqrt_nonneg (A^2-u^2)
  have hb0 := Real.sqrt_nonneg (B^2-v^2)
  have hs0 := Real.sqrt_nonneg ((A+B)^2-(u+v)^2)
  by_contra! h
  nlinarith [mul_pos (sub_pos.mpr h) (add_pos_of_nonneg_of_pos
    (add_nonneg ha0 hb0) (lt_of_le_of_lt hs0 h))]

def tripartiteEdges (a b c : ℤ) : ℤ := a*b + a*c + b*c

theorem balancing_gain (a b c : ℤ) :
    tripartiteEdges (a-1) (b+1) c - tripartiteEdges a b c = a-b-1 := by
  unfold tripartiteEdges
  ring

theorem tripartite_six_edge_counts (k : ℤ) :
    tripartiteEdges k (k+1) (k+2) = 3*k^2+6*k+2 ∧
      tripartiteEdges (k+1) (k+1) (k+1) = 3*k^2+6*k+3 := by
  constructor <;> unfold tripartiteEdges <;> ring

end LineCompletion

#print axioms LineCompletion.reverse_lorentz_bound
#print axioms LineCompletion.balancing_gain
#print axioms LineCompletion.tripartite_six_edge_counts

namespace LineCompletion

def split3 (p q r v : ℤ) : Prop :=
  (∀ a b c : ℤ, 0 ≤ a → a ≤ p → 0 ≤ b → b ≤ q → 0 ≤ c → c ≤ r →
    min (tripartiteEdges a b c) (tripartiteEdges (p-a) (q-b) (r-c)) ≤ v) ∧
  ∃ a b c : ℤ, 0 ≤ a ∧ a ≤ p ∧ 0 ≤ b ∧ b ≤ q ∧ 0 ≤ c ∧ c ≤ r ∧
    min (tripartiteEdges a b c) (tripartiteEdges (p-a) (q-b) (r-c)) = v

lemma int_sq_ge_self (x : ℤ) : x ≤ x^2 := by
  by_cases h : 0 ≤ x
  · by_cases hx : x = 0
    · simp [hx]
    · have hh : 1 ≤ x := by omega
      nlinarith [mul_nonneg h (show 0 ≤ x-1 by omega)]
  · nlinarith [sq_nonneg x]

lemma exact_balance (a b c k s : ℤ) (h : a+b+c=3*k+s) :
    tripartiteEdges a b c ≤ 3*k^2+2*k*s+s*(s-1)/2 := by
  have hs : (a-k)+(b-k)+(c-k) = s := by omega
  have hsq := calc
    s = (a-k)+(b-k)+(c-k) := hs.symm
    _ ≤ (a-k)^2+(b-k)^2+(c-k)^2 := by
      linarith [int_sq_ge_self (a-k),int_sq_ge_self (b-k),int_sq_ge_self (c-k)]
  have hm : 2 * (s*(s-1)/2) = s*(s-1) := by
    have hd : 2 ∣ s*(s-1) := by
      have he : s % 2 = 0 ∨ (s-1) % 2 = 0 := by omega
      rcases he with he|he
      · exact dvd_mul_of_dvd_left (Int.dvd_of_emod_eq_zero he) _
      · exact dvd_mul_of_dvd_right (Int.dvd_of_emod_eq_zero he) _
    exact Int.mul_ediv_cancel' hd
  have h2 := congrArg (fun t : ℤ => t^2) hs
  unfold tripartiteEdges
  nlinarith only [hsq, hm, h2, congrArg (fun t : ℤ => k*t) hs]

lemma at_most_balance (a b c k s : ℤ) (_ha : 0≤a) (hb : 0≤b) (hc : 0≤c)
    (h : a+b+c≤3*k+s) :
    tripartiteEdges a b c ≤ 3*k^2+2*k*s+s*(s-1)/2 := by
  let d := 3*k+s-a-b-c
  have hd : 0 ≤ d := by dsimp [d]; omega
  have hpad : tripartiteEdges a b c ≤ tripartiteEdges (a+d) b c := by
    unfold tripartiteEdges
    nlinarith only [mul_nonneg hd (add_nonneg hb hc)]
  exact le_trans hpad (exact_balance (a+d) b c k s (by dsimp [d]; omega))

lemma split_bound (p q r k s : ℤ) (hs : p+q+r ≤ 2*(3*k+s)+1) :
    ∀ a b c : ℤ, 0 ≤ a → a ≤ p → 0 ≤ b → b ≤ q → 0 ≤ c → c ≤ r →
      min (tripartiteEdges a b c) (tripartiteEdges (p-a) (q-b) (r-c)) ≤
        3*k^2+2*k*s+s*(s-1)/2 := by
  intro a b c ha hap hb hbq hc hcr
  by_cases h : a+b+c ≤ 3*k+s
  · exact le_trans (min_le_left ..) (at_most_balance a b c k s ha hb hc h)
  · exact le_trans (min_le_right ..) (at_most_balance (p-a) (q-b) (r-c) k s
      (by omega) (by omega) (by omega) (by omega))

end LineCompletion

namespace LineCompletion

lemma top_balanced (a b c k : ℤ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c)
    (h : a+b+c≤3*k) (he : 3*k^2 ≤ tripartiteEdges a b c) :
    a=k ∧ b=k ∧ c=k := by
  have ht : a+b+c=3*k := by
    by_contra hh
    have hcap := at_most_balance a b c (k-1) 2 ha hb hc (by omega)
    norm_num at hcap
    nlinarith only [he, hcap, show 1 ≤ k by omega]
  have h1 := congrArg (fun x : ℤ => x^2) ht
  have h2 := congrArg (fun x : ℤ => k*x) ht
  have hs : (a-k)^2+(b-k)^2+(c-k)^2 ≤ 0 := by
    unfold tripartiteEdges at he
    nlinarith only [h1, h2, he]
  obtain ⟨ha0,hb0,hc0⟩ : (a-k)^2=0 ∧ (b-k)^2=0 ∧ (c-k)^2=0 := by
    exact ⟨by nlinarith only [hs,sq_nonneg (a-k),sq_nonneg (b-k),sq_nonneg (c-k)],
        by nlinarith only [hs,sq_nonneg (a-k),sq_nonneg (b-k),sq_nonneg (c-k)],
        by nlinarith only [hs,sq_nonneg (a-k),sq_nonneg (b-k),sq_nonneg (c-k)]⟩
  simp at ha0 hb0 hc0
  exact ⟨by omega, by omega, by omega⟩

lemma exceptional_upper (k : ℤ) :
    ∀ a b c : ℤ, 0 ≤ a → a ≤ 2*k+1 → 0 ≤ b → b ≤ 2*k+2 → 0 ≤ c → c ≤ 2*k+3 →
      min (tripartiteEdges a b c) (tripartiteEdges (2*k+1-a) (2*k+2-b) (2*k+3-c))
        ≤ 3*k^2+6*k+2 := by
  intro a b c ha hap hb hbq hc hcr
  by_contra! hn
  obtain ⟨ha',hb'⟩ := lt_min_iff.mp hn
  have haedge : 3*(k+1)^2 ≤ tripartiteEdges a b c := by
    have h' : 3*k^2+6*k+3 ≤ tripartiteEdges a b c := by omega
    nlinarith only [h']
  have hbedge : 3*(k+1)^2 ≤ tripartiteEdges (2*k+1-a) (2*k+2-b) (2*k+3-c) := by
    have h' : 3*k^2+6*k+3 ≤ tripartiteEdges (2*k+1-a) (2*k+2-b) (2*k+3-c) := by omega
    nlinarith only [h']
  by_cases hs : a+b+c≤3*(k+1)
  · obtain ⟨rfl,rfl,rfl⟩ := top_balanced a b c (k+1) ha hb hc hs haedge
    have held := top_balanced (2*k+1-(k+1)) (2*k+2-(k+1)) (2*k+3-(k+1)) (k+1)
        (by omega) (by omega) (by omega) (by omega) hbedge
    omega
  · obtain ⟨h₁,h₂,h₃⟩ := top_balanced (2*k+1-a) (2*k+2-b) (2*k+3-c) (k+1)
        (by omega) (by omega) (by omega) (by omega) hbedge
    have held := top_balanced a b c (k+1) ha hb hc (by omega) haedge
    omega

theorem tripartite_formulas (k : ℤ) (hk : 0≤k) :
    split3 (2*k) (2*k) (2*k) (3*k^2) ∧
    split3 (2*k) (2*k) (2*k+1) (3*k^2) ∧
    split3 (2*k) (2*k+1) (2*k+2) (3*k^2+2*k) ∧
    split3 (2*k) (2*k+1) (2*k+1) (3*k^2+2*k) ∧
    split3 (2*k+1) (2*k+2) (2*k+2) (3*k^2+4*k+1) ∧
    split3 (2*k+1) (2*k+2) (2*k+3) (3*k^2+6*k+2) ∧
    split3 (2*k+1) (2*k+1) (2*k+2) (3*k^2+4*k+1) ∧
    split3 (2*k+1) (2*k+1) (2*k+1) (3*k^2+2*k) := by
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · simpa using split_bound (2*k) (2*k) (2*k) k 0 (by omega)
  · refine ⟨k,k,k,by omega,by omega,by omega,by omega,by omega,by omega,?_⟩
    unfold tripartiteEdges
    ring_nf
    simp
  · simpa using split_bound (2*k) (2*k) (2*k+1) k 0 (by omega)
  · refine ⟨k,k,k,by omega,by omega,by omega,by omega,by omega,by omega,?_⟩
    rw [min_eq_left] <;> unfold tripartiteEdges <;> nlinarith only [hk]
  · simpa using split_bound (2*k) (2*k+1) (2*k+2) k 1 (by omega)
  · refine ⟨k,k,k+1,by omega,by omega,by omega,by omega,by omega,by omega,?_⟩
    rw [min_eq_left] <;> unfold tripartiteEdges <;> nlinarith only [hk]
  · simpa using split_bound (2*k) (2*k+1) (2*k+1) k 1 (by omega)
  · refine ⟨k,k,k+1,by omega,by omega,by omega,by omega,by omega,by omega,?_⟩
    rw [min_eq_left] <;> unfold tripartiteEdges <;> nlinarith only [hk]
  · simpa [show 2*k*2=4*k by ring] using split_bound (2*k+1) (2*k+2) (2*k+2) k 2 (by omega)
  · refine ⟨k,k+1,k+1,by omega,by omega,by omega,by omega,by omega,by omega,?_⟩
    rw [min_eq_left] <;> unfold tripartiteEdges <;> nlinarith only [hk]
  · exact exceptional_upper k
  · refine ⟨k,k+1,k+2,by omega,by omega,by omega,by omega,by omega,by omega,?_⟩
    rw [min_eq_left] <;> unfold tripartiteEdges <;> nlinarith only [hk]
  · simpa [show 2*k*2=4*k by ring] using split_bound (2*k+1) (2*k+1) (2*k+2) k 2 (by omega)
  · refine ⟨k,k+1,k+1,by omega,by omega,by omega,by omega,by omega,by omega,?_⟩
    rw [min_eq_left] <;> unfold tripartiteEdges <;> nlinarith only [hk]
  · simpa using split_bound (2*k+1) (2*k+1) (2*k+1) k 1 (by omega)
  · refine ⟨k,k,k+1,by omega,by omega,by omega,by omega,by omega,by omega,?_⟩
    rw [min_eq_left] <;> unfold tripartiteEdges <;> nlinarith only [hk]

end LineCompletion

namespace LineCompletion
open scoped BigOperators

def quadratic {R : Type*} [CommRing R] {r : ℕ} (x : Fin r → R) : R :=
  (∑ i, x i)^2 - ∑ i, (x i)^2

def splitScore {r : ℕ} (n x : Fin r → ℤ) : ℤ :=
  min (quadratic x) (quadratic (n-x))

def optimum {r : ℕ} (n : Fin r → ℤ) (v : ℤ) : Prop :=
  (∀ x, (∀ i, 0 ≤ x i ∧ x i ≤ n i) → splitScore n x ≤ v) ∧
    ∃ x, (∀ i, 0 ≤ x i ∧ x i ≤ n i) ∧ splitScore n x = v

lemma sum_sq_cap {r : ℕ} (k : ℤ) (x : Fin r → ℤ) :
    (2*k+1)*(∑ i, x i) - (r:ℤ)*k*(k+1) ≤ ∑ i, (x i)^2 := by
  have H := Finset.sum_le_sum (s := Finset.univ) (fun i _ => int_sq_ge_self (x i-k))
  have h1 : (∑ i : Fin r, (x i - k)) = (∑ i, x i) - (r:ℤ)*k := by
    rw [Finset.sum_sub_distrib]
    simp [mul_comm]
  have h2 : (∑ i : Fin r, (x i-k)^2) = (∑ i,(x i)^2) - 2*k*(∑ i, x i) + (r:ℤ)*k^2 := by
    calc
      (∑ i : Fin r, (x i-k)^2) = ∑ i : Fin r, ((x i)^2 - (2*k)*x i + k^2) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [h1,h2] at H
  nlinarith only [H]

def balancedScore (r : ℕ) (k s : ℤ) : ℤ :=
  ((r:ℤ)*k+s)^2 - ((r:ℤ)*k^2+s*(2*k+1))

lemma balance_upper {r : ℕ} (hr : 2 ≤ r) (k s : ℤ) (hk : 0≤k) (hs : 0≤s)
    (x : Fin r → ℤ) (hx : ∀ i, 0≤x i) (ht : (∑ i, x i) ≤ (r:ℤ)*k+s) :
    quadratic x ≤ balancedScore r k s := by
  let T := ∑ i, x i
  let M := (r:ℤ)*k+s
  have hT : 0≤T := Finset.sum_nonneg (fun i _ => hx i)
  have hM : 2*k ≤ M := by
    have hrI : 2≤(r:ℤ) := by exact_mod_cast hr
    dsimp [M]
    nlinarith only [hs, mul_nonneg (sub_nonneg.mpr hrI) hk]
  by_cases ht0 : T=0
  · have hzero : ∀ i, x i=0 := by
      intro i
      have hi := Finset.single_le_sum (f := x) (s := Finset.univ) (fun j _=>hx j)
        (Finset.mem_univ i)
      change x i ≤ T at hi
      have hi0 := hx i
      omega
    have hi0 : quadratic x = 0 := by simp [quadratic, hzero]
    rw [hi0]
    unfold balancedScore
    change 0 ≤ M^2 - ((r:ℤ)*k^2+s*(2*k+1))
    have hmul := mul_nonneg (show 0≤M-k by omega)
      (mul_nonneg (show 0≤(r:ℤ) by positivity) hk)
    have hother : 0≤(M-2*k-1)*s := by
      by_cases hzero : s=0
      · simp [hzero]
      · have hPos : 1≤s := by omega
        have hrI : 2≤(r:ℤ) := by exact_mod_cast hr
        apply mul_nonneg _ hs
        dsimp [M]
        nlinarith only [hPos, mul_nonneg (sub_nonneg.mpr hrI) hk]
    dsimp [M] at hmul hother ⊢
    nlinarith only [hmul,hother]
  · have hT1 : 1≤T := by omega
    have hdiff := mul_nonneg (show 0≤M-T from sub_nonneg.mpr ht)
      (show 0≤M+T-2*k-1 by omega)
    have cap := sum_sq_cap k x
    change (2*k+1)*T-(r:ℤ)*k*(k+1) ≤ ∑ i,(x i)^2 at cap
    unfold balancedScore quadratic
    change T^2 - ∑ i,(x i)^2 ≤ M^2-((r:ℤ)*k^2+s*(2*k+1))
    dsimp [M] at hdiff ⊢
    nlinarith only [hdiff, cap]

end LineCompletion

namespace LineCompletion
open scoped BigOperators

lemma score_zero_one {r : ℕ} (k : ℤ) (b : Fin r → ℤ)
    (hb : ∀ i, b i=0 ∨ b i=1) :
    quadratic (fun i => k+b i) = balancedScore r k (∑ i, b i) := by
  have sq : ∀ i, (k+b i)^2 = k^2+(2*k+1)*b i := by
    intro i
    rcases hb i with h|h <;> rw [h] <;> ring
  simp only [quadratic,balancedScore,sq,Finset.sum_add_distrib,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [← Finset.mul_sum, mul_comm (2*k+1)]

lemma balanced_monotone {r : ℕ} (hr : 2 ≤ r) (k s t : ℤ)
    (hk : 0≤k) (hs : 0≤s) (hst : s≤t) :
    balancedScore r k s ≤ balancedScore r k t := by
  by_cases h : s=t
  · simp [h]
  · have hrI : 2≤(r:ℤ) := by exact_mod_cast hr
    have term : 0≤2*((r:ℤ)-1)*k+s+t-1 := by
      have hpos : 1≤s+t := by omega
      nlinarith only [hpos,mul_nonneg (show 0≤(r:ℤ)-1 by omega) hk]
    unfold balancedScore
    nlinarith only [mul_nonneg (sub_nonneg.mpr hst) term]

theorem equal_odd_optimum {r : ℕ} (hr : 2 ≤ r) (k : ℤ) (hk : 0≤k) :
    optimum (fun _ : Fin r => 2*k+1) (balancedScore r k ((r/2 : ℕ) : ℤ)) := by
  let s : ℕ := r/2
  have hsr : s<r := by dsimp [s]; omega
  have hs0 : 0≤(s:ℤ) := by positivity
  have hs1 : 2*(s:ℤ)≤(r:ℤ) := by dsimp [s]; omega
  have hs2 : (r:ℤ)≤2*(s:ℤ)+1 := by dsimp [s]; omega
  have hsum : (∑ _ : Fin r, (2*k+1)) = (r:ℤ)*(2*k+1) := by simp
  change optimum (fun _ : Fin r => 2*k+1) (balancedScore r k (s:ℤ))
  constructor
  · intro x hx
    let y : Fin r → ℤ := fun i => 2*k+1-x i
    change min (quadratic x) (quadratic y) ≤ _
    by_cases h : (∑ i, x i) ≤ (r:ℤ)*k+s
    · exact le_trans (min_le_left ..) (balance_upper hr k s hk hs0 x (fun i => (hx i).1) h)
    · have hy : (∑ i, y i) ≤ (r:ℤ)*k+s := by
        simp [y,Finset.sum_sub_distrib,hsum]
        nlinarith only [show (r:ℤ)*k+s+1≤∑ i,x i by omega,hs2]
      exact le_trans (min_le_right ..) (balance_upper hr k s hk hs0 y
        (fun i => sub_nonneg.mpr (hx i).2) hy)
  · let cut : Fin r := ⟨s,hsr⟩
    let b : Fin r → ℤ := fun i => if i<cut then 1 else 0
    have hb : ∀ i, b i=0 ∨ b i=1 := by intro i; dsimp [b]; split <;> simp
    have hb_sum : (∑ i, b i) = (s:ℤ) := by
      have hfilter : Finset.univ.filter (fun i : Fin r=> i<cut) = Finset.Iio cut := by
        ext i
        simp
      simp [b,hfilter,Fin.card_Iio,cut]
    have hb' : ∀ i, 1-b i=0 ∨ 1-b i=1 := by
      intro i
      rcases hb i with h|h <;> simp [h]
    have hb'_sum : (∑ i, (1-b i)) = (r:ℤ)-s := by
      simp [Finset.sum_sub_distrib,hb_sum]
    refine ⟨fun i => k+b i, fun i => ?_, ?_⟩
    · rcases hb i with h|h <;> simp only [h] <;> omega
    · unfold splitScore
      have hy : ((fun _ : Fin r => 2*k+1) - fun i => k+b i) =
            (fun i => k+(1-b i)) := by
        funext i
        change 2*k+1-(k+b i) = k+(1-b i)
        ring
      rw [hy,score_zero_one k b hb,score_zero_one k (fun i=>1-b i) hb',hb_sum,hb'_sum]
      exact min_eq_left (balanced_monotone hr k s ((r:ℤ)-s) hk hs0 (by omega))

end LineCompletion

namespace LineCompletion
open scoped BigOperators

lemma root_balance {r : ℕ} (a : Fin r → ℝ) (ha : ∀ i, 0≤a i) :
    Real.sqrt (∑ i, (a i)^2) ≤ ∑ i, a i := by
  have hsum : 0≤∑ i,a i := Finset.sum_nonneg (fun i _ => ha i)
  have hsq : (∑ i, (a i)^2) ≤ (∑ i, a i)^2 := by
    calc
      (∑ i, (a i)^2) ≤ ∑ i, (∑ j,a j)*a i :=
        Finset.sum_le_sum (fun i _ => by
          rw [pow_two]
          exact mul_le_mul_of_nonneg_right
            (Finset.single_le_sum (s := Finset.univ) (fun j _ =>ha j) (Finset.mem_univ i)) (ha i))
      _ = _ := by rw [← Finset.mul_sum, pow_two]
  exact (Real.sqrt_le_iff).mpr ⟨hsum,hsq⟩

lemma quadratic_root_superadditive {r : ℕ} (a b : Fin r → ℝ)
    (ha : ∀ i, 0≤a i) (hb : ∀ i, 0≤b i) :
    Real.sqrt (quadratic a) + Real.sqrt (quadratic b) ≤ Real.sqrt (quadratic (a+b)) := by
  let A := ∑ i,a i
  let B := ∑ i,b i
  let u := Real.sqrt (∑ i,(a i)^2)
  let v := Real.sqrt (∑ i,(b i)^2)
  have hA : u≤A := root_balance a ha
  have hB : v≤B := root_balance b hb
  have hu : 0≤u := Real.sqrt_nonneg _
  have hv : 0≤v := Real.sqrt_nonneg _
  have husq : u^2 = ∑ i,(a i)^2 := Real.sq_sqrt (Finset.sum_nonneg (fun _ _=>sq_nonneg _))
  have hvsq : v^2 = ∑ i,(b i)^2 := Real.sq_sqrt (Finset.sum_nonneg (fun _ _=>sq_nonneg _))
  have hC := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
  rw [← husq, ← hvsq, ← mul_pow] at hC
  have hCs : (∑ i, a i*b i) ≤ u*v := by
    by_contra! hn
    have hPos : 0 < (∑ i,a i*b i) + u*v :=
      add_pos_of_pos_of_nonneg (lt_of_le_of_lt (mul_nonneg hu hv) hn) (mul_nonneg hu hv)
    nlinarith only [hC, mul_pos (sub_pos.mpr hn) hPos]
  have hsq : (∑ i,(a i+b i)^2) ≤ (u+v)^2 := by
    simp only [add_sq,Finset.sum_add_distrib]
    have H : (∑ i, 2*a i*b i) = 2*(∑ i, a i*b i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [H]
    nlinarith only [husq,hvsq,hCs]
  calc
    _ = Real.sqrt (A^2-u^2) + Real.sqrt (B^2-v^2) := by rw [husq,hvsq]; rfl
    _ ≤ Real.sqrt ((A+B)^2-(u+v)^2) := reverse_lorentz_bound hu hv hA hB
    _ ≤ _ := by
      apply Real.sqrt_le_sqrt
      simp only [quadratic, Pi.add_apply, Finset.sum_add_distrib]
      change (A+B)^2-(u+v)^2 ≤ (A+B)^2-∑ i,(a i+b i)^2
      exact sub_le_sub_left hsq _

lemma quadratic_nonnegative {r : ℕ} (a : Fin r → ℝ) (ha : ∀ i, 0≤a i) : 0≤quadratic a := by
  exact sub_nonneg.mpr ((Real.sqrt_le_iff.mp (root_balance a ha)).2)

lemma quadratic_double {R : Type*} [CommRing R] {r : ℕ} (a : Fin r → R) :
    quadratic (fun i => 2*a i) = 4*quadratic a := by
  simp only [quadratic,← Finset.mul_sum,mul_pow]
  norm_num
  ring

@[simp] lemma quadratic_int_cast {r : ℕ} (x : Fin r → ℤ) :
    ((quadratic x : ℤ) : ℝ) = quadratic (fun i => (x i : ℝ)) := by
  simp [quadratic]

theorem all_even_optimum {r : ℕ} (a : Fin r → ℤ) (ha : ∀ i, 0≤a i) :
    optimum (fun i => 2*a i) (quadratic a) := by
  constructor
  · intro x hx
    let A : Fin r → ℝ := fun i => (a i:ℝ)
    let X : Fin r → ℝ := fun i => (x i:ℝ)
    let Y : Fin r → ℝ := fun i => ((2*a i-x i : ℤ):ℝ)
    have hA : ∀ i, 0≤A i := fun i => by
      dsimp [A]
      exact_mod_cast ha i
    have hX : ∀ i, 0≤X i := fun i => by
      dsimp [X]
      exact_mod_cast (hx i).1
    have hY : ∀ i, 0≤Y i := fun i => by
      dsimp [Y]
      exact_mod_cast (sub_nonneg.mpr (hx i).2 : (0:ℤ)≤2*a i-x i)
    have hadd : X+Y=(fun i=>2*A i) := by ext i; simp [A,X,Y]
    have h := quadratic_root_superadditive X Y hX hY
    rw [hadd,quadratic_double,Real.sqrt_mul (by norm_num : 0≤(4:ℝ)),
      show Real.sqrt 4 = 2 by norm_num] at h
    have hd : min (quadratic X) (quadratic Y) ≤ quadratic A := by
      by_contra! h'
      obtain ⟨hx',hy'⟩ := lt_min_iff.mp h'
      have hpos := quadratic_nonnegative A hA
      linarith only [h, Real.sqrt_lt_sqrt hpos hx', Real.sqrt_lt_sqrt hpos hy']
    change min (quadratic x) (quadratic (fun i => 2*a i-x i)) ≤ quadratic a
    have hcast : (((min (quadratic x) (quadratic (fun i => 2*a i-x i))) : ℤ) : ℝ)
        ≤ ((quadratic a : ℤ) : ℝ) := by
      simpa only [Int.cast_min,quadratic_int_cast] using hd
    exact Int.cast_le.mp hcast
  · refine ⟨a,fun i=>⟨ha i,by linarith [ha i]⟩,?_⟩
    unfold splitScore
    have hd : ((fun i => 2*a i)-a)=a := by ext i; simp [two_mul]
    simp [hd]

end LineCompletion

#print axioms LineCompletion.tripartite_formulas
#print axioms LineCompletion.equal_odd_optimum
#print axioms LineCompletion.all_even_optimum
