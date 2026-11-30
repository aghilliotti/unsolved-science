import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Order.Monotone.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Data.Matrix.Mul

namespace SupportCount

def NondecreasingFromOne (f : ℕ → ℕ) : Prop :=
  ∀ k, 1 ≤ k → f k ≤ f (k + 1)

def NonincreasingFromOne (f : ℕ → ℕ) : Prop :=
  ∀ k, 1 ≤ k → f (k + 1) ≤ f k

/-- A periodic tail is constant exactly when its mean squared deviation from
the value at its first index vanishes. -/
theorem periodic_from_cutoff_iff
    (f : ℕ → ℕ) {K L : ℕ} (hL : 0 < L)
    (periodic : ∀ t, f (K + (t + L)) = f (K + t)) :
    (∀ t, f (K + t) = f K) ↔
      (∑ t ∈ Finset.range L, ((f (K + t) : ℤ) - (f K : ℤ))^2) = 0 := by
  constructor
  · intro h
    simp [h]
  · intro h
    have step : ∀ t < L, f (K+t) = f K := by
      intro t ht
      have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
        sq_nonneg ((f (K+i) : ℤ) - (f K : ℤ)))).mp h t (Finset.mem_range.mpr ht)
      exact_mod_cast (sub_eq_zero.mp (sq_eq_zero_iff.mp hz))
    have reduce : ∀ t, f (K+t) = f (K + t % L) := by
      intro t
      induction t using Nat.strong_induction_on with
      | ind t ih =>
        by_cases ht : t < L
        · rw [Nat.mod_eq_of_lt ht]
        · have hle : L ≤ t := Nat.le_of_not_gt ht
          have hlt : t - L < t := by omega
          have hmod : (t-L) % L = t % L := by
            have hm := Nat.add_mod (t-L) L L
            simpa [Nat.sub_add_cancel hle] using hm.symm
          calc
            f (K+t) = f (K+(t-L+L)) := by rw [Nat.sub_add_cancel hle]
            _ = f (K+(t-L)) := periodic _
            _ = f (K+(t-L)%L) := ih _ hlt
            _ = f (K+t%L) := by rw [hmod]
    intro t
    rw [reduce t, step _ (Nat.mod_lt _ hL)]

private theorem constant_of_periodic_nondecreasing (f : ℕ → ℕ) {K L : ℕ}
    (hL : 0 < L) (hK : 1 ≤ K)
    (periodic : ∀ t, f (K + (t + L)) = f (K + t))
    (mono : NondecreasingFromOne f) : ∀ t, f (K+t) = f K := by
  have tailMono : Monotone (fun t => f (K+t)) := by
    apply monotone_nat_of_le_succ
    intro t
    simpa [Nat.add_assoc] using mono (K+t) (by omega)
  have hend : ∀ q, f (K + q*L) = f K := by
    intro q
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.succ_mul, periodic, ih]
  intro t
  have hleft := tailMono (Nat.zero_le t)
  have hright := tailMono (show t ≤ t*L by
    simpa using Nat.mul_le_mul_left t (show 1 ≤ L by omega))
  dsimp only at hright
  rw [hend t] at hright
  simpa using le_antisymm hright hleft

private theorem constant_of_periodic_nonincreasing (f : ℕ → ℕ) {K L : ℕ}
    (hL : 0 < L) (hK : 1 ≤ K)
    (periodic : ∀ t, f (K + (t + L)) = f (K + t))
    (mono : NonincreasingFromOne f) : ∀ t, f (K+t) = f K := by
  have tailAnti : Antitone (fun t => f (K+t)) := by
    apply antitone_nat_of_succ_le
    intro t
    simpa [Nat.add_assoc] using mono (K+t) (by omega)
  have hend : ∀ q, f (K + q*L) = f K := by
    intro q
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.succ_mul, periodic, ih]
  intro t
  have hleft := tailAnti (Nat.zero_le t)
  have hright := tailAnti (show t ≤ t*L by
    simpa using Nat.mul_le_mul_left t (show 1 ≤ L by omega))
  dsimp only at hright
  rw [hend t] at hright
  simpa using le_antisymm hleft hright

theorem monotone_recognition (f : ℕ → ℕ) {K L : ℕ} (hL : 0 < L) (hK : 1 ≤ K)
    (periodic : ∀ t, f (K + (t + L)) = f (K + t)) :
    NondecreasingFromOne f ↔
      (∀ k, 1 ≤ k → k < K → f k ≤ f (k+1)) ∧
      (∑ t ∈ Finset.range L, ((f (K+t) : ℤ) - (f K : ℤ))^2) = 0 := by
  constructor
  · intro h
    exact ⟨fun k hk _ => h k hk, (periodic_from_cutoff_iff f hL periodic).mp
      (constant_of_periodic_nondecreasing f hL hK periodic h)⟩
  · rintro ⟨prefixMono, deviation⟩ k hk
    by_cases h : k < K
    · exact prefixMono k hk h
    · have tail := (periodic_from_cutoff_iff f hL periodic).mpr deviation
      have eq : f k = f K := by
        simpa [Nat.add_sub_of_le (Nat.le_of_not_gt h)] using tail (k-K)
      have eq' : f (k+1) = f K := by
        have h' : K ≤ k+1 := by omega
        simpa [Nat.add_sub_of_le h'] using tail (k+1-K)
      rw [eq, eq']

theorem antitone_recognition (f : ℕ → ℕ) {K L : ℕ} (hL : 0 < L) (hK : 1 ≤ K)
    (periodic : ∀ t, f (K + (t + L)) = f (K + t)) :
    NonincreasingFromOne f ↔
      (∀ k, 1 ≤ k → k < K → f (k+1) ≤ f k) ∧
      (∑ t ∈ Finset.range L, ((f (K+t) : ℤ) - (f K : ℤ))^2) = 0 := by
  constructor
  · intro h
    exact ⟨fun k hk _ => h k hk, (periodic_from_cutoff_iff f hL periodic).mp
      (constant_of_periodic_nonincreasing f hL hK periodic h)⟩
  · rintro ⟨prefixMono, deviation⟩ k hk
    by_cases h : k < K
    · exact prefixMono k hk h
    · have tail := (periodic_from_cutoff_iff f hL periodic).mpr deviation
      have eq : f k = f K := by
        simpa [Nat.add_sub_of_le (Nat.le_of_not_gt h)] using tail (k-K)
      have eq' : f (k+1) = f K := by
        have h' : K ≤ k+1 := by omega
        simpa [Nat.add_sub_of_le h'] using tail (k+1-K)
      rw [eq, eq']

end SupportCount

namespace SupportCount

section Matrix

variable {V R : Type*} [Fintype V] [DecidableEq V]
  [Ring R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Walks are indexed by their exact length. The support relation of a
nonnegative matrix may have loops. -/
def WalkLength (edge : V → V → Prop) : ℕ → V → V → Prop
  | 0, i, j => i = j
  | k+1, i, j => ∃ m, WalkLength edge k i m ∧ edge m j

theorem pow_nonnegative (A : Matrix V V R) (hA : ∀ i j, 0 ≤ A i j) :
    ∀ k i j, 0 ≤ (A^k) i j := by
  classical
  intro k
  induction k with
  | zero =>
    intro i j
    rw [pow_zero, Matrix.one_apply]
    split <;> simp
  | succ k ih =>
    intro i j
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg (fun m _ => mul_nonneg (ih i m) (hA m j))

theorem positive_iff_walk (A : Matrix V V R) (hA : ∀ i j, 0 ≤ A i j) :
    ∀ k i j, 0 < (A^k) i j ↔ WalkLength (fun u w => 0 < A u w) k i j := by
  classical
  intro k
  induction k with
  | zero =>
    intro i j
    rw [pow_zero, Matrix.one_apply, WalkLength]
    by_cases e : i = j <;> simp [e]
  | succ k ih =>
    intro i j
    rw [pow_succ, Matrix.mul_apply, WalkLength,
      Finset.sum_pos_iff_of_nonneg (fun m _ => mul_nonneg (pow_nonnegative A hA k i m) (hA m j))]
    constructor
    · rintro ⟨m, _, hp⟩
      rcases mul_pos_iff.mp hp with ⟨ha,hb⟩ | ⟨ha,hb⟩
      · exact ⟨m, (ih i m).mp ha, hb⟩
      · exact False.elim ((not_lt_of_ge (hA m j)) hb)
    · rintro ⟨m,h,h'⟩
      exact ⟨m, Finset.mem_univ _, mul_pos ((ih i m).mpr h) h'⟩

noncomputable def supportCount (A : Matrix V V R) (k : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun p : V × V => 0 < (A^k) p.1 p.2)).card

noncomputable def walkCount (edge : V → V → Prop) (k : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun p : V × V => WalkLength edge k p.1 p.2)).card

theorem supportCount_eq (A : Matrix V V R) (hA : ∀ i j, 0 ≤ A i j) (k : ℕ) :
    supportCount A k = walkCount (fun u w => 0 < A u w) k := by
  classical
  unfold supportCount walkCount
  congr 1
  ext p
  simp [positive_iff_walk A hA]

end Matrix
end SupportCount

namespace SupportCount

section Indicators
variable {T U : Type*} [Fintype T] [Fintype U]

/-- Bilinear expansion of the squared deviation of a weighted sum of indicators.
For congruence classes, the inner sums count joint class occurrences. -/
theorem weighted_second_moment (w : U → ℤ) (I : U → T → ℤ) :
    (∑ t, (∑ u, w u * I u t)^2) =
      ∑ u, ∑ v, w u * w v * (∑ t, I u t * I v t) := by
  simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun v _ => Finset.sum_congr rfl (fun t _ => ?_))
  ac_rfl

end Indicators
end SupportCount

namespace SupportCount
section Residues
variable {V R : Type*} [Fintype V] [DecidableEq V]
  [Ring R] [LinearOrder R] [IsStrictOrderedRing R]

/-- A uniform per-pair residue table at all lengths above the cutoff. -/
def RepresentsTail (A : Matrix V V R) (K L : ℕ)
    (classes : V → V → Finset (ℕ × ℕ)) : Prop :=
  (∀ i j c, c ∈ classes i j → c.2 ∣ L) ∧
  ∀ k, K ≤ k → ∀ i j, WalkLength (fun u v => 0 < A u v) k i j ↔
    ∃ c ∈ classes i j, k % c.2 = c.1

theorem matrix_tail_periodic (A : Matrix V V R) (hA : ∀ i j, 0 ≤ A i j)
    {K L : ℕ} (classes : V → V → Finset (ℕ × ℕ))
    (hclasses : RepresentsTail A K L classes) :
    ∀ t, supportCount A (K + (t + L)) = supportCount A (K + t) := by
  classical
  intro t
  rw [supportCount_eq A hA, supportCount_eq A hA]
  unfold walkCount
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hclasses.2 _ (Nat.le_add_right K _) p.1 p.2,
      hclasses.2 _ (Nat.le_add_right K _) p.1 p.2]
  have hmod : ∀ c ∈ classes p.1 p.2, (K+(t+L)) % c.2 = (K+t) % c.2 := by
    intro c hc
    rw [← Nat.add_assoc, Nat.add_mod,
      Nat.mod_eq_zero_of_dvd (hclasses.1 p.1 p.2 c hc), Nat.add_zero,
      Nat.mod_mod]
  constructor <;> rintro ⟨c, hc, heq⟩
  · exact ⟨c, hc, (hmod c hc).symm.trans heq⟩
  · exact ⟨c, hc, (hmod c hc).trans heq⟩

/-- Problem 23 for actual nonnegative matrix powers, given a certified
tail residue table. -/
theorem matrix_nondecreasing_criterion (A : Matrix V V R) (hA : ∀ i j, 0 ≤ A i j)
    {K L : ℕ} (hK : 1 ≤ K) (hL : 0 < L)
    (classes : V → V → Finset (ℕ × ℕ)) (hclasses : RepresentsTail A K L classes) :
    NondecreasingFromOne (supportCount A) ↔
      (∀ k, 1 ≤ k → k < K → supportCount A k ≤ supportCount A (k+1)) ∧
      (∑ t ∈ Finset.range L,
        ((supportCount A (K+t) : ℤ) - (supportCount A K : ℤ))^2) = 0 :=
  monotone_recognition _ hL hK (matrix_tail_periodic A hA classes hclasses)

theorem matrix_nonincreasing_criterion (A : Matrix V V R) (hA : ∀ i j, 0 ≤ A i j)
    {K L : ℕ} (hK : 1 ≤ K) (hL : 0 < L)
    (classes : V → V → Finset (ℕ × ℕ)) (hclasses : RepresentsTail A K L classes) :
    NonincreasingFromOne (supportCount A) ↔
      (∀ k, 1 ≤ k → k < K → supportCount A (k+1) ≤ supportCount A k) ∧
      (∑ t ∈ Finset.range L,
        ((supportCount A (K+t) : ℤ) - (supportCount A K : ℤ))^2) = 0 :=
  antitone_recognition _ hL hK (matrix_tail_periodic A hA classes hclasses)

end Residues
end SupportCount
