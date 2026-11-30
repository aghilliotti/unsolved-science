import Mathlib.Data.Nat.Choose.Sum

open scoped BigOperators

namespace BeliefComposition

variable {Y : Type*} [DecidableEq Y]

/-- Coefficient of an interval endpoint after interchanging the two subset sums. -/
theorem alternating_coefficient (s : Finset Y) :
    (∑ t ∈ s.powerset, (-1 : ℤ) ^ t.card) = if s = ∅ then 1 else 0 := by
  exact (Finset.sum_powerset_neg_one_pow_card (x := s))

/-- The overlap kernel recovers the value at the bottom of a Boolean interval,
after indexing the alternating coefficient by complementary subsets. -/
theorem recover_bottom (gap : Finset Y) (h : Finset Y → ℤ) :
    (∑ upper ∈ gap.powerset,
      ∑ omitted ∈ upper.powerset, (-1 : ℤ) ^ omitted.card * h upper) = h ∅ := by
  simp_rw [← Finset.sum_mul, alternating_coefficient]
  classical
  rw [Finset.sum_eq_single ∅]
  · simp
  · intro upper _ hne
    simp [hne]
  · intro hmem
    exact (hmem (Finset.empty_mem_powerset _)).elim

end BeliefComposition
