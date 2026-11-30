import Mathlib.Data.Set.Basic

namespace PrimitiveTensor

def board (n : Nat) : Set Nat := { i | i < n }

def singleton (j : Nat) : Set Nat := { i | i = j }

def prefixSet (r : Nat) : Set Nat := { i | i ≤ r }

def stepGap (n : Nat) (S : Set Nat) : Set Nat :=
  { i | i < n ∧ (n - 1 ∈ S ∨ (i < 2 ∧ ∃ j ∈ S, j < n) ∨
     (2 ≤ i ∧ 0 ∈ S ∧ i - 1 ∈ S)) }

def iterate (f : Set Nat → Set Nat) (S : Set Nat) : Nat → Set Nat
  | 0 => S
  | k + 1 => f (iterate f S k)

theorem root (n : Nat) :
    stepGap n (singleton (n - 1)) = board n := by
  ext i
  change (i < n ∧ ((n - 1) = n - 1 ∨ _)) ↔ i < n
  simp

theorem base (n j : Nat) (hn : 4 ≤ n) (hj : j + 1 < n) :
    stepGap n (singleton j) = prefixSet 1 := by
  ext i
  change (i < n ∧ (n - 1 = j ∨ (i < 2 ∧ ∃ y, y = j ∧ y < n) ∨
    (2 ≤ i ∧ 0 = j ∧ i - 1 = j))) ↔ i ≤ 1
  constructor
  · rintro ⟨_, h | ⟨h, _⟩ | ⟨hi, h0, hpred⟩⟩ <;> omega
  · intro hi
    exact ⟨by omega, Or.inr (Or.inl ⟨by omega, j, rfl, by omega⟩)⟩

theorem advance (n r : Nat) (hr : 1 ≤ r) (hn : r + 1 < n) :
    stepGap n (prefixSet r) = prefixSet (r + 1) := by
  ext i
  change (i < n ∧ (n - 1 ≤ r ∨ (i < 2 ∧ ∃ j, j ≤ r ∧ j < n) ∨
    (2 ≤ i ∧ 0 ≤ r ∧ i - 1 ≤ r))) ↔ i ≤ r + 1
  constructor
  · rintro ⟨_, h | ⟨h, _⟩ | ⟨hi, _, hpred⟩⟩ <;> omega
  · intro hi
    refine ⟨by omega, Or.inr ?_⟩
    by_cases h : i < 2
    · exact Or.inl ⟨h, 0, by omega, by omega⟩
    · exact Or.inr ⟨by omega, by omega, by omega⟩

theorem gap_trace (n j k : Nat) (hn : 4 ≤ n) (hj : j + 1 < n)
    (hk : k + 1 < n) :
    iterate (stepGap n) (singleton j) (k + 1) = prefixSet (k + 1) := by
  induction k with
  | zero => exact base n j hn hj
  | succ k ih =>
    rw [iterate, ih (by omega), advance n (k + 1) (by omega) (by omega)]

def localDegree (f : Set Nat → Set Nat) (n j d : Nat) : Prop :=
  0 < d ∧ iterate f (singleton j) d = board n ∧
  ∀ k, 0 < k → k < d → iterate f (singleton j) k ≠ board n

theorem gap_degree (n j : Nat) (hn : 4 ≤ n) (hj : j + 1 < n) :
    localDegree (stepGap n) n j (n - 1) := by
  refine ⟨by omega, ?_, ?_⟩
  · have heq : n - 2 + 1 = n - 1 := by omega
    rw [← heq, gap_trace n j (n - 2) hn hj (by omega)]
    ext i
    change i ≤ n - 2 + 1 ↔ i < n
    omega
  · intro k hk hlt htop
    have heq : k - 1 + 1 = k := by omega
    rw [← heq, gap_trace n j (k - 1) hn hj (by omega)] at htop
    have hu : n - 1 ∈ board n := by
      change n - 1 < n
      omega
    rw [← htop] at hu
    change n - 1 ≤ k - 1 + 1 at hu
    omega

theorem root_degree (n : Nat) : localDegree (stepGap n) n (n - 1) 1 := by
  exact ⟨by omega, root n, fun k hk hlt => by omega⟩

def tensorStep (A : Nat → Nat → Nat → Prop) (S : Set Nat) : Set Nat :=
  { i | ∃ a ∈ S, ∃ b ∈ S, A i a b }

def gapTensor (n i a b : Nat) : Prop :=
  i < n ∧ a < n ∧ b < n ∧
    ((a = b ∧ (a = n - 1 ∨ i < 2)) ∨ (2 ≤ i ∧ a = 0 ∧ b = i - 1))

theorem gap_tensor_step (n : Nat) : tensorStep (gapTensor n) = stepGap n := by
  funext S
  ext i
  change (∃ a ∈ S, ∃ b ∈ S, gapTensor n i a b) ↔ i ∈ stepGap n S
  change (∃ a ∈ S, ∃ b ∈ S, gapTensor n i a b) ↔
    i < n ∧ (n - 1 ∈ S ∨ (i < 2 ∧ ∃ j ∈ S, j < n) ∨
      (2 ≤ i ∧ 0 ∈ S ∧ i - 1 ∈ S))
  constructor
  · rintro ⟨a, ha, b, hb, hi, han, _, ⟨_, hre | hsmall⟩ | ⟨h2, rfl, rfl⟩⟩
    · exact ⟨hi, Or.inl (hre ▸ ha)⟩
    · exact ⟨hi, Or.inr (Or.inl ⟨hsmall, a, ha, han⟩)⟩
    · exact ⟨hi, Or.inr (Or.inr ⟨h2, ha, hb⟩)⟩
  · rintro ⟨hi, hr | ⟨hsmall, j, hj, hjn⟩ | ⟨h2, h0, hpred⟩⟩
    · exact ⟨n - 1, hr, n - 1, hr, hi, by omega, by omega, Or.inl ⟨rfl, Or.inl rfl⟩⟩
    · exact ⟨j, hj, j, hj, hi, hjn, hjn, Or.inl ⟨rfl, Or.inr hsmall⟩⟩
    · exact ⟨0, h0, i - 1, hpred, hi, by omega, by omega, Or.inr ⟨h2, rfl, rfl⟩⟩

def cycleTensor (i a b : Nat) : Prop :=
  i < 3 ∧ ((a = 0 ∧ b = 0) ∨ (i = 2 ∧ a = 1 ∧ b = 1) ∨
    (i = 1 ∧ a = 2 ∧ b = 2) ∨ (i = 0 ∧ a = 1 ∧ b = 2))

theorem cycle_zero : tensorStep cycleTensor (singleton 0) = board 3 := by
  ext i
  change (∃ a, a = 0 ∧ ∃ b, b = 0 ∧ cycleTensor i a b) ↔ i < 3
  simp [cycleTensor]

theorem cycle_one : tensorStep cycleTensor (singleton 1) = singleton 2 := by
  ext i
  change (∃ a, a = 1 ∧ ∃ b, b = 1 ∧ cycleTensor i a b) ↔ i = 2
  simp [cycleTensor]
  omega

theorem cycle_two : tensorStep cycleTensor (singleton 2) = singleton 1 := by
  ext i
  change (∃ a, a = 2 ∧ ∃ b, b = 2 ∧ cycleTensor i a b) ↔ i = 1
  simp [cycleTensor]
  omega

theorem orbit_cycles (k : Nat) :
    iterate (tensorStep cycleTensor) (singleton 1) k = singleton 1 ∨
    iterate (tensorStep cycleTensor) (singleton 1) k = singleton 2 := by
  induction k with
  | zero => exact Or.inl rfl
  | succ k ih =>
    rcases ih with h | h
    · exact Or.inr (by rw [iterate, h, cycle_one])
    · exact Or.inl (by rw [iterate, h, cycle_two])

theorem never_local (k : Nat) :
    iterate (tensorStep cycleTensor) (singleton 1) k ≠ board 3 := by
  intro h
  have hz : 0 ∈ board 3 := by show 0 < 3; decide
  rcases orbit_cycles k with hc | hc <;> rw [← h, hc] at hz <;> contradiction

theorem cycle_irreducible (S : Set Nat) (hS : S ⊆ board 3)
    (hnonempty : ∃ i, i ∈ S) (hproper : S ≠ board 3) :
    ∃ i ∈ tensorStep cycleTensor S, i ∉ S := by
  by_cases hz : 0 ∈ S
  · have hex : ∃ i ∈ board 3, i ∉ S := by
      by_contra h
      push Not at h
      exact hproper (Set.Subset.antisymm hS h)
    obtain ⟨i, hi, hn⟩ := hex
    exact ⟨i, ⟨0, hz, 0, hz, hi, Or.inl ⟨rfl, rfl⟩⟩, hn⟩
  · by_cases h1 : 1 ∈ S
    · by_cases h2 : 2 ∈ S
      · exact ⟨0, ⟨1, h1, 2, h2, by decide, by decide⟩, hz⟩
      · exact ⟨2, ⟨1, h1, 1, h1, by decide, by decide⟩, h2⟩
    · obtain ⟨i, hi⟩ := hnonempty
      have hib : i < 3 := hS hi
      have hie : i = 2 := by
        by_contra h
        have he : i = 0 ∨ i = 1 := by omega
        rcases he with he | he
        · exact hz (he ▸ hi)
        · exact h1 (he ▸ hi)
      exact ⟨1, ⟨2, hie ▸ hi, 2, hie ▸ hi, by decide, by decide⟩, h1⟩

theorem iterate_mono {f : Set Nat → Set Nat} (hf : Monotone f)
    {S T : Set Nat} (h : S ⊆ T) (k : Nat) : iterate f S k ⊆ iterate f T k := by
  induction k with
  | zero => exact h
  | succ k ih => exact hf ih

theorem iterate_shift (f : Set Nat → Set Nat) (S : Set Nat) (k : Nat) :
    iterate f (f S) k = iterate f S (k + 1) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [iterate, ih]

/-- For an irreducible support map, a failing singleton has a second failing
singleton among its outputs. -/
theorem second_failure (f : Set Nat → Set Nat) (n j : Nat)
    (hf : Monotone f) (hbound : ∀ S, f S ⊆ board n)
    (hleak : ∃ i ∈ f (singleton j), i ≠ j)
    (hfail : ∀ k, 0 < k → iterate f (singleton j) k ≠ board n) :
    ∃ i, i < n ∧ i ≠ j ∧
      ∀ k, 0 < k → iterate f (singleton i) k ≠ board n := by
  obtain ⟨i, hi, hine⟩ := hleak
  refine ⟨i, hbound _ hi, hine, ?_⟩
  intro k hk htop
  have hins : singleton i ⊆ f (singleton j) := by
    intro a ha
    change a = i at ha
    exact ha ▸ hi
  have hcontains := iterate_mono hf hins k
  rw [htop, iterate_shift] at hcontains
  have hsub : iterate f (singleton j) (k + 1) ⊆ board n :=
    hbound (iterate f (singleton j) k)
  exact hfail (k + 1) (by omega) (Set.Subset.antisymm hsub hcontains)

end PrimitiveTensor
