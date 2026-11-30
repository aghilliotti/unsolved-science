import Mathlib.MeasureTheory.Group.Measure
import Mathlib.GroupTheory.Nilpotent

open Set MeasureTheory
open scoped ENNReal

namespace CompactQBreadth

variable {G : Type*} [Group G] [TopologicalSpace G] [T1Space G]
  [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]

def powerSubgroup (p m : ℕ) : Subgroup G :=
  Subgroup.closure (Set.range fun x : G => x ^ (p ^ m))

def CompactQ (p e : ℕ) (μ : Measure G) : Prop :=
  ∀ m ≤ e, (1 : ℝ≥0∞) ≤
      (μ ((powerSubgroup (G := G) p m).topologicalClosure : Set G))⁻¹ *
        ((p : ℝ≥0∞) ^ m)⁻¹ ∧
    (μ ((powerSubgroup (G := G) p m).topologicalClosure : Set G))⁻¹ *
        ((p : ℝ≥0∞) ^ m)⁻¹ ≤ (p : ℝ≥0∞) ^ m

omit [TopologicalSpace G] [T1Space G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] in
private theorem powerSubgroup_eq_bot {p e : ℕ} (hexp : ∀ x : G, x ^ (p ^ e) = 1) :
    powerSubgroup (G := G) p e = ⊥ := by
  refine le_antisymm ((Subgroup.closure_le _).mpr ?_) bot_le
  rintro x ⟨y, rfl⟩
  simp [hexp]

private theorem measure_finset (μ : Measure G) [μ.IsHaarMeasure]
    (s : Finset G) : μ (s : Set G) = (s.card : ℝ≥0∞) * μ {(1 : G)} := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert g s hg ih =>
    rw [Finset.coe_insert, Set.insert_eq, measure_union (by simpa) s.finite_toSet.measurableSet,
      Measure.haar_singleton, ih, Finset.card_insert_of_notMem hg, Nat.cast_add,
      Nat.cast_one, add_mul, one_mul, add_comm]

private theorem finite_of_singleton_lower (μ : Measure G) [μ.IsHaarMeasure]
    (hprob : μ Set.univ = 1) {N : ℕ} (hN : (N : ℝ≥0∞)⁻¹ ≤ μ {(1 : G)}) (hN0 : 0 < N) :
    Finite G ∧ Nat.card G ≤ N := by
  classical
  have hcard : ∀ s : Finset G, s.card ≤ N := by
    intro s
    have h := (mul_le_mul_right hN (s.card : ℝ≥0∞)).trans
      ((measure_finset μ s).symm.le.trans ((measure_mono (Set.subset_univ _)).trans hprob.le))
    rw [mul_comm, ← ENNReal.div_eq_inv_mul] at h
    have hn : (N : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN0)
    have hh := (ENNReal.div_le_iff hn (ENNReal.natCast_ne_top N)).mp h
    rw [one_mul] at hh
    exact_mod_cast hh
  have fin : Finite G := by
    by_contra h
    let : Infinite G := not_finite_iff_infinite.mp h
    let s := (Finset.univ : Finset (Fin (N + 1))).map (Fin.valEmbedding.trans (Infinite.natEmbedding G))
    have hh := hcard s
    simp [s] at hh
  let := Fintype.ofFinite G
  exact ⟨fin, by simpa using hcard (Finset.univ : Finset G)⟩

/-- The Haar bound at the exponent already forces finiteness and nilpotence. -/
theorem problem_4 {p e : ℕ} (hp : p.Prime) (hexp : ∀ x : G, x ^ (p ^ e) = 1)
    (μ : Measure G) [μ.IsHaarMeasure] (hprob : μ Set.univ = 1)
    (hQ : CompactQ p e μ) :
    Finite G ∧ Nat.card G ≤ p ^ (2 * e) ∧ Group.IsNilpotent G ∧ Group.IsSolvable G ∧
      IsGreatest {H : Subgroup G | H.Normal ∧ IsClosed (H : Set G) ∧ Group.IsNilpotent H}
        (⊤ : Subgroup G) ∧ IsCyclic (G ⧸ (⊤ : Subgroup G)) := by
  have h := (hQ e le_rfl).2
  rw [powerSubgroup_eq_bot hexp, Subgroup.coe_topologicalClosure_bot,
    isClosed_singleton.closure_eq] at h
  have hp0 : 0 < p := hp.pos
  have he0 : ((p : ℝ≥0∞) ^ e) ≠ 0 := by positivity
  have het : ((p : ℝ≥0∞) ^ e) ≠ ⊤ := by exact_mod_cast ENNReal.natCast_ne_top (p ^ e)
  rw [mul_comm, ← ENNReal.div_eq_inv_mul] at h
  have hinv := (ENNReal.div_le_iff he0 het).mp h
  rw [← pow_add, ← two_mul, ← Nat.cast_pow] at hinv
  have hmass : ((p ^ (2 * e) : ℕ) : ℝ≥0∞)⁻¹ ≤ μ {(1 : G)} := by
    apply ENNReal.inv_le_inv.mp
    simpa only [inv_inv] using hinv
  obtain ⟨hf, hc⟩ := finite_of_singleton_lower μ hprob hmass (by positivity)
  let : Finite G := hf
  let : Fact p.Prime := ⟨hp⟩
  have pgroup : IsPGroup p G := (isPGroup_iff_pow_pow_eq_one).2 fun g => ⟨e, hexp g⟩
  let : Group.IsNilpotent G := pgroup.isNilpotent
  let : Subsingleton (G ⧸ (⊤ : Subgroup G)) := QuotientGroup.subsingleton_quotient_top
  have topPGroup : IsPGroup p (⊤ : Subgroup G) :=
    isPGroup_iff_pow_pow_eq_one.mpr fun g => ⟨e, Subtype.ext (hexp g)⟩
  have fitting : IsGreatest
      {H : Subgroup G | H.Normal ∧ IsClosed (H : Set G) ∧ Group.IsNilpotent H}
      (⊤ : Subgroup G) := by
    refine ⟨⟨Subgroup.normal_top, ?_, topPGroup.isNilpotent⟩, fun _ _ => le_top⟩
    rw [Subgroup.coe_top]
    exact isClosed_univ
  exact ⟨hf, hc, inferInstance, inferInstance, fitting, isCyclic_of_subsingleton⟩

end CompactQBreadth
