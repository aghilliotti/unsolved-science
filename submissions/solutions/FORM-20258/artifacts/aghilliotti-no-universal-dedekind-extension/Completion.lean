import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Order.Filter.AtTopBot.Tendsto

open Filter Set Topology

namespace Wickstead

noncomputable def indicator (s : Set ℕ) : ℕ → ℝ := by
  classical
  exact fun n => if n ∈ s then 1 else 0

theorem forced_indicator {B : Type*} [ConditionallyCompleteLattice B]
    (s : Set ℕ) (unit : B) (atom complement : ℕ → B) (T : B → ℕ → ℝ)
    (nonempty_s : s.Nonempty) (mono : Monotone T) (lower : ∀ n ∈ s, atom n ≤ unit)
    (upper : ∀ n ∈ s, ∀ m ∉ s, atom n ≤ complement m)
    (on_unit : ∀ n, T unit n = 1)
    (on_atom : ∀ n k, T (atom n) k = if k = n then 1 else 0)
    (on_complement : ∀ n k, T (complement n) k = if k = n then 0 else 1) :
    T (sSup (atom '' s)) = indicator s := by
  classical
  have bounded : BddAbove (atom '' s) := ⟨unit, by
    rintro _ ⟨n, hn, rfl⟩
    exact lower n hn⟩
  have hNonempty : (atom '' s).Nonempty := nonempty_s.image atom
  have hUnit : sSup (atom '' s) ≤ unit := csSup_le hNonempty (by
    rintro _ ⟨n, hn, rfl⟩
    exact lower n hn)
  funext n
  by_cases hn : n ∈ s
  · have hlow := mono (le_csSup bounded (mem_image_of_mem atom hn)) n
    have hhigh := mono hUnit n
    rw [on_atom, ite_eq_left rfl] at hlow
    rw [on_unit] at hhigh
    simpa [indicator, hn] using le_antisymm hhigh hlow
  · obtain ⟨k, hk⟩ := nonempty_s
    have hkn : n ≠ k := fun he => hn (he.symm ▸ hk)
    have hlow := mono (le_csSup bounded (mem_image_of_mem atom hk)) n
    have hbound : sSup (atom '' s) ≤ complement n := csSup_le hNonempty (by
      rintro _ ⟨j, hj, rfl⟩
      exact upper j hj n hn)
    have hhigh := mono hbound n
    rw [on_atom, ite_eq_right hkn] at hlow
    rw [on_complement, ite_eq_left rfl] at hhigh
    simpa [indicator, hn] using le_antisymm hhigh hlow

noncomputable def freeFilter : Ultrafilter ℕ := Ultrafilter.of atTop

theorem freeFilter_le : (freeFilter : Filter ℕ) ≤ atTop := Ultrafilter.of_le _

theorem ultralimit_exists (U : Ultrafilter ℕ) (u : ℕ → ℝ)
    (bound : ∃ M, ∀ n, u n ∈ Icc (-M) M) :
    ∃ a, Tendsto u (U : Filter ℕ) (𝓝 a) := by
  obtain ⟨M, hM⟩ := bound
  have mem : Icc (-M) M ∈ U.map u := by
    change u ⁻¹' Icc (-M) M ∈ (U : Filter ℕ)
    exact Filter.Eventually.of_forall hM
  obtain ⟨a, _, ha⟩ := isCompact_Icc.ultrafilter_le_nhds' (U.map u) mem
  exact ⟨a, ha⟩

noncomputable def parityLimit (r : ℕ) (u : ℕ → ℝ) : ℝ :=
  limUnder (freeFilter : Filter ℕ) (fun n => u (2 * n + r))

theorem parityLimit_eq_of_limit (r : ℕ) (u : ℕ → ℝ) (a : ℝ)
    (ha : Tendsto u atTop (𝓝 a)) : parityLimit r u = a := by
  have ha' : Tendsto (fun n : ℕ => 2 * n + r) atTop atTop :=
    tendsto_atTop_atTop_of_monotone (by
      intro x y h
      change 2 * x + r ≤ 2 * y + r
      omega) (by intro n; exact ⟨n, by omega⟩)
  exact ((ha.comp ha').mono_left freeFilter_le).limUnder_eq

theorem parityLimit_tendsto (r : ℕ) (u : ℕ → ℝ)
    (bound : ∃ M, ∀ n, u n ∈ Icc (-M) M) :
    Tendsto (fun n => u (2 * n + r)) (freeFilter : Filter ℕ) (𝓝 (parityLimit r u)) := by
  obtain ⟨M, hM⟩ := bound
  obtain ⟨a, ha⟩ := ultralimit_exists freeFilter (fun n => u (2 * n + r)) ⟨M, fun n => hM _⟩
  unfold parityLimit
  rwa [ha.limUnder_eq]

theorem parityLimit_preserves_binary (r : ℕ) (u v : ℕ → ℝ)
    (bu : ∃ M, ∀ n, u n ∈ Icc (-M) M) (bv : ∃ M, ∀ n, v n ∈ Icc (-M) M) :
    parityLimit r (fun n => u n + v n) = parityLimit r u + parityLimit r v ∧
    parityLimit r (fun n => u n * v n) = parityLimit r u * parityLimit r v ∧
    parityLimit r (fun n => u n ⊔ v n) = parityLimit r u ⊔ parityLimit r v ∧
    parityLimit r (fun n => u n ⊓ v n) = parityLimit r u ⊓ parityLimit r v := by
  have hu := parityLimit_tendsto r u bu
  have hv := parityLimit_tendsto r v bv
  exact ⟨(hu.add hv).limUnder_eq, (hu.mul hv).limUnder_eq,
    (hu.sup_nhds hv).limUnder_eq, (hu.inf_nhds hv).limUnder_eq⟩

theorem parityLimit_homogeneous (r : ℕ) (c : ℝ) (u : ℕ → ℝ)
    (bound : ∃ M, ∀ n, u n ∈ Icc (-M) M) :
    parityLimit r (fun n => c * u n) = c * parityLimit r u :=
  ((parityLimit_tendsto r u bound).const_mul c).limUnder_eq

theorem parityLimit_separates :
    parityLimit 0 (indicator {n | n % 2 = 0}) = 1 ∧
    parityLimit 1 (indicator {n | n % 2 = 0}) = 0 := by
  constructor
  · have h : (fun n : ℕ => indicator {n | n % 2 = 0} (2 * n + 0)) = fun _ => (1 : ℝ) := by
      funext n
      simp [indicator]
    unfold parityLimit
    rw [h]
    exact tendsto_const_nhds.limUnder_eq
  · have h : (fun n : ℕ => indicator {n | n % 2 = 0} (2 * n + 1)) = fun _ => (0 : ℝ) := by
      funext n
      simp [indicator]
    unfold parityLimit
    rw [h]
    exact tendsto_const_nhds.limUnder_eq

theorem distinct_limit_extensions {A B : Type*} (embed : A → B) (T : B → ℕ → ℝ)
    (ordinaryLimit : A → ℝ)
    (converges : ∀ x, Tendsto (T (embed x)) atTop (𝓝 (ordinaryLimit x)))
    (b : B) (hb : T b = indicator {n | n % 2 = 0}) :
    (fun z => parityLimit 0 (T z)) ≠ (fun z => parityLimit 1 (T z)) ∧
      (∀ x, parityLimit 0 (T (embed x)) = ordinaryLimit x) ∧
      (∀ x, parityLimit 1 (T (embed x)) = ordinaryLimit x) := by
  refine ⟨?_, fun x => parityLimit_eq_of_limit 0 _ _ (converges x),
    fun x => parityLimit_eq_of_limit 1 _ _ (converges x)⟩
  intro equal
  have same := congrFun equal b
  change parityLimit 0 (T b) = parityLimit 1 (T b) at same
  rw [hb, parityLimit_separates.1, parityLimit_separates.2] at same
  exact one_ne_zero same

end Wickstead
