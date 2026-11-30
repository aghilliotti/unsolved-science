import Mathlib.Data.Int.Basic
import Mathlib.Tactic

/-! Counter semantics for fixed-order three-machine flow-shop makespan.
The Parikh-language preprocessing and ILP construction are in the manuscript. -/

namespace ThreeMachineFlowShop

structure Job where
  a : ℤ
  b : ℤ
  c : ℤ

def canonicalTest (limit : ℤ) : List Job → ℤ → ℤ → ℤ → Prop
  | [], _, _, _ => True
  | j :: jobs, x, y, peak =>
    let next := max peak (x + j.a)
    next + y + j.b ≤ limit ∧
      canonicalTest limit jobs (x + j.a - j.b) (y + j.b - j.c) next

/-- A legal route records cumulative shift totals immediately before jobs. -/
def legalTotals (limit : ℤ) : List Job → ℤ → ℤ → ℤ → Prop
  | [], _, _, _ => True
  | j :: jobs, x, y, shifts =>
    ∃ next : ℤ, shifts ≤ next ∧ x + j.a ≤ next ∧ next + y + j.b ≤ limit ∧
      legalTotals limit jobs (x + j.a - j.b) (y + j.b - j.c) next

theorem canonical_gives_totals (limit : ℤ) (jobs : List Job) :
    ∀ x y peak, canonicalTest limit jobs x y peak → legalTotals limit jobs x y peak := by
  induction jobs with
  | nil =>
    simp [canonicalTest, legalTotals]
  | cons j jobs ih =>
    intro x y peak h
    change max peak (x + j.a) + y + j.b ≤ limit ∧
      canonicalTest limit jobs (x + j.a - j.b) (y + j.b - j.c) (max peak (x + j.a)) at h
    exact ⟨max peak (x + j.a), le_max_left _ _, le_max_right _ _, h.1,
      ih _ _ _ h.2⟩

theorem totals_give_canonical (limit : ℤ) (jobs : List Job) :
    ∀ x y peak shifts, peak ≤ shifts →
      legalTotals limit jobs x y shifts → canonicalTest limit jobs x y peak := by
  induction jobs with
  | nil =>
    simp [canonicalTest]
  | cons j jobs ih =>
    intro x y peak shifts hPeak hLegal
    obtain ⟨next, hShift, hFirst, hSecond, hRest⟩ := hLegal
    have hNext : max peak (x + j.a) ≤ next := max_le (hPeak.trans hShift) hFirst
    constructor
    · omega
    · exact ih _ _ _ _ hNext hRest

theorem canonical_iff_legal_totals (limit : ℤ) (jobs : List Job) :
    canonicalTest limit jobs 0 0 0 ↔ legalTotals limit jobs 0 0 0 :=
  ⟨canonical_gives_totals limit jobs 0 0 0,
    totals_give_canonical limit jobs 0 0 0 0 le_rfl⟩

/-- The legal totals correspond to nonnegative shift counts plus the two guards. -/
theorem two_counter_step (limit x y shifts next : ℤ) (j : Job) :
    (shifts ≤ next ∧ x + j.a ≤ next ∧ next + y + j.b ≤ limit) ↔
      (0 ≤ next - shifts ∧ j.a ≤ (shifts - x) + (next - shifts) ∧
        j.b ≤ (limit - shifts - y) - (next - shifts)) := by
  omega

/-- A single job's displacements preserve the two counter representations. -/
theorem job_update (limit x y shifts : ℤ) (j : Job) :
    (shifts - x + (j.b - j.a), limit - shifts - y + (j.c - j.b)) =
      (shifts - (x + j.a - j.b), limit - shifts - (y + j.b - j.c)) := by
  ext <;> omega

/-- Each remaining shift is enabled when enough stock remains for the batch. -/
theorem each_shift_enabled (v count used : ℤ) (hCount : count ≤ v) (hStep : used < count) :
    1 ≤ v - used := by
  omega

end ThreeMachineFlowShop
