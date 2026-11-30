import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.List.GetD
import Mathlib.Tactic

set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

namespace SubRamsey

def offset (r : Nat) : Nat :=
  [0,0,1,2,2,3,3,3,4,4,5,5,6,6,7,7,8].getD r 0

def periodicCap (n : Nat) : Nat :=
  if n = 1 then 1 else 8 * (n / 17) + offset (n % 17)

def predictedCap (n : Nat) : Nat :=
  periodicCap n - (if n = 8 ∨ n = 16 then 1 else 0)

def thresholdOffset (r : Nat) : Nat :=
  [2,3,5,8,10,12,14,16].getD r 0

def threshold (k : Nat) : Nat :=
  if k = 3 then 9 else if k = 7 then 17
  else 17 * (k / 8) + thresholdOffset (k % 8)

def testCap (n : Nat) : Nat := periodicCap n - 1

def red15Offset (r : Nat) : Nat :=
  [0,0,0,1,1,2,2,3,3,4,4,5,6,6,7].getD r 0

def red15Minimum (n : Nat) : Nat := 8 * (n / 15) + red15Offset (n % 15)

abbrev DensityInputs (n : Nat) : Prop :=
  let k := testCap n
  let t := (n+4)/6
  5*t < n ∧ 2*t ≤ k ∧ 2*k+3 ≤ n ∧ k < n/2 ∧ k < red15Minimum n

abbrev ExclusionMargins (n : Nat) : Prop :=
  let k := testCap n
  80 + 48*k < 23*n ∧ n + 54 + 42*k < 21*n

private theorem tailBase (r : Fin 510) :
    DensityInputs (159 + r.val) ∧ ExclusionMargins (159 + r.val) := by
  revert r
  decide

private theorem tailStep {n : Nat} (hn : 159 ≤ n)
    (h : DensityInputs n ∧ ExclusionMargins n) :
    DensityInputs (n+510) ∧ ExclusionMargins (n+510) := by
  have hperiod : periodicCap (n+510) = periodicCap n + 240 := by
    have hm : (n+510)%17 = n%17 := by omega
    have hd : (n+510)/17 = n/17 + 30 := by omega
    simp [periodicCap, show n ≠ 1 by omega, show n+510 ≠ 1 by omega, hm, hd]
    omega
  have hp : 0 < periodicCap n := by
    have hd : 0 < n/17 := by omega
    simp [periodicCap, show n ≠ 1 by omega]
    omega
  have hk : testCap (n+510) = testCap n + 240 := by
    unfold testCap
    omega
  have hr : red15Minimum (n+510) = red15Minimum n + 272 := by
    have hm : (n+510)%15 = n%15 := by omega
    have hd : (n+510)/15 = n/15 + 34 := by omega
    simp [red15Minimum, hm, hd]
    omega
  unfold DensityInputs ExclusionMargins at *
  dsimp only at *
  rw [hk, hr]
  omega

theorem density_and_margins_forever {n : Nat} (hn : 159 ≤ n) :
    DensityInputs n ∧ ExclusionMargins n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases he : n < 669
    · have hb := tailBase ⟨n-159, by omega⟩
      rwa [show 159 + (n-159) = n by omega] at hb
    · have hp := tailStep (n := n-510) (by omega)
          (ih (n-510) (by omega) (by omega))
      rwa [show n-510+510 = n by omega] at hp

def Avoids (n : Nat) (c : Nat → Nat) : Prop :=
  ∀ a d, 0 < d → a + 2*d < n →
    c a = c (a+d) ∨ c a = c (a+2*d) ∨ c (a+d) = c (a+2*d)

def classSize (n : Nat) (c : Nat → Nat) (j : Nat) : Nat :=
  ((Finset.range n).filter (fun i => c i = j)).card

def Admits (n k : Nat) : Prop :=
  ∃ c, Avoids n c ∧ ∀ j, classSize n c j ≤ k

def Forces (n k : Nat) : Prop := ¬ Admits n k

theorem admits_left {m n k : Nat} (hmn : m ≤ n) (h : Admits n k) :
    Admits m k := by
  obtain ⟨c, hc, hb⟩ := h
  refine ⟨c, fun a d hd ha => hc a d hd (by omega), fun j => ?_⟩
  apply Nat.le_trans _ (hb j)
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hmn))

/-- Colors 0,1,2 respectively encode green, red, and blue. -/
def period17 (s i : Nat) : Nat :=
  let r := (s+i)%17
  if r=0 then 0 else if r ∈ ([1,2,4,8,9,13,15,16] : List Nat) then 1 else 2

def period15 (s i : Nat) : Nat :=
  let r := (s+i)%15
  if r=0 then 0 else if r ∈ ([1,2,4,7,8,11,13,14] : List Nat) then 1 else 2

def phase (r : Nat) : Nat := if r = 13 then 6 else if r = 15 then 4 else 0

private theorem period17_AP :
    ∀ a d : Fin 17,
      period17 0 a.val = period17 0 (a.val+d.val) ∨
      period17 0 a.val = period17 0 (a.val+2*d.val) ∨
      period17 0 (a.val+d.val) = period17 0 (a.val+2*d.val) := by decide

theorem periodic_avoids (s n : Nat) : Avoids n (period17 s) := by
  intro a d _ _
  have h := period17_AP
    ⟨(s+a)%17, Nat.mod_lt _ (by decide)⟩ ⟨d%17, Nat.mod_lt _ (by decide)⟩
  change period17 0 ((s+a)%17) = period17 0 ((s+a)%17+d%17) ∨
    period17 0 ((s+a)%17) = period17 0 ((s+a)%17+2*(d%17)) ∨
    period17 0 ((s+a)%17+d%17) = period17 0 ((s+a)%17+2*(d%17)) at h
  unfold period17 at *
  have e0 : ((s+a)%17)%17 = (s+a)%17 := by omega
  have e1 : ((s+a)%17+d%17)%17 = (s+(a+d))%17 := by omega
  have e2 : ((s+a)%17+2*(d%17))%17 = (s+(a+2*d))%17 := by omega
  simpa [e0, e1, e2] using h

private theorem classSize_as_sum (n : Nat) (c : Nat → Nat) (j : Nat) :
    classSize n c j = ∑ i ∈ Finset.range n, if c i = j then 1 else 0 := by
  rw [Finset.sum_boole]
  rfl

private theorem periodic_count (c : Nat → Nat) (period q r j : Nat)
    (hperiod : ∀ i, c (period+i) = c i) :
    classSize (period*q+r) c j =
      q * classSize period c j + classSize r c j := by
  induction q with
  | zero => simp
  | succ q ih =>
    have e : period*(q+1)+r = period+(period*q+r) := by rw [Nat.mul_succ]; omega
    rw [e, classSize_as_sum, Finset.sum_range_add]
    simp_rw [hperiod]
    rw [← classSize_as_sum, ← classSize_as_sum, ih, Nat.add_mul]
    omega

private theorem period17_step (s i : Nat) : period17 s (17+i) = period17 s i := by
  unfold period17
  have em : (s+(17+i))%17 = (s+i)%17 := by omega
  simp [em]

private theorem period15_step (s i : Nat) : period15 s (15+i) = period15 s i := by
  unfold period15
  have em : (s+(15+i))%15 = (s+i)%15 := by omega
  simp [em]

private theorem period15_shift (s i : Nat) : period15 s i = period15 (s%15) i := by
  unfold period15
  have h : (s+i)%15 = (s%15+i)%15 := by omega
  rw [h]

private theorem period17_shift (s i : Nat) : period17 s i = period17 (s%17) i := by
  unfold period17
  have h : (s+i)%17 = (s%17+i)%17 := by omega
  rw [h]

private theorem red15_table :
    ∀ s r : Fin 15, classSize 15 (period15 s.val) 1 = 8 ∧
      red15Offset r.val ≤ classSize r.val (period15 s.val) 1 := by decide

/-- A full colored interval of the 15-period has at least the red count used by
the geometric argument, independently of its phase. -/
theorem red15_bound (s n : Nat) :
    red15Minimum n ≤ classSize n (period15 s) 1 := by
  let ss : Fin 15 := ⟨s%15, Nat.mod_lt _ (by decide)⟩
  let r : Fin 15 := ⟨n%15, Nat.mod_lt _ (by decide)⟩
  obtain ⟨hf, hr⟩ := red15_table ss r
  have hphase : period15 s = period15 ss.val := funext (period15_shift s)
  have n' : 15*(n/15)+r.val = n := by dsimp [r]; omega
  rw [hphase]
  conv_rhs => rw [← n']
  rw [periodic_count _ 15 _ _ _ (period15_step _), hf]
  change 8*(n/15) + red15Offset r.val ≤ (n/15)*8 + _
  omega

private theorem period17_table :
    ∀ s r : Fin 17,
      classSize 17 (period17 s.val) 1 = 8 ∧
      classSize 17 (period17 s.val) 2 = 8 ∧
      (offset r.val ≤ classSize r.val (period17 s.val) 1 ∨
       offset r.val ≤ classSize r.val (period17 s.val) 2) := by decide

/-- In every period-17 phase, either red or blue reaches the Period-17 cap. -/
theorem period17_bound (s n : Nat) (hn : n ≠ 1) :
    periodicCap n ≤ classSize n (period17 s) 1 ∨
    periodicCap n ≤ classSize n (period17 s) 2 := by
  let ss : Fin 17 := ⟨s%17, Nat.mod_lt _ (by decide)⟩
  let r : Fin 17 := ⟨n%17, Nat.mod_lt _ (by decide)⟩
  obtain ⟨hred, hblue, hwin⟩ := period17_table ss r
  have hphase : period17 s = period17 ss.val := funext (period17_shift s)
  have n' : 17*(n/17)+r.val = n := by dsimp [r]; omega
  have hcount (j : Nat) :
      classSize n (period17 ss.val) j =
        (n/17)*classSize 17 (period17 ss.val) j + classSize r.val (period17 ss.val) j := by
    conv_lhs => rw [← n']
    exact periodic_count _ 17 _ _ _ (period17_step _)
  rw [hphase, hcount 1, hcount 2, hred, hblue]
  unfold periodicCap
  rw [ite_eq_right hn]
  change 8*(n/17)+offset r.val ≤ _ ∨ 8*(n/17)+offset r.val ≤ _
  obtain h | h := hwin
  · left; omega
  · right; omega

def residuePredecessors (period : Nat) (color : Nat → Nat) (r : Nat) : Prop :=
  color (period+r-1) = 2 ∨ color (period+r-2) = 2 ∨
  ∃ u : Fin 9, 0 < u.val ∧ 2*u.val ≤ period ∧
    ((color (period+r-u.val) = 1 ∧ color (period+r-2*u.val) = 2) ∨
     (color (period+r-u.val) = 2 ∧ color (period+r-2*u.val) = 1))

private theorem predecessors15 :
    ∀ r : Fin 15, 0 < r.val → residuePredecessors 15 (period15 0) r.val := by
  unfold residuePredecessors
  decide

private theorem predecessors17 :
    ∀ r : Fin 17, 0 < r.val → residuePredecessors 17 (period17 0) r.val := by
  unfold residuePredecessors
  decide

theorem short_period_predecessors (d r : Nat) (hd : d=15 ∨ d=17)
    (hr : 0<r) (hrd : r<d) :
    residuePredecessors d (if d=15 then period15 0 else period17 0) r := by
  rcases hd with hd | hd <;> subst d
  · simpa using predecessors15 ⟨r,hrd⟩ hr
  · simpa using predecessors17 ⟨r,hrd⟩ hr

private theorem periods_at_phase :
    ∀ r : Fin 17, ∀ j : Fin 3,
      classSize 17 (period17 (phase r.val)) j.val = (if j.val=0 then 1 else 8) := by
  decide

private theorem remainder_at_phase :
    ∀ r : Fin 17, ∀ j : Fin 3, 0 < j.val →
      classSize r.val (period17 (phase r.val)) j.val ≤ offset r.val := by
  decide

private theorem remainder_green :
    ∀ r : Fin 17, classSize r.val (period17 (phase r.val)) 0 ≤ 1 := by decide

private theorem periodic17_range (s i : Nat) : period17 s i < 3 := by
  unfold period17
  dsimp only
  split <;> try decide
  split <;> decide

private theorem classSize_outside {n j : Nat} {c : Nat → Nat}
    (hc : ∀ i, c i < 3) (hj : 3 ≤ j) : classSize n c j = 0 := by
  unfold classSize
  have he : Finset.filter (fun i => c i = j) (Finset.range n) = ∅ :=
    Finset.filter_eq_empty_iff.mpr (fun i _ h => by have := hc i; omega)
  rw [he]
  rfl

theorem periodic_admits (n : Nat) (hn : 0 < n) : Admits n (periodicCap n) := by
  by_cases hsingle : n = 1
  · subst n
    refine ⟨fun _ => 0, fun a d hd ha => by omega, fun j => ?_⟩
    unfold periodicCap classSize
    have h : ((Finset.range 1).filter (fun _ => 0=j)).card ≤ 1 := by
      simpa using Finset.card_filter_le (s := Finset.range 1) (p := fun _ => 0=j)
    simpa using h
  let r : Fin 17 := ⟨n%17, Nat.mod_lt _ (by decide)⟩
  let q := n/17
  have hn' : n = 17*q+r.val := by dsimp [q,r]; omega
  refine ⟨period17 (phase r.val), periodic_avoids _ _, fun j => ?_⟩
  by_cases hj : j < 3
  · let jc : Fin 3 := ⟨j,hj⟩
    have hblock := periods_at_phase r jc
    have hres := remainder_at_phase r jc
    change classSize 17 (period17 (phase r.val)) j = (if j = 0 then 1 else 8) at hblock
    change 0 < j → classSize r.val (period17 (phase r.val)) j ≤ offset r.val at hres
    have h : classSize n (period17 (phase r.val)) j =
        q * classSize 17 (period17 (phase r.val)) j +
          classSize r.val (period17 (phase r.val)) j := by
      conv_lhs => rw [hn']
      exact periodic_count _ 17 q r.val j (period17_step _)
    rw [h, hblock]
    unfold periodicCap
    rw [ite_eq_right hsingle]
    change _ ≤ 8*q + offset r.val
    by_cases hj0 : j = 0
    · subst j
      simp only [ite_true, mul_one]
      have hg := remainder_green r
      by_cases hq : q = 0
      · have h2 : 2 ≤ r.val := by omega
        have hh : ∀ v : Fin 17, 2 ≤ v.val → 1 ≤ offset v.val := by decide
        specialize hh r h2
        omega
      · omega
    · simp only [ite_eq_right hj0]
      specialize hres (by omega)
      omega
  · rw [classSize_outside (periodic17_range _) (by omega)]
    exact Nat.zero_le _

def smallWord (n i : Nat) : Nat :=
  (if n = 8 then [0,1,1,2,1,2,2,0] else [0,1,0,0,2,0,2,2,2,0,0,2,0,2,2,1]).getD i 0

private theorem smallWord_avoids (n : Nat) (hn : n = 8 ∨ n = 16) :
    Avoids n (smallWord n) := by
  have h : ∀ m : Fin 17, m.val = 8 ∨ m.val = 16 →
      ∀ a d : Fin 16, 0 < d.val → a.val+2*d.val < m.val →
        smallWord m.val a.val = smallWord m.val (a.val+d.val) ∨
        smallWord m.val a.val = smallWord m.val (a.val+2*d.val) ∨
        smallWord m.val (a.val+d.val) = smallWord m.val (a.val+2*d.val) := by decide
  intro a d hd had
  exact h ⟨n, by omega⟩ hn ⟨a, by omega⟩ ⟨d, by omega⟩ hd had

private theorem smallWord_range (n i : Nat) : smallWord n i < 3 := by
  by_cases hi : i < 16
  · have h : ∀ i : Fin 16, smallWord 8 i.val < 3 ∧ smallWord 16 i.val < 3 := by decide
    obtain ⟨h8,h16⟩ := h ⟨i,hi⟩
    by_cases hn : n = 8
    · simpa [hn] using h8
    · simpa [smallWord, hn] using h16
  · unfold smallWord
    split <;> rw [List.getD_eq_default] <;> simp <;> omega

theorem upper_cap (n : Nat) (hn : 0 < n) : Admits n (predictedCap n) := by
  by_cases he : n = 8 ∨ n = 16
  · refine ⟨smallWord n, smallWord_avoids n he, fun j => ?_⟩
    by_cases hj : j < 3
    · have h : ∀ m : Fin 17, m.val = 8 ∨ m.val = 16 → ∀ i : Fin 3,
          classSize m.val (smallWord m.val) i.val ≤ predictedCap m.val := by decide
      exact h ⟨n, by omega⟩ he ⟨j,hj⟩
    · rw [classSize_outside (smallWord_range _) (by omega)]
      exact Nat.zero_le _
  · simpa [predictedCap, he] using periodic_admits n hn

private theorem admits_wider {n k l : Nat} (hkl : k ≤ l) :
    Admits n k → Admits n l := by
  rintro ⟨c, ha, hc⟩
  exact ⟨c, ha, fun j => (hc j).trans hkl⟩

private theorem shortDensity : ∀ n : Fin 159, 23 ≤ n.val → DensityInputs n.val := by
  decide

theorem density_everywhere {n : Nat} (hn : 23 ≤ n) : DensityInputs n := by
  by_cases ht : 159 ≤ n
  · exact (density_and_margins_forever ht).1
  · exact shortDensity ⟨n, by omega⟩ hn

def residualSizes : List Nat :=
  [25,27,29,31,33,36,37,39,42,44,46,48,50,53,54,56,59,61,63,65,67,
   70,71,73,76,78,80,82,84,88,90,93,95,97,99,101,105,107,112,114,
   116,118,122,124,135,139,141,156,158]

private theorem splitShort : ∀ n : Fin 159, 23 ≤ n.val →
    ExclusionMargins n.val ∨
    predictedCap n.val ≤ predictedCap (n.val-1) ∨ n.val ∈ residualSizes := by
  decide

private theorem predicted_periodic {n : Nat} (hn : 23 ≤ n) :
    predictedCap n = periodicCap n := by
  simp [predictedCap, show n ≠ 8 by omega, show n ≠ 16 by omega]

/--
The two finite enumerations and the geometric reduction are explicit inputs.
The passage from those inputs to all lengths uses kernel-computed arithmetic.
-/
theorem global_lower
    (small : ∀ n, 1 ≤ n → n ≤ 22 → Forces n (predictedCap n-1))
    (residual : ∀ n ∈ residualSizes, Forces n (testCap n))
    (geometry : ∀ n, 23 ≤ n → DensityInputs n → ExclusionMargins n →
      Forces n (testCap n))
    {n k : Nat} (hn : 0 < n) (hk : k < predictedCap n) : Forces n k := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hw : k ≤ predictedCap n - 1 := by omega
    intro ha
    by_cases hs : n ≤ 22
    · exact small n hn hs (admits_wider hw ha)
    have hn23 : 23 ≤ n := by omega
    have ht : k ≤ testCap n := by
      simpa [testCap, predicted_periodic hn23] using hw
    have htest := admits_wider ht ha
    by_cases hlarge : 159 ≤ n
    · obtain ⟨hd, hm⟩ := density_and_margins_forever hlarge
      exact geometry n hn23 hd hm htest
    obtain hm | hw' | hr := splitShort ⟨n,by omega⟩ hn23
    · exact geometry n hn23 (density_everywhere hn23) hm htest
    · exact ih (n-1) (by omega) (by omega) (by exact lt_of_lt_of_le hk hw')
        (admits_left (by omega) ha)
    · exact residual n hr htest

private theorem threshold_small :
    ∀ r : Fin 8, 0 < r.val → 1 < threshold r.val ∧
      predictedCap (threshold r.val - 1) ≤ r.val ∧ r.val < predictedCap (threshold r.val) := by
  decide

private theorem offset_specs :
    ∀ r : Fin 8, 2 ≤ thresholdOffset r.val ∧ thresholdOffset r.val < 17 ∧
      offset (thresholdOffset r.val - 1) ≤ r.val ∧ r.val < offset (thresholdOffset r.val) := by
  decide

private theorem threshold_core (a : Nat) (r : Fin 8) :
    let k := 8*a+r.val
    0 < k → 1 < threshold k ∧
      predictedCap (threshold k - 1) ≤ k ∧ k < predictedCap (threshold k) := by
  dsimp only
  intro hk
  by_cases ha : a = 0
  · simpa [ha] using threshold_small r (by simpa [ha] using hk)
  obtain ⟨hd2, hd17, hp, hn⟩ := offset_specs r
  let d := thresholdOffset r.val
  have hr := r.isLt
  have hq : (8*a+r.val)/8 = a := by omega
  have hm : (8*a+r.val)%8 = r.val := by omega
  have h3 : 8*a+r.val ≠ 3 := by omega
  have h7 : 8*a+r.val ≠ 7 := by omega
  have ht : threshold (8*a+r.val) = 17*a+d := by
    simp [threshold, h3, h7, hq, hm, d]
  change 2 ≤ d at hd2
  change d < 17 at hd17
  change offset (d-1) ≤ r.val at hp
  change r.val < offset d at hn
  have getCap (e : Nat) (he : 1 ≤ e) (he' : e < 17) :
      predictedCap (17*a+e) = 8*a+offset e := by
    have hquot : (17*a+e)/17 = a := by omega
    have hmod : (17*a+e)%17 = e := by omega
    have h1 : 17*a+e ≠ 1 := by omega
    have h8 : 17*a+e ≠ 8 := by omega
    have h16 : 17*a+e ≠ 16 := by omega
    simp [predictedCap, periodicCap, hquot, hmod, h1, h8, h16]
  rw [ht, show 17*a+d-1 = 17*a+(d-1) by omega,
    getCap (d-1) (by omega) (by omega), getCap d (by omega) hd17]
  omega

theorem adjacent_caps {k : Nat} (hk : 0 < k) :
    1 < threshold k ∧ predictedCap (threshold k - 1) ≤ k ∧
      k < predictedCap (threshold k) := by
  let r : Fin 8 := ⟨k % 8, Nat.mod_lt _ (by decide)⟩
  have h : 8 * (k/8) + r.val = k := by dsimp [r]; omega
  simpa [h] using threshold_core (k/8) r (by omega)

theorem exact_threshold
    (small : ∀ n, 1 ≤ n → n ≤ 22 → Forces n (predictedCap n-1))
    (residual : ∀ n ∈ residualSizes, Forces n (testCap n))
    (geometry : ∀ n, 23 ≤ n → DensityInputs n → ExclusionMargins n →
      Forces n (testCap n))
    {k : Nat} (hk : 0 < k) :
    Forces (threshold k) k ∧
      ∀ n, 0 < n → Forces n k → threshold k ≤ n := by
  obtain ⟨ht, hprev, hnext⟩ := adjacent_caps hk
  refine ⟨global_lower small residual geometry (by omega) hnext, ?_⟩
  intro n hn hforce
  by_contra! hlt
  obtain ⟨c, hfree, hcap⟩ := upper_cap (threshold k - 1) (by omega)
  exact hforce <| admits_left (by omega)
    ⟨c, hfree, fun j => (hcap j).trans hprev⟩

end SubRamsey
