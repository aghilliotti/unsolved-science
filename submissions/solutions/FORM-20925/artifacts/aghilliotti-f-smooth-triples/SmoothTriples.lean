import Mathlib.NumberTheory.PythagoreanTriples
import Mathlib.NumberTheory.SmoothNumbers
import Mathlib.Tactic

namespace SmoothTriples

abbrev scale : ℕ := 10368000

def valueEquation (a b c v : ℕ) : Prop :=
  18 * (a + b + c)^2 * v = 720^3 * a * b

/-- Equation (1) at the fixed source parameter k=720. -/
def rationalValue (a b c : ℕ) : ℚ :=
  720^3 * a * b / (18 * ((a : ℚ) + b + c)^2)

lemma valueEquation_rational (a b c v : ℕ) (hc : 0 < c) :
    valueEquation a b c v ↔ rationalValue a b c = v := by
  have hc' : (0 : ℚ) < c := by exact_mod_cast hc
  have hden : (18 * ((a : ℚ) + b + c)^2) ≠ 0 := by positivity
  rw [rationalValue, div_eq_iff hden, mul_comm (v : ℚ)]
  unfold valueEquation
  exact_mod_cast eq_comm

def smoothValue (a b c : ℕ) : Prop :=
  ∃ v ∈ Nat.smoothNumbers 6, valueEquation a b c v

def primitiveTriple (a b c : ℕ) : Prop :=
  0 < a ∧ 0 < b ∧ 0 < c ∧ a.Coprime b ∧ a^2 + b^2 = c^2

lemma parameter_shape_of_odd (a b c : ℕ) (h : primitiveTriple a b c)
    (hodd : a % 2 = 1) :
    ∃ m n : ℕ, 0 < n ∧ n < m ∧ m.Coprime n ∧ Odd (m+n) ∧
      a = m^2 - n^2 ∧ b = 2*m*n ∧ c = m^2+n^2 := by
  rcases h with ⟨ha,hb,hc,hcop,heq⟩
  have hp : PythagoreanTriple (a : ℤ) (b : ℤ) (c : ℤ) := by
    unfold PythagoreanTriple
    exact_mod_cast (by simpa [pow_two] using heq : a*a+b*b=c*c)
  have hi : Int.gcd (a : ℤ) (b : ℤ) = 1 := by
    simpa [Int.gcd, Nat.Coprime] using hcop
  obtain ⟨m, n, h₁, h₂, h₃, hmnc, hpar, hm₀⟩ :=
    hp.coprime_classification' hi (by exact_mod_cast hodd) (by exact_mod_cast hc)
  have hb' : (0 : ℤ) < b := by exact_mod_cast hb
  have ha' : (0 : ℤ) < a := by exact_mod_cast ha
  have hmn : 0 < m * n := by nlinarith only [h₂,hb']
  have hn₀ : 0 < n := pos_of_mul_pos_right hmn hm₀
  have hnm : n < m := by
    by_contra! hcontra
    have hsq : m^2 ≤ n^2 := pow_le_pow_left₀ hm₀ hcontra 2
    linarith only [ha',h₁,hsq]
  have hcm : (m.toNat : ℤ) = m := Int.toNat_of_nonneg hm₀
  have hcn : (n.toNat : ℤ) = n := Int.toNat_of_nonneg hn₀.le
  have hnpos : 0 < n.toNat := by omega
  have hlt : n.toNat < m.toNat := by omega
  have hodd' : (m+n) % 2 = 1 := by
    rcases hpar with hpar | hpar <;> omega
  refine ⟨m.toNat,n.toNat,hnpos,hlt,?_,?_,?_,?_,?_⟩
  · change Nat.gcd m.toNat n.toNat = 1
    have hm' : m.natAbs = m.toNat := by omega
    have hn' : n.natAbs = n.toNat := by omega
    simpa only [Int.gcd, hm', hn'] using hmnc
  · rw [Nat.odd_iff]
    omega
  · have hbsub : n.toNat^2 ≤ m.toNat^2 := Nat.pow_le_pow_left hlt.le _
    apply Int.ofNat_inj.mp
    push_cast [Nat.cast_sub hbsub]
    simpa only [hcm,hcn] using h₁
  · apply Int.ofNat_inj.mp
    push_cast
    simpa only [hcm,hcn] using h₂
  · apply Int.ofNat_inj.mp
    push_cast
    simpa only [hcm,hcn] using h₃

lemma parameter_shape (a b c : ℕ) (h : primitiveTriple a b c) :
    ∃ m n : ℕ, 0 < n ∧ n < m ∧ m.Coprime n ∧ Odd (m+n) ∧
      ((a = m^2 - n^2 ∧ b = 2*m*n) ∨ (b = m^2 - n^2 ∧ a = 2*m*n)) ∧
      c = m^2+n^2 := by
  have hp : PythagoreanTriple (a : ℤ) (b : ℤ) (c : ℤ) := by
    unfold PythagoreanTriple
    exact_mod_cast (by simpa [pow_two] using h.2.2.2.2 : a*a+b*b=c*c)
  have hi : Int.gcd (a : ℤ) (b : ℤ) = 1 := by
    simpa [Int.gcd, Nat.Coprime] using h.2.2.2.1
  rcases hp.even_odd_of_coprime hi with ⟨_,hb⟩ | ⟨ha,_⟩
  · obtain ⟨m,n,hn,hnm,hg,hs,ha',hb',hc⟩ := parameter_shape_of_odd b a c
      ⟨h.2.1,h.1,h.2.2.1,h.2.2.2.1.symm,by rw [add_comm]; exact h.2.2.2.2⟩
      (by exact_mod_cast hb)
    exact ⟨m,n,hn,hnm,hg,hs,Or.inr ⟨ha',hb'⟩,hc⟩
  · obtain ⟨m,n,hn,hnm,hg,hs,ha',hb',hc⟩ :=
      parameter_shape_of_odd a b c h (by exact_mod_cast ha)
    exact ⟨m,n,hn,hnm,hg,hs,Or.inl ⟨ha',hb'⟩,hc⟩

lemma parameter_leg (m n : ℕ) (hnm : n ≤ m) :
    m^2 - n^2 = (m+n)*(m-n) := by
  have hm : n^2 ≤ m^2 := Nat.pow_le_pow_left hnm _
  apply Int.ofNat_inj.mp
  push_cast [Nat.cast_sub hm, Nat.cast_sub hnm]
  ring

lemma parameter_value (m n v : ℕ) (hn : 0 < n) (hnm : n < m) :
    valueEquation (m^2-n^2) (2*m*n) (m^2+n^2) v ↔
      m*(m+n)*v = scale*n*(m-n) := by
  have hm : 0 < m := by omega
  have ha := parameter_leg m n hnm.le
  have hsq := Nat.sub_add_cancel (Nat.pow_le_pow_left hnm.le 2)
  have hper : (m^2-n^2) + (2*m*n) + (m^2+n^2) = 2*(m*(m+n)) := by
    nlinarith only [hsq]
  unfold valueEquation
  rw [hper, ha]
  constructor
  · intro h
    have he :
        72*(m*(m+n))*(m*(m+n)*v) =
          72*(m*(m+n))*(scale*n*(m-n)) := by
      nlinarith only [h]
    exact mul_left_cancel₀ (by positivity : 72*(m*(m+n)) ≠ 0) he
  · intro h
    have he := congrArg (fun x : ℕ => (72*(m*(m+n)))*x) h
    nlinarith only [he]

lemma coprime_reduced (m n : ℕ) (hnm : n < m)
    (hg : m.Coprime n) (hs : Odd (m+n)) :
    (m*(m+n)).Coprime (n*(m-n)) := by
  have hm : m.Coprime (m-n) := (Nat.coprime_self_sub_right hnm.le).mpr hg
  have hsn : (m+n).Coprime n := Nat.coprime_add_self_left.mpr hg
  have hs2 : (m+n).Coprime 2 := Nat.coprime_two_right.mpr hs
  have hd : (m+n).Coprime (m-n) := by
    have hp : (m+n).Coprime (2*n) := hs2.mul_right hsn
    have he : m+n-(m-n) = 2*n := by omega
    have hh : (m+n).Coprime (m+n-(m-n)) := by simpa only [he] using hp
    exact (Nat.coprime_self_sub_right (show m-n ≤ m+n by omega)).mp hh
  exact (hg.mul_right hm).mul_left (hsn.mul_right hd)

lemma parameter_divides (m n v : ℕ) (hnm : n < m)
    (hg : m.Coprime n) (hs : Odd (m+n))
    (he : m*(m+n)*v = scale*n*(m-n)) :
    m*(m+n) ∣ scale := by
  apply (coprime_reduced m n hnm hg hs).dvd_mul_right.mp
  use v
  simpa only [mul_assoc] using he.symm


lemma valueEquation_swap (a b c v : ℕ) :
    valueEquation a b c v ↔ valueEquation b a c v := by
  simp only [valueEquation, Nat.add_comm a b, mul_assoc, mul_comm a b]

private lemma smooth_pow {x : ℕ} (h : x ∈ Nat.smoothNumbers 6) (k : ℕ) :
    x^k ∈ Nat.smoothNumbers 6 := by
  induction k with
  | zero =>
    simpa only [pow_zero] using
      (Nat.mem_smoothNumbers_of_lt (by decide) (by decide) : 1 ∈ Nat.smoothNumbers 6)
  | succ k ih => simpa only [pow_succ] using Nat.mul_mem_smoothNumbers ih h

lemma scale_smooth : scale ∈ Nat.smoothNumbers 6 := by
  have h2 : 2 ∈ Nat.smoothNumbers 6 := Nat.mem_smoothNumbers_of_lt (by decide) (by decide)
  have h3 : 3 ∈ Nat.smoothNumbers 6 := Nat.mem_smoothNumbers_of_lt (by decide) (by decide)
  have h5 : 5 ∈ Nat.smoothNumbers 6 := Nat.mem_smoothNumbers_of_lt (by decide) (by decide)
  change 2^10*3^4*5^3 ∈ Nat.smoothNumbers 6
  exact Nat.mul_mem_smoothNumbers
    (Nat.mul_mem_smoothNumbers (smooth_pow h2 10) (smooth_pow h3 4)) (smooth_pow h5 3)

lemma parameter_smooth_value (m n : ℕ) (hn : 0 < n) (hnm : n < m)
    (hg : m.Coprime n) (hs : Odd (m+n)) :
    smoothValue (m^2-n^2) (2*m*n) (m^2+n^2) ↔
      m*(m+n) ∣ scale ∧ (m^2-n^2) ∈ Nat.smoothNumbers 6
        ∧ (2*m*n) ∈ Nat.smoothNumbers 6 := by
  unfold smoothValue
  simp only [parameter_value m n _ hn hnm]
  have hleg := parameter_leg m n hnm.le
  constructor
  · rintro ⟨v,hv,he⟩
    have hD := parameter_divides m n v hnm hg hs he
    have hm : m ∈ Nat.smoothNumbers 6 :=
      Nat.mem_smoothNumbers_of_dvd scale_smooth ((dvd_mul_right m (m+n)).trans hD)
    have hsum : m+n ∈ Nat.smoothNumbers 6 :=
      Nat.mem_smoothNumbers_of_dvd scale_smooth ((dvd_mul_left (m+n) m).trans hD)
    have hnum : n*(m-n) ∣ v := by
      apply (coprime_reduced m n hnm hg hs).symm.dvd_mul_left.mp
      use scale
      rw [he]
      ring
    have hn' : n ∈ Nat.smoothNumbers 6 :=
      Nat.mem_smoothNumbers_of_dvd hv ((dvd_mul_right n (m-n)).trans hnum)
    have hd : m-n ∈ Nat.smoothNumbers 6 :=
      Nat.mem_smoothNumbers_of_dvd hv ((dvd_mul_left (m-n) n).trans hnum)
    have htwo : 2 ∈ Nat.smoothNumbers 6 := Nat.mem_smoothNumbers_of_lt (by decide) (by decide)
    exact ⟨hD, hleg ▸ Nat.mul_mem_smoothNumbers hsum hd,
      Nat.mul_mem_smoothNumbers (Nat.mul_mem_smoothNumbers htwo hm) hn'⟩
  · rintro ⟨⟨q,hq⟩,ha,hb⟩
    have hc : q ∈ Nat.smoothNumbers 6 :=
      Nat.mem_smoothNumbers_of_dvd scale_smooth ⟨m*(m+n), by rw [hq, mul_comm q]⟩
    have hn' : n ∈ Nat.smoothNumbers 6 :=
      Nat.mem_smoothNumbers_of_dvd hb (dvd_mul_left n (2*m))
    have hd : m-n ∈ Nat.smoothNumbers 6 :=
      Nat.mem_smoothNumbers_of_dvd ha (hleg ▸ dvd_mul_left (m-n) (m+n))
    refine ⟨q*n*(m-n),Nat.mul_mem_smoothNumbers (Nat.mul_mem_smoothNumbers hc hn') hd,?_⟩
    rw [hq]
    ring

lemma cutoff_shape (m n : ℕ) (hn : 0 < n) (hnm : n < m)
    (hd : m*(m+n) ∣ scale) : m^2+n^2 < scale := by
  have hu : m*(m+n) ≤ scale := Nat.le_of_dvd (by decide) hd
  have h₁ : n*n < m*n := Nat.mul_lt_mul_of_pos_right hnm hn
  nlinarith only [hu,h₁]

/-- The rational expression from the source can only be 5-smooth below the explicit denominator bound. -/
theorem hypotenuse_cutoff (a b c : ℕ) (h : primitiveTriple a b c)
    (hf : ∃ v, valueEquation a b c v) : c < scale := by
  obtain ⟨m,n,hn,hnm,hg,hs,ha,hc⟩ := parameter_shape a b c h
  rcases hf with ⟨v,he⟩
  have he' : valueEquation (m^2-n^2) (2*m*n) (m^2+n^2) v := by
    rcases ha with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · simpa only [hc] using he
    · simpa only [hc] using (valueEquation_swap _ _ _ _).mp he
  have hd := parameter_divides m n v hnm hg hs ((parameter_value m n v hn hnm).mp he')
  rw [hc]
  exact cutoff_shape m n hn hnm hd

#print axioms parameter_smooth_value
#print axioms hypotenuse_cutoff

def scaleDivisors : List ℕ :=
  (List.range 11).flatMap fun i =>
    (List.range 5).flatMap fun j =>
      (List.range 4).map fun k => 2^i*3^j*5^k

lemma mem_scaleDivisors (d : ℕ) (h : d ∣ scale) : d ∈ scaleDivisors := by
  change d ∣ 2^10 * 3^4 * 5^3 at h
  obtain ⟨u,v,hu,hv,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul h
  obtain ⟨p,q,hp,hq,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hu
  obtain ⟨i,hi,rfl⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 2)).mp hp
  obtain ⟨j,hj,rfl⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).mp hq
  obtain ⟨k,hk,rfl⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 5)).mp hv
  simp only [scaleDivisors, List.mem_flatMap, List.mem_range, List.mem_map]
  exact ⟨i,by omega,j,by omega,k,by omega,rfl⟩

def excludedPrimes : List ℕ := [7,11,13,17,19,23,29,31,61,71,79,107,163]

lemma excludedPrimes_spec (p : ℕ) (hp : p ∈ excludedPrimes) :
    p.Prime ∧ 6 ≤ p := by
  simp only [excludedPrimes, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl <;> norm_num

def validParameters (m s : ℕ) : Bool :=
  decide (m < s ∧ s < 2*m ∧ m.Coprime (s-m) ∧ m*s ∣ scale) &&
    !(excludedPrimes.any fun p => decide (p ∣ (s-m)*(m-(s-m))))

def verifiedPairs : List (ℕ × ℕ) :=
  scaleDivisors.flatMap fun m =>
    (scaleDivisors.filter (fun s => s%2 = 1)).filterMap fun s =>
      if validParameters m s then some (m,s-m) else none

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
lemma evaluatedPairs : verifiedPairs = [(5,4),(3,2),(2,1),(4,1)] := by
  decide +kernel

lemma smooth_parameters_in_verified (m n : ℕ) (hn : 0 < n) (hnm : n < m)
    (hg : m.Coprime n) (hs : Odd (m+n))
    (hf : smoothValue (m^2-n^2) (2*m*n) (m^2+n^2)) :
    (m,n) ∈ verifiedPairs := by
  have hTest := (parameter_smooth_value m n hn hnm hg hs).mp hf
  obtain ⟨hDiv,ho,he⟩ := hTest
  have hn' : n ∈ Nat.smoothNumbers 6 :=
    Nat.mem_smoothNumbers_of_dvd he (dvd_mul_left n (2*m))
  have hd' : m-n ∈ Nat.smoothNumbers 6 :=
    Nat.mem_smoothNumbers_of_dvd ho ((parameter_leg m n hnm.le) ▸ dvd_mul_left (m-n) (m+n))
  have hprod := Nat.mul_mem_smoothNumbers hn' hd'
  have hnot : (excludedPrimes.any fun p => decide (p ∣ n*(m-n))) = false := by
    rw [Bool.eq_false_iff]
    intro ht
    obtain ⟨p,hp,hw⟩ := List.any_eq_true.mp ht
    have hspec := excludedPrimes_spec p hp
    exact (not_lt_of_ge hspec.2) (Nat.mem_smoothNumbers'.mp hprod p hspec.1 (by simpa using hw))
  have hms := mem_scaleDivisors _ ((dvd_mul_right m (m+n)).trans hDiv)
  have hss := mem_scaleDivisors _ ((dvd_mul_left (m+n) m).trans hDiv)
  rw [Nat.odd_iff] at hs
  simp only [verifiedPairs, List.mem_flatMap, List.mem_filterMap, List.mem_filter]
  refine ⟨m,hms,m+n,⟨hss,by simpa using hs⟩,?_⟩
  have hlt : m+n < 2*m := by omega
  simp [validParameters, hDiv, hg, hn, hlt, hnot]


private lemma smooth30Power : 30^14 ∈ Nat.smoothNumbers 6 :=
  smooth_pow (Nat.mem_smoothNumbers_of_dvd scale_smooth (by decide : 30 ∣ scale)) 14

lemma smoothValue_swap (a b c : ℕ) : smoothValue a b c ↔ smoothValue b a c := by
  unfold smoothValue
  simp only [valueEquation_swap a b c]

def listed (a b c : ℕ) : Prop :=
  ((a,b,c) ∈ [(3,4,5),(5,12,13),(8,15,17),(9,40,41)]) ∨
    ((b,a,c) ∈ [(3,4,5),(5,12,13),(8,15,17),(9,40,41)])

private lemma listed_swap (a b c : ℕ) : listed a b c ↔ listed b a c := by
  unfold listed
  exact or_comm

private lemma list_of_parameters (m n : ℕ) (hn : 0 < n) (hnm : n < m)
    (hg : m.Coprime n) (hs : Odd (m+n))
    (hf : smoothValue (m^2-n^2) (2*m*n) (m^2+n^2)) :
    listed (m^2-n^2) (2*m*n) (m^2+n^2) := by
  have hm := smooth_parameters_in_verified m n hn hnm hg hs hf
  rw [evaluatedPairs] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
  rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    (unfold listed; decide)

/-- The source's four unordered positive primitive triples are exactly those having smooth F. -/
theorem exact_list (a b c : ℕ) (h : primitiveTriple a b c) :
    smoothValue a b c ↔ listed a b c := by
  constructor
  · intro hf
    obtain ⟨m,n,hn,hnm,hg,hs,ha,hc⟩ := parameter_shape a b c h
    rcases ha with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rw [hc] at hf ⊢
      exact list_of_parameters m n hn hnm hg hs hf
    · rw [hc] at hf ⊢
      exact (listed_swap _ _ _).mpr
        (list_of_parameters m n hn hnm hg hs ((smoothValue_swap _ _ _).mp hf))
  · have hs (a b c : ℕ)
        (hl : (a,b,c) ∈ [(3,4,5),(5,12,13),(8,15,17),(9,40,41)]) :
        smoothValue a b c := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hl
      rcases hl with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
      · exact ⟨1728000, Nat.mem_smoothNumbers_of_dvd smooth30Power (by decide), by unfold valueEquation; decide⟩
      · exact ⟨1382400, Nat.mem_smoothNumbers_of_dvd smooth30Power (by decide), by unfold valueEquation; decide⟩
      · exact ⟨1555200, Nat.mem_smoothNumbers_of_dvd smooth30Power (by decide), by unfold valueEquation; decide⟩
      · exact ⟨921600, Nat.mem_smoothNumbers_of_dvd smooth30Power (by decide), by unfold valueEquation; decide⟩
    rintro (hl | hl)
    · exact hs a b c hl
    · exact (smoothValue_swap _ _ _).mpr (hs b a c hl)

/-- The answer to §5 item 4 in the exact rational form of Equation (1). -/
theorem source_problem (a b c : ℕ) (h : primitiveTriple a b c) :
    (∃ v ∈ Nat.smoothNumbers 6, rationalValue a b c = (v : ℚ)) ↔ listed a b c := by
  simp only [← valueEquation_rational a b c _ h.2.2.1]
  exact exact_list a b c h

#print axioms exact_list
#print axioms source_problem
end SmoothTriples
