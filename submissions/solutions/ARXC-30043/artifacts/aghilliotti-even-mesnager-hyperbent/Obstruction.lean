import Mathlib.NumberTheory.GaussSum
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.Data.Nat.ModEq
import Mathlib.RingTheory.WittVector.Domain
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.Tactic

namespace HyperBent
open scoped BigOperators
open AddChar MulChar

section RingObstruction
variable {F R : Type*} [Field F] [Fintype F] [CommRing R] [IsDomain R]

def sign (b : Bool) : R := if b then -1 else 1

def walsh (ψ : AddChar F R) (h : F → Bool) (β : F) : R :=
  ∑ x, sign (h x) * ψ (β*x)

def signal (χ : MulChar F R) (h : F → Bool) : R :=
  ∑ x, χ x * sign (h x)

noncomputable def twisted (χ : MulChar F R) (ψ : AddChar F R) (h : F → Bool) : R :=
  ∑ β, χ⁻¹ β * walsh ψ h β

theorem twisted_eq (χ : MulChar F R) (hχ : χ ≠ 1) (ψ : AddChar F R) (h : F → Bool) :
    twisted χ ψ h = gaussSum χ⁻¹ ψ * signal χ h := by
  have hi : χ⁻¹ ≠ 1 := by
    intro hf
    apply hχ
    simpa using congrArg Inv.inv hf
  unfold twisted walsh signal
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  calc
    (∑ β : F, χ⁻¹ β * (sign (h x) * ψ (β*x))) =
        (∑ β : F, χ⁻¹ β * ψ (β*x)) * sign (h x) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro β _
      ring
    _ = gaussSum χ⁻¹ ψ * (χ x * sign (h x)) := by
      by_cases hx : x=0
      · subst x
        simp [MulChar.sum_eq_zero_of_ne_one hi]
      · let u : Fˣ := Units.mk0 x hx
        have he : (∑ β : F, χ⁻¹ β * ψ (β*x)) = gaussSum χ⁻¹ (ψ.mulShift u) := by
          simp [gaussSum, AddChar.mulShift_apply, u, mul_comm]
        rw [he,gaussSum_mulShift_eq]
        simp only [inv_inv]
        change χ x * gaussSum χ⁻¹ ψ * sign (h x) = _
        ring

def BentAt (m : Nat) (ψ : AddChar F R) (h : F → Bool) : Prop :=
  ∀ β, walsh ψ h β = (2:R)^m ∨ walsh ψ h β = -(2:R)^m

theorem bent_twisted_divisible (m : Nat) (χ : MulChar F R) (hχ : χ ≠ 1)
    (ψ : AddChar F R) (h : F → Bool) (hb : BentAt m ψ h) :
    (2:R)^(m+1) ∣ twisted χ ψ h := by
  classical
  have hi : χ⁻¹ ≠ 1 := by
    intro hf
    apply hχ
    simpa using congrArg Inv.inv hf
  let s (β : F) : R := if walsh ψ h β = (2:R)^m then 0 else -1
  have hrow (β : F) : walsh ψ h β = (2:R)^m + (2:R)^(m+1) * s β := by
    by_cases he : walsh ψ h β = (2:R)^m
    · simp [s,he]
    · have hneg := (hb β).resolve_left he
      rw [hneg,show s β = -1 by simp [s,he],pow_succ]
      ring
  refine ⟨∑ β : F, χ⁻¹ β * s β,?_⟩
  unfold twisted
  simp_rw [hrow,mul_add,Finset.sum_add_distrib,←Finset.sum_mul,
    MulChar.sum_eq_zero_of_ne_one hi,zero_mul,zero_add,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro β _
  ring

theorem nondivisible_unit {K : Type*} [Field K] [CharP K 2]
    (ρ : R →+* K) (h2 : (2:R) ≠ 0) {u : R} (hu : ρ u ≠ 0) {a b : Nat}
    (h : a < b) : ¬ (2:R)^b ∣ (2:R)^a*u := by
  rintro ⟨v,hv⟩
  have he : b = a+(b-a) := by omega
  rw [he,pow_add,mul_assoc] at hv
  have hh : u = (2:R)^(b-a) * v := mul_left_cancel₀ (pow_ne_zero _ h2) hv
  have hm := congrArg ρ hh
  have hz : ρ (2:R) = 0 := by
    rw [map_ofNat]
    exact CharP.cast_eq_zero K 2
  simp only [map_mul, map_pow, hz, zero_pow (by omega : b-a ≠ 0), zero_mul] at hm
  exact hu hm

theorem decisive_obstruction {K : Type*} [Field K] [CharP K 2]
    (ρ : R →+* K) (h2 : (2:R) ≠ 0)
    (m : Nat) (hm : 4 ≤ m) (χ : MulChar F R) (hχ : χ ≠ 1)
    (ψ : AddChar F R) (h : F → Bool)
    {g y z : R}
    (hg : gaussSum χ⁻¹ ψ = (2:R)^(m/2) * g)
    (hs : signal χ h = ((-2:R)*y)*((-2:R)*z))
    (hgr : ρ g ≠ 0) (hyr : ρ y ≠ 0) (hzr : ρ z ≠ 0) :
    ¬ BentAt m ψ h := by
  intro hb
  have hd := bent_twisted_divisible m χ hχ ψ h hb
  rw [twisted_eq χ hχ ψ h,hg,hs] at hd
  have he : (2:R)^(m/2)*g*((-2*y)*(-2*z)) = (2:R)^(m/2+2)*(g*y*z) := by
    rw [pow_add]
    ring
  rw [he] at hd
  exact nondivisible_unit ρ h2 (by simp [hgr,hyr,hzr]) (by omega) hd

end RingObstruction


/-- The norm-one modulus has no smaller positive Frobenius period. -/
theorem norm_one_period (m j : Nat) (hj : j < 2*m) :
    ((2:ℤ)^m+1) ∣ ((2:ℤ)^j-1) ↔ j = 0 := by
  constructor
  · intro hd
    by_contra hn
    have hp : 1 < (2:ℤ)^j := by
      simpa using (pow_lt_pow_right₀ (a := (2:ℤ)) (m := 0) (by norm_num) (Nat.pos_of_ne_zero hn))
    by_cases hsmall : j ≤ m
    · have he : (2:ℤ)^j ≤ (2:ℤ)^m :=
        pow_le_pow_right₀ (by norm_num) hsmall
      have hle := Int.le_of_dvd (by omega : 0 < (2:ℤ)^j-1) hd
      omega
    · have ht : j - m < m := by omega
      have he : (2:ℤ)^(j-m) < (2:ℤ)^m := pow_lt_pow_right₀ (by norm_num) ht
      have hpow : (2:ℤ)^j = (2:ℤ)^m * 2^(j-m) := by
        conv_lhs => rw [show j = m+(j-m) by omega, pow_add]
      have hf : ((2:ℤ)^m+1) ∣ ((2:ℤ)^(j-m)+1) := by
        convert dvd_sub (dvd_mul_right ((2:ℤ)^m+1) ((2:ℤ)^(j-m))) hd using 1
        rw [hpow]
        ring
      have hle := Int.le_of_dvd (by positivity : 0 < (2:ℤ)^(j-m)+1) hf
      omega
  · rintro rfl
    simp

section TraceResidues

variable {K : Type*} [Field K]

/-- A field power-sum calculation for the norm-one trace. The period
    calculation in the manuscript singles out Frobenius index zero. -/
theorem norm_one_residue {Y : Type*} [Fintype Y]
    (y : Y → K) (hy : ∀ u, y u ≠ 0) (a : K) (L : Nat) (hL : 0 < L)
    (i l : ℤ)
    (hp : ∀ j < L, (∑ u, y u ^ (i - l * (2:ℤ)^j)) =
      if j = 0 then 1 else 0) :
    (∑ u, y u ^ i * ∑ j ∈ Finset.range L,
        a ^ (2^j) * y u ^ (-(l*(2:ℤ)^j))) = a := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ j ∈ Finset.range L, a^(2^j) * ∑ u, y u ^ (i - l * (2:ℤ)^j) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u hu
      rw [sub_eq_add_neg, zpow_add₀ (hy u)]
      ring
    _ = a := by
      rw [Finset.sum_eq_single 0]
      · rw [hp 0 hL]
        simp
      · intro j hj hne
        rw [hp j (Finset.mem_range.mp hj), ite_eq_right hne, mul_zero]
      · simp [hL]

/-- The two trace terms from the degree-two subfield. -/
theorem subfield_residue {Z : Type*} [Fintype Z]
    (z : Z → K) (b : K) (i : Nat)
    (h₃ : (∑ u, z u ^ (3*i)) = 1)
    (h₂ : (∑ u, z u ^ (2*i)) = 0) :
    (∑ u, z u ^ i * (b*z u ^ (2*i) + b^2*z u ^ i)) = b := by
  calc
    _ = ∑ u, (b*z u ^ (3*i) + b^2*z u ^ (2*i)) := by
      apply Finset.sum_congr rfl
      intro u hu
      simp only [show 3*i = i + (i+i) by omega, show 2*i = i+i by omega, pow_add]
      ring
    _ = b := by
      simp [Finset.sum_add_distrib, ← Finset.mul_sum, h₃, h₂]

variable {R : Type*} [CommRing R]

def bit (b : Bool) : R := if b then 1 else 0

def normalized {Y : Type*} [Fintype Y] (w : Y → R) (f : Y → Bool) : R :=
  ∑ u, w u * bit (f u)

theorem sign_factor {Y : Type*} [Fintype Y] (w : Y → R) (f : Y → Bool)
    (hw : ∑ u, w u = 0) :
    (∑ u, w u * sign (f u)) = (-2:R) * normalized w f := by
  have hsign (b : Bool) : (sign b : R) = 1+(-2)*bit b := by
    cases b <;> simp [sign, bit]
    ring
  simp_rw [hsign, mul_add, mul_one, Finset.sum_add_distrib, hw, zero_add, normalized,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u hu
  ring

theorem normalized_reduction {Y : Type*} [Fintype Y] (ρ : R →+* K)
    (w : Y → R) (f : Y → Bool) (w' c : Y → K)
    (hw : ∀ u, ρ (w u) = w' u) (hc : ∀ u, bit (f u) = c u) :
    ρ (normalized w f) = ∑ u, w' u * c u := by
  have hbit (b : Bool) : ρ (bit b) = bit b := by cases b <;> simp [bit]
  simp_rw [normalized, map_sum, map_mul, hw, hbit, hc]


theorem sign_xor (b c : Bool) : (sign (b.xor c) : R) = sign b * sign c := by
  cases b <;> cases c <;> simp [sign]

theorem signal_product {F Y Z : Type*} [Field F] [Fintype F]
    [Fintype Y] [Fintype Z] (χ : MulChar F R) (h : F → Bool)
    (y : Y → F) (z : Z → F) (f : Y → Bool) (g : Z → Bool)
    (e : Y × Z ≃ {x : F // x ≠ 0})
    (he : ∀ u v, (e (u,v)).val = y u * z v)
    (hh : ∀ u v, h (y u * z v) = (f u).xor (g v)) :
    signal χ h = (∑ u, χ (y u) * sign (f u)) * (∑ v, χ (z v) * sign (g v)) := by
  classical
  let t (x : F) := χ x * sign (h x)
  have ht : t 0 = 0 := by simp [t]
  calc
    signal χ h = ∑ x : F, t x := rfl
    _ = ∑ x : F with x ≠ 0, t x := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro x hx
      by_cases hh : x = 0 <;> simp [hh, ht]
    _ = ∑ x : {x : F // x ≠ 0}, t x := by
      apply Finset.sum_subtype
      simp
    _ = ∑ p : Y × Z, t (e p).val := (e.sum_comp fun x => t x.val).symm
    _ = _ := by
      rw [Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [he, show t (y u * z v) = χ (y u * z v) * sign (h (y u * z v)) by rfl,
        hh, sign_xor, map_mul]
      ring

end TraceResidues

/-- Obstruction for every m ≥ 4 once the subgroup decomposition, ordinary
    cyclic orthogonality, trace expansions, and the standard Gauss valuation
    are instantiated. The two normalized residues are computed in this proof. -/
theorem hyperbent_obstruction {F R : Type*} [Field F] [Fintype F] [CharP F 2]
    [CommRing R] [IsDomain R] (ρ : R →+* F) (h2 : (2:R) ≠ 0)
    {Y Z : Type*} [Fintype Y] [Fintype Z]
    (m i l : Nat) (hm : 4 ≤ m) (χ : MulChar F R) (hχ : χ ≠ 1)
    (ψ : AddChar F R) (h : F → Bool)
    (y : Y → F) (z : Z → F) (f : Y → Bool) (g : Z → Bool)
    (e : Y × Z ≃ {x : F // x ≠ 0})
    (he : ∀ u v, (e (u,v)).val = y u * z v)
    (hh : ∀ u v, h (y u * z v) = (f u).xor (g v))
    (hy : ∀ u, y u ≠ 0) (a b : F) (ha : a ≠ 0) (hb : b ≠ 0)
    (wY : ∀ u, ρ (χ (y u)) = y u ^ (i : ℤ))
    (wZ : ∀ v, ρ (χ (z v)) = z v ^ i)
    (sumY : ∑ u, χ (y u) = 0) (sumZ : ∑ v, χ (z v) = 0)
    (traceY : ∀ u, (bit (f u) : F) = ∑ j ∈ Finset.range (2*m),
      a ^ (2^j) * y u ^ (-((l:ℤ)*(2:ℤ)^j)))
    (traceZ : ∀ v, (bit (g v) : F) = b*z v ^ (2*i) + b^2*z v ^ i)
    (hpY : ∀ j < 2*m, (∑ u, y u ^ ((i:ℤ) - (l:ℤ) * (2:ℤ)^j)) =
      if j=0 then 1 else 0)
    (hpZ₃ : (∑ v, z v ^ (3*i)) = 1) (hpZ₂ : (∑ v, z v ^ (2*i)) = 0)
    {uG : R} (hG : gaussSum χ⁻¹ ψ = (2:R)^(m/2) * uG)
    (hGr : ρ uG ≠ 0) :
    ¬ BentAt m ψ h := by
  refine decisive_obstruction ρ h2 m hm χ hχ ψ h
    (y := normalized (fun u => χ (y u)) f)
    (z := normalized (fun v => χ (z v)) g) hG ?_ hGr ?_ ?_
  · rw [signal_product χ h y z f g e he hh,
      sign_factor _ _ sumY, sign_factor _ _ sumZ]
  · rw [normalized_reduction ρ _ _ _ _ wY traceY,
      norm_one_residue y hy a (2*m) (by omega) i l hpY]
    exact ha
  · rw [normalized_reduction ρ _ _ _ _ wZ traceZ,
      subfield_residue z b i hpZ₃ hpZ₂]
    exact hb


/-- The domain used above is the full Witt ring. The finite-ring argument in
    the manuscript uses the separate nonvanishing test modulo `2^(m+1)`. -/
theorem witt_two_nonzero (F : Type*) [Field F] [CharP F 2] :
    (2 : WittVector 2 F) ≠ 0 := by
  intro h
  have hp := WittVector.coeff_p_pow 2 F 1
  have he : (Nat.cast 2 : WittVector 2 F) = 2 := by norm_num
  rw [pow_one, he, h, WittVector.zero_coeff] at hp
  exact zero_ne_one hp

noncomputable def liftedChar {F : Type*} [Field F] (i : Nat) (hi : i ≠ 0) :
    MulChar F (WittVector 2 F) where
  toMonoidHom := (WittVector.teichmuller 2).comp
    { toFun := fun x => x^i
      map_one' := one_pow i
      map_mul' := fun x y => mul_pow x y i }
  map_nonunit' := by
    intro x hx
    have hz : x = 0 := by simpa [isUnit_iff_ne_zero] using hx
    subst x
    simp [zero_pow hi]

theorem liftedChar_reduction {F : Type*} [Field F] (i : Nat) (hi : i ≠ 0)
    (x : F) :
    WittVector.constantCoeff (liftedChar i hi x) = x ^ i := by
  change ((WittVector.teichmuller 2) (x ^ i)).coeff 0 = _
  exact WittVector.teichmuller_coeff_zero 2 _


/-- The all-m obstruction with its actual full-ring character and reduction.
    The field geometry and Gauss valuation are the remaining written bridges. -/
theorem witt_hyperbent_obstruction {F : Type*} [Field F] [Fintype F] [CharP F 2]
    {Y Z : Type*} [Fintype Y] [Fintype Z]
    (m i l : Nat) (hm : 4 ≤ m) (hi : i ≠ 0)
    (hχ : liftedChar (F := F) i hi ≠ 1)
    (ψ : AddChar F (WittVector 2 F)) (h : F → Bool)
    (y : Y → F) (z : Z → F) (f : Y → Bool) (g : Z → Bool)
    (e : Y × Z ≃ {x : F // x ≠ 0})
    (he : ∀ u v, (e (u,v)).val = y u * z v)
    (hh : ∀ u v, h (y u * z v) = (f u).xor (g v))
    (hy : ∀ u, y u ≠ 0) (a b : F) (ha : a ≠ 0) (hb : b ≠ 0)
    (sumY : ∑ u, liftedChar i hi (y u) = 0)
    (sumZ : ∑ v, liftedChar i hi (z v) = 0)
    (traceY : ∀ u, (bit (f u) : F) = ∑ j ∈ Finset.range (2*m),
      a ^ (2^j) * y u ^ (-((l:ℤ)*(2:ℤ)^j)))
    (traceZ : ∀ v, (bit (g v) : F) = b*z v ^ (2*i) + b^2*z v ^ i)
    (hpY : ∀ j < 2*m, (∑ u, y u ^ ((i:ℤ) - (l:ℤ) * (2:ℤ)^j)) =
      if j=0 then 1 else 0)
    (hpZ₃ : (∑ v, z v ^ (3*i)) = 1) (hpZ₂ : (∑ v, z v ^ (2*i)) = 0)
    {uG : WittVector 2 F}
    (hG : gaussSum (liftedChar i hi)⁻¹ ψ = 2^(m/2) * uG)
    (hGr : WittVector.constantCoeff uG ≠ 0) :
    ¬ BentAt m ψ h := by
  refine hyperbent_obstruction WittVector.constantCoeff (witt_two_nonzero F)
    m i l hm (liftedChar i hi) hχ ψ h y z f g e he hh hy a b ha hb
    ?_ (fun v => liftedChar_reduction i hi (z v)) sumY sumZ traceY traceZ hpY hpZ₃ hpZ₂ hG hGr
  intro u
  rw [liftedChar_reduction, zpow_natCast]

#print axioms witt_hyperbent_obstruction

end HyperBent
