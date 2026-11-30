import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

namespace Niederreiter

open BigOperators

def powers {K : Type*} [Semiring K] (xs : List (K × K)) (m : ℕ) : K :=
  (xs.map (fun x => x.1 * x.2 ^ (m + 1))).sum

theorem shift_powers {K : Type*} [CommRing K] (a : K)
    (xs : List (K × K)) (m : ℕ) :
    powers (xs.map (fun x => (x.1 * (x.2 - a), x.2))) m =
      powers xs (m + 1) - a * powers xs m := by
  induction xs with
  | nil => simp [powers]
  | cons x xs ih =>
    simp only [powers, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    simp only [pow_succ x.2 (m+1)]
    ring

theorem vanish_of_initial_powers {K : Type*} [CommRing K]
    (xs : List (K × K)) (h : ∀ m < xs.length, powers xs m = 0) :
    ∀ m, powers xs m = 0 := by
  have step : ∀ n (ys : List (K × K)), ys.length = n →
      (∀ m < n, powers ys m = 0) → ∀ m, powers ys m = 0 := by
    intro n
    induction n with
    | zero =>
      intro ys hy _ m
      have e := List.length_eq_zero_iff.mp hy
      simp [e, powers]
    | succ n ih =>
      intro ys hlen hz
      cases ys with
      | nil => simp at hlen
      | cons x tail =>
        let adjusted := tail.map (fun y => (y.1 * (y.2 - x.2), y.2))
        have ha : adjusted.length = n := by simpa [adjusted] using hlen
        have hd (m : ℕ) : powers (x :: tail) (m + 1) - x.2 * powers (x :: tail) m =
            powers adjusted m := by
          rw [show powers adjusted m = powers tail (m+1) - x.2 * powers tail m from
            shift_powers x.2 tail m]
          simp only [powers, List.map_cons, List.sum_cons]
          rw [pow_succ x.2 (m+1)]
          ring
        have htail : ∀ m, powers adjusted m = 0 := by
          refine ih adjusted ha (fun m hm => ?_)
          rw [← hd, hz (m+1) (by omega), hz m (by omega)]
          simp
        intro m
        induction m with
        | zero => exact hz 0 (by omega)
        | succ m hm =>
          have h := (hd m).trans (htail m)
          simpa [hm] using h
  exact step xs.length xs rfl h

theorem variance_identity {ι : Type*} [Fintype ι]
    (counts : ι → ℤ) (target : ℤ)
    (total : ∑ i, counts i = (Fintype.card ι : ℤ) * target) :
    (∑ i, (counts i - target)^2) =
      (∑ i, counts i^2) - (Fintype.card ι : ℤ) * target^2 := by
  calc
    (∑ i, (counts i - target)^2) =
        ∑ i, (counts i^2 - counts i * (2 * target) + target^2) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = (∑ i, counts i^2) - (Fintype.card ι : ℤ) * target^2 := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, total]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring

theorem balance_of_zero_variance {ι : Type*} [Fintype ι]
    (counts : ι → ℤ) (target : ℤ)
    (zero : ∑ i, (counts i - target)^2 = 0) :
    ∀ i, counts i = target := by
  intro i
  classical
  have hnonneg : ∀ j ∈ (Finset.univ : Finset ι), 0 ≤ (counts j - target)^2 :=
    fun j _ => sq_nonneg _
  have hi := Finset.single_le_sum hnonneg (Finset.mem_univ i)
  rw [zero] at hi
  nlinarith [sq_nonneg (counts i - target)]

noncomputable def fingerprint {F : Type*} [Field F] [Fintype F] (counts : F → ℕ) :
    Polynomial F :=
  ∏ t, (Polynomial.X - Polynomial.C t)^counts t

theorem fingerprint_multiplicity {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (counts : F → ℕ) (t : F) :
    (fingerprint counts).roots.count t = counts t := by
  unfold fingerprint
  rw [Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun a _ =>
    pow_ne_zero _ (Polynomial.X_sub_C_ne_zero a))]
  simp only [Polynomial.roots_pow, Polynomial.roots_X_sub_C, Multiset.count_bind]
  change (∑ a, Multiset.count t (counts a • ({a} : Multiset F))) = counts t
  simp [Multiset.count_nsmul, Multiset.count_singleton, mul_ite]

theorem prod_all_linear_factors {F : Type*} [Field F] [Fintype F] :
    (∏ t : F, (Polynomial.X - Polynomial.C t)) =
      (Polynomial.X ^ Fintype.card F - Polynomial.X : Polynomial F) := by
  classical
  let x : Polynomial F := Polynomial.X ^ Fintype.card F - Polynomial.X
  have hm : x.Monic := by
    apply Polynomial.monic_X_pow_sub
    rw [Polynomial.degree_X]
    exact_mod_cast (Fintype.one_lt_card (α := F))
  have hs : x.Splits := by
    rw [Polynomial.splits_iff_card_roots]
    change _ = (Polynomial.X ^ Fintype.card F - Polynomial.X : Polynomial F).natDegree
    rw [Polynomial.natDegree_X_pow_sub_X Fintype.one_lt_card]
    change (Polynomial.X ^ Fintype.card F - Polynomial.X : Polynomial F).roots.card = _
    rw [FiniteField.roots_X_pow_card_sub_X F]
    exact Finset.card_univ
  have h := hs.eq_prod_roots_of_monic hm
  change (Polynomial.X ^ Fintype.card F - Polynomial.X : Polynomial F) = _ at h
  rw [show x.roots = Finset.univ.val from FiniteField.roots_X_pow_card_sub_X F] at h
  exact h.symm

theorem uniform_fingerprint {F : Type*} [Field F] [Fintype F] (p e : ℕ)
    [ExpChar F p] :
    fingerprint (F := F) (fun _ => p^e) =
      (Polynomial.X ^ (Fintype.card F * p^e) - Polynomial.X ^ (p^e) : Polynomial F) := by
  simp only [fingerprint, Finset.prod_pow, prod_all_linear_factors]
  rw [sub_pow_expChar_pow, ← pow_mul]

theorem fingerprint_eq_iff {F : Type*} [Field F] [Fintype F]
    (counts : F → ℕ) (target : ℕ) :
    fingerprint counts = fingerprint (fun _ => target) ↔
      ∀ t, counts t = target := by
  classical
  refine ⟨fun h t => ?_, fun h => ?_⟩
  · simpa only [fingerprint_multiplicity] using
      congrArg (fun p : Polynomial F => p.roots.count t) h
  · have hfun : counts = fun _ => target := funext h
    rw [hfun]

/-- The finite extension test once the cited geometric trace representation is supplied. -/
theorem prefixes_decide_balance {K : Type*} [Field K] [CharZero K]
    {F : ℕ → Type*} [∀ m, Field (F m)] [∀ m, Fintype (F m)]
    (counts : (m : ℕ) → F m → ℕ) (target : ℕ → ℕ)
    (terms : List (K × K)) (B : ℕ) (bound : terms.length ≤ B)
    (total : ∀ m, ∑ i, (counts m i : ℤ) =
      (Fintype.card (F m) : ℤ) * (target m : ℤ))
    (trace : ∀ m, (((∑ i, (counts m i : ℤ)^2) -
      (Fintype.card (F m) : ℤ) * (target m : ℤ)^2 : ℤ) : K) = powers terms m) :
    (∀ m < B, fingerprint (counts m) = fingerprint (fun _ => target m)) ↔
      ∀ m i, counts m i = target m := by
  constructor
  · intro check
    have hp : ∀ m < terms.length, powers terms m = 0 := by
      intro m hm
      have h := (fingerprint_eq_iff (counts m) (target m)).mp (check m (by omega))
      rw [← trace m, ← variance_identity (fun i => (counts m i : ℤ)) (target m) (total m)]
      simp [h]
    intro m i
    have hvar : ∑ i, ((counts m i : ℤ) - (target m : ℤ))^2 = 0 := by
      apply Int.cast_injective (α := K)
      rw [Int.cast_zero, variance_identity _ _ (total m), trace m]
      exact vanish_of_initial_powers terms hp m
    exact_mod_cast balance_of_zero_variance (fun i => (counts m i : ℤ)) (target m) hvar i
  · intro h m _
    exact (fingerprint_eq_iff (counts m) (target m)).mpr (h m)

noncomputable def fibreCount {X F : Type*} [Fintype X] [DecidableEq F]
    (f : X → F) (t : F) : ℕ := Fintype.card {x : X // f x = t}

theorem charpoly_split {X F : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype X] [DecidableEq X] (f : X → F) (M P Q : Matrix X X F)
    (transform : M = P * Matrix.diagonal f * Q) (inverse : Q * P = 1) :
    M.charpoly = fingerprint (fibreCount f) := by
  rw [transform, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, inverse, Matrix.one_mul,
    Matrix.charpoly_diagonal]
  rw [← Fintype.prod_fiberwise' f (fun t => Polynomial.X - Polynomial.C t)]
  simp [fingerprint, fibreCount]

/-- Finite tests on the split multiplication matrices, given the cited trace identity. -/
theorem prefixes_decide_matrix {K : Type*} [Field K] [CharZero K]
    {X F : ℕ → Type*} [∀ m, Field (F m)] [∀ m, Fintype (F m)]
    [∀ m, DecidableEq (F m)] [∀ m, Fintype (X m)] [∀ m, DecidableEq (X m)]
    (f : (m : ℕ) → X m → F m) (target : ℕ → ℕ)
    (M P Q : (m : ℕ) → Matrix (X m) (X m) (F m))
    (transform : ∀ m, M m = P m * Matrix.diagonal (f m) * Q m)
    (inverse : ∀ m, Q m * P m = 1)
    (terms : List (K × K)) (B : ℕ) (bound : terms.length ≤ B)
    (total : ∀ m, ∑ i, (fibreCount (f m) i : ℤ) =
      (Fintype.card (F m) : ℤ) * (target m : ℤ))
    (trace : ∀ m, (((∑ i, (fibreCount (f m) i : ℤ)^2) -
      (Fintype.card (F m) : ℤ) * (target m : ℤ)^2 : ℤ) : K) = powers terms m) :
    (∀ m < B, (M m).charpoly = fingerprint (fun _ => target m)) ↔
      ∀ m i, fibreCount (f m) i = target m := by
  simp_rw [fun m => charpoly_split (f m) (M m) (P m) (Q m) (transform m) (inverse m)]
  exact prefixes_decide_balance _ target terms B bound total trace

/-- The actual characteristic-polynomial target for (d+1) input coordinates. -/
theorem bounded_determinant_tests {K : Type*} [Field K] [CharZero K]
    {F : ℕ → Type*} [∀ m, Field (F m)] [∀ m, Fintype (F m)]
    [∀ m, DecidableEq (F m)]
    (p d : ℕ) [∀ m, ExpChar (F m) p]
    (r : ℕ → ℕ) (cardinality : ∀ m, Fintype.card (F m) = p^(r m))
    (f : (m : ℕ) → (Fin (d+1) → F m) → F m)
    (M P Q : (m : ℕ) → Matrix (Fin (d+1) → F m) (Fin (d+1) → F m) (F m))
    (transform : ∀ m, M m = P m * Matrix.diagonal (f m) * Q m)
    (inverse : ∀ m, Q m * P m = 1)
    (terms : List (K × K)) (B : ℕ) (bound : terms.length ≤ B)
    (trace : ∀ m, (((∑ i, (fibreCount (f m) i : ℤ)^2) -
      ((Fintype.card (F m) : ℕ)^(2*d+1) : ℤ) : ℤ) : K) = powers terms m) :
    let q := fun m => Fintype.card (F m)
    (∀ m < B, (M m).charpoly =
      Polynomial.X ^ (q m ^ (d+1)) - Polynomial.X ^ (q m ^ d)) ↔
      ∀ m i, fibreCount (f m) i = q m ^ d := by
  let q := fun m => Fintype.card (F m)
  have total (m : ℕ) : ∑ i, (fibreCount (f m) i : ℤ) =
      (q m : ℤ) * ((q m ^ d : ℕ) : ℤ) := by
    have h := Fintype.card_congr (Equiv.sigmaFiberEquiv (f m))
    rw [Fintype.card_sigma, Fintype.card_fun, Fintype.card_fin, pow_succ'] at h
    exact_mod_cast h
  have tr (m : ℕ) : (((∑ i, (fibreCount (f m) i : ℤ)^2) -
      (q m : ℤ) * ((q m ^ d : ℕ) : ℤ)^2 : ℤ) : K) = powers terms m := by
    have h (v : ℤ) : v * (v^d)^2 = v^(2*d+1) := by
      rw [← pow_mul, ← pow_succ']
      congr 1
      omega
    simpa only [Nat.cast_pow, h] using trace m
  have target (m : ℕ) : fingerprint (F := F m) (fun _ => q m ^ d) =
      Polynomial.X ^ (q m ^ (d+1)) - Polynomial.X ^ (q m ^ d) := by
    have h : q m ^ d = p ^ (r m * d) := by rw [show q m = p^(r m) from cardinality m, pow_mul]
    rw [h, uniform_fingerprint, ← h, ← pow_succ']
  have criterion := prefixes_decide_matrix f (fun m => q m ^ d) M P Q transform inverse
    terms B bound total tr
  constructor
  · intro hm
    apply criterion.mp
    intro m hm'
    exact (hm m hm').trans (target m).symm
  · intro hall m hm
    exact (criterion.mpr hall m hm).trans (target m)

/-- Two recovered Frobenius powers give exact balance over any finite field. -/
theorem balance_of_companion {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (p e : ℕ) [ExpChar F p] (f g a b : F × F → F)
    (first : ∀ x, a (f x, g x) = x.1 ^ (p^e))
    (second : ∀ x, b (f x, g x) = x.2 ^ (p^e))
    (t : F) : Fintype.card {x : F × F // f x = t} = Fintype.card F := by
  classical
  let pairMap (x : F × F) := (f x, g x)
  have hinj : Function.Injective pairMap := by
    intro x y h
    apply Prod.ext
    · apply (iterateFrobenius F p e).injective
      exact (first x).symm.trans ((congrArg a h).trans (first y))
    · apply (iterateFrobenius F p e).injective
      exact (second x).symm.trans ((congrArg b h).trans (second y))
  have hsurj := Finite.surjective_of_injective hinj
  let coordinate (x : {x : F × F // f x = t}) := g x.1
  have he : Function.Bijective coordinate := by
    constructor
    · intro x y h
      apply Subtype.ext
      apply hinj
      exact Prod.ext (x.2.trans y.2.symm) h
    · intro u
      obtain ⟨x, hx⟩ := hsurj (t,u)
      exact ⟨⟨x, congrArg Prod.fst hx⟩, congrArg Prod.snd hx⟩
  exact Fintype.card_congr (Equiv.ofBijective coordinate he)

end Niederreiter
