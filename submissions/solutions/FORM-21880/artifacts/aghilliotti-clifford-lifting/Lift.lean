import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Tactic.NoncommRing
import Mathlib.Data.List.Induction
import Mathlib.Data.List.Pairwise
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Algebra.Algebra.Operations

namespace CliffordLift

open Polynomial

noncomputable section

variable {A : Type*} [Ring A]

def lin (a : A) : A[X] := X - C a

def primal : List (A × A) → A[X]
  | [] => 1
  | (a, _) :: rest => lin a * primal rest

/-- The dual coefficient in the product, in coordinates b ↦ bε.
Multiplication on the right through ε twists the primal factor. -/
def variation (σ : A →+* A) : List (A × A) → A[X]
  | [] => 0
  | (a, b) :: rest => lin a * variation σ rest + C b * (primal rest).map σ

theorem map_lin (σ : A →+* A) (a : A) :
    (lin a).map σ = lin (σ a) := by
  simp [lin]

theorem primal_snoc (xs : List (A × A)) (a b : A) :
    primal (xs ++ [(a,b)]) = primal xs * lin a := by
  induction xs with
  | nil => simp [primal]
  | cons x xs ih =>
    obtain ⟨u,v⟩ := x
    simp [primal, ih, mul_assoc]

theorem variation_snoc (σ : A →+* A) (xs : List (A × A)) (a b : A) :
    variation σ (xs ++ [(a,b)]) =
      variation σ xs * lin (σ a) + primal xs * C b := by
  induction xs with
  | nil => simp [variation, primal]
  | cons x xs ih =>
    obtain ⟨u,v⟩ := x
    simp only [List.cons_append, variation, primal, ih, primal_snoc,
      Polynomial.map_mul, map_lin]
    noncomm_ring

/-- Right evaluation of a right multiple of its evaluation factor vanishes. -/
theorem eval_right_lin (P : A[X]) (a : A) : (P * lin a).eval a = 0 := by
  rw [lin, mul_sub, eval_sub, eval_mul_X, eval_mul_C_of_commute (Commute.refl a), sub_self]

theorem eval_left_lin (P : A[X]) (a c : A) :
    (lin a * P).eval c = P.eval c * c - a * P.eval c := by
  rw [lin, sub_mul, eval_sub, X_mul, eval_mul_X, eval_C_mul]

def sylvesterProduct (c : A) : List (A × A) → A → A
  | [], b => b
  | (a, _) :: rest, b => sylvesterProduct c rest b * c - a * sylvesterProduct c rest b

theorem eval_primal_mul_C (xs : List (A × A)) (b c : A) :
    (primal xs * C b).eval c = sylvesterProduct c xs b := by
  induction xs with
  | nil => simp [primal, sylvesterProduct]
  | cons x xs ih =>
    obtain ⟨a,v⟩ := x
    simp only [primal, mul_assoc, eval_left_lin, ih, sylvesterProduct]

theorem eval_variation_snoc (σ : A →+* A) (xs : List (A × A)) (a b : A) :
    (variation σ (xs ++ [(a,b)])).eval (σ a) = sylvesterProduct (σ a) xs b := by
  rw [variation_snoc, eval_add, eval_right_lin, zero_add, eval_primal_mul_C]

theorem step (σ : A →+* A) (xs : List (A × A)) (a b : A) (P : A[X]) :
    variation σ (xs ++ [(a,b)]) = P ↔
      P - primal xs * C b = variation σ xs * lin (σ a) := by
  rw [variation_snoc]
  exact eq_comm.trans sub_eq_iff_eq_add.symm

/-- The last factor imposes a dimension-A Sylvester-product constraint. -/
theorem necessary_last (σ : A →+* A) (xs : List (A × A)) (a b : A) (P : A[X])
    (h : variation σ (xs ++ [(a,b)]) = P) :
    sylvesterProduct (σ a) xs b = P.eval (σ a) := by
  rw [← eval_variation_snoc σ xs a, h]


theorem right_division (P : A[X]) (a : A) :
    ∃! Q : A[X], P = Q * lin a + C (P.eval a) := by
  have existsQ : ∃ Q : A[X], P = Q * lin a + C (P.eval a) := by
    induction P using Polynomial.induction_on with
    | C b => exact ⟨0, by simp⟩
    | add p q hp hq =>
      obtain ⟨s, hs⟩ := hp
      obtain ⟨t, ht⟩ := hq
      refine ⟨s+t, ?_⟩
      rw [eval_add, C_add, add_mul]
      nth_rw 1 [hs]
      nth_rw 1 [ht]
      abel
    | monomial n b ih =>
      obtain ⟨Q, hQ⟩ := ih
      let p : A[X] := C b * X^n
      change p = Q * lin a + C (p.eval a) at hQ
      rw [pow_succ, ← mul_assoc]
      change ∃ Q' : A[X], p * X = Q' * lin a + C ((p * X).eval a)
      refine ⟨Q*X + C (p.eval a), ?_⟩
      rw [eval_mul_X, C_mul]
      nth_rw 1 [hQ]
      rw [add_mul, mul_assoc, ← X_mul (p := lin a)]
      unfold lin
      noncomm_ring
  obtain ⟨Q, hQ⟩ := existsQ
  refine ⟨Q, hQ, fun R hR => ?_⟩
  have hm : (lin a).Monic := monic_X_sub_C a
  have hh : R * lin a = Q * lin a := add_right_cancel (hR.symm.trans hQ)
  have hz : (R-Q) * lin a = 0 := by rw [sub_mul, hh, sub_self]
  exact sub_eq_zero.mp (hm.mul_left_eq_zero_iff.mp hz)

noncomputable def rightQuotient (P : A[X]) (a : A) : A[X] :=
  (right_division P a).exists.choose

theorem rightQuotient_spec (P : A[X]) (a : A) :
    P = rightQuotient P a * lin a + C (P.eval a) :=
  (right_division P a).exists.choose_spec

theorem right_lin_iff (P Q : A[X]) (a : A) :
    P = Q * lin a ↔ P.eval a = 0 ∧ rightQuotient P a = Q := by
  constructor
  · intro h
    have h0 : P.eval a = 0 := by rw [h, eval_right_lin]
    refine ⟨h0, ?_⟩
    obtain ⟨R,hR,huniq⟩ := right_division P a
    refine (huniq _ (rightQuotient_spec P a)).trans (huniq _ ?_).symm
    simpa [h0] using h
  · rintro ⟨h0, hQ⟩
    simpa [h0, hQ] using rightQuotient_spec P a

/-- Complete recursive test for a prescribed final dual correction. Both
compatibility checks remain necessary when the Sylvester product is singular. -/
theorem lift_step_iff (σ : A →+* A) (xs : List (A × A)) (a b : A) (P : A[X]) :
    variation σ (xs ++ [(a,b)]) = P ↔
      sylvesterProduct (σ a) xs b = P.eval (σ a) ∧
        rightQuotient (P - primal xs * C b) (σ a) = variation σ xs := by
  rw [step, right_lin_iff, eval_sub, eval_primal_mul_C, sub_eq_zero]
  exact and_congr_left fun _ => eq_comm


def primalRoots : List A → A[X]
  | [] => 1
  | a :: rest => lin a * primalRoots rest

theorem primal_project (xs : List (A × A)) :
    primal xs = primalRoots (xs.map Prod.fst) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨a,b⟩ := x
    simp [primal, primalRoots, ih]

theorem primalRoots_monic (as : List A) : (primalRoots as).Monic := by
  induction as with
  | nil => simp [primalRoots]
  | cons a as ih => exact (monic_X_sub_C a).mul ih

theorem degree_primalRoots [Nontrivial A] (as : List A) :
    (primalRoots as).degree = (as.length : WithBot ℕ) := by
  induction as with
  | nil => simp [primalRoots]
  | cons a as ih =>
    change (lin a * primalRoots as).degree = _
    rw [(primalRoots_monic as).degree_mul, show (lin a).degree = 1 from degree_X_sub_C a, ih]
    calc
      1 + (as.length : WithBot ℕ) = (as.length : WithBot ℕ) + 1 := add_comm _ _
      _ = _ := (WithBot.coe_add as.length 1).symm

def sylvesterRoots (c : A) : List A → A → A
  | [], b => b
  | a :: rest, b => sylvesterRoots c rest b * c - a * sylvesterRoots c rest b

theorem sylvesterRoots_zero (c : A) (as : List A) :
    sylvesterRoots c as 0 = 0 := by
  induction as with
  | nil => rfl
  | cons x xs ih => simp [sylvesterRoots, ih]

theorem sylvester_project (c : A) (xs : List (A × A)) (b : A) :
    sylvesterProduct c xs b = sylvesterRoots c (xs.map Prod.fst) b := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨a,v⟩ := x
    simp [sylvesterProduct, sylvesterRoots, ih]

theorem sylvester_bijective (c : A) (as : List A)
    (h : ∀ a ∈ as, Function.Bijective (fun b : A => b*c-a*b)) :
    Function.Bijective (sylvesterRoots c as) := by
  induction as with
  | nil => exact Function.bijective_id
  | cons a as ih => exact (h a (by simp)).comp (ih (fun a ha => h a (by simp [ha])))

set_option maxHeartbeats 600000 in
/-- Pairwise bijective Sylvester operators suffice for every dual
polynomial to have exactly one ordered lift of the prescribed roots. -/
theorem unique_lift [Nontrivial A] (σ : A →+* A) (roots : List A)
    (h : roots.Pairwise (fun a c => Function.Bijective (fun b : A => b * σ c - a * b)))
    (B : A[X]) (hB : B.degree < (roots.length : WithBot ℕ)) :
    ∃! xs : List (A × A), xs.map Prod.fst = roots ∧ variation σ xs = B := by
  induction roots using List.reverseRecOn generalizing B with
  | nil =>
    have hB0 : B = 0 := by
      ext k
      exact (degree_lt_iff_coeff_zero B 0).mp hB k (Nat.zero_le k)
    refine ⟨[], ⟨rfl, hB0.symm⟩, ?_⟩
    intro x hx
    exact List.map_eq_nil_iff.mp hx.1
  | append_singleton as a ih =>
    let c := σ a
    let P := primalRoots as
    have hpair := List.pairwise_append.mp h
    have hbij : Function.Bijective (sylvesterRoots c as) :=
      sylvester_bijective c as (fun z hz => hpair.2.2 z hz a (by simp))
    obtain ⟨b,hb⟩ := hbij.2 (B.eval c)
    let R := B - P * C b
    let Q := rightQuotient R c
    have hR : R.eval c = 0 := by
      let z := as.map (fun x : A => (x, (0:A)))
      have hz : z.map Prod.fst = as := by simp [z, List.map_map, Function.comp_def]
      change (B - P * C b).eval c = 0
      rw [show P = primal z by rw [primal_project, hz], eval_sub, eval_primal_mul_C,
        sylvester_project, hz, hb, sub_self]
    have hQ : R = Q * lin c := (right_lin_iff R Q c).2 ⟨hR, rfl⟩
    have hPC : (P * C b).degree ≤ (as.length : WithBot ℕ) := calc
      _ ≤ P.degree + (C b).degree := degree_mul_le _ _
      _ ≤ P.degree + 0 := add_le_add_right (degree_C_le (a := b)) _
      _ = _ := by
        change (primalRoots as).degree + 0 = _
        rw [add_zero, degree_primalRoots]
    have hCast : (↑(as.length + 1) : WithBot ℕ) = (as.length : WithBot ℕ) + 1 :=
      WithBot.coe_add as.length 1
    have hB' : B.degree < (as.length : WithBot ℕ) + 1 := by
      rw [← hCast]
      simpa using hB
    have hLength : (as.length : WithBot ℕ) < (as.length : WithBot ℕ) + 1 := by
      rw [← hCast]
      exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_self _)
    have hRdegree : R.degree < (as.length : WithBot ℕ) + 1 :=
      (degree_sub_le B (P * C b)).trans_lt (max_lt hB' (hPC.trans_lt hLength))
    have hQdegree : Q.degree < (as.length : WithBot ℕ) := by
      have hlin : (lin c).Monic := monic_X_sub_C c
      rw [hQ, hlin.degree_mul, show (lin c).degree = 1 from degree_X_sub_C c] at hRdegree
      exact (WithBot.add_lt_add_iff_right (show (1 : WithBot ℕ) ≠ ⊥ by simp)).mp hRdegree
    obtain ⟨xs, ⟨hxs, hv⟩, huniq⟩ := ih hpair.1 Q hQdegree
    have hxsP : primal xs = P := by rw [primal_project, hxs]
    refine ⟨xs ++ [(a,b)], ⟨by simp [hxs], ?_⟩, ?_⟩
    · apply (step σ xs a b B).2
      simpa [hv, hxsP, R, Q] using hQ
    · intro ys hys
      obtain ⟨zs, last, rfl, hzs, hlast⟩ := List.map_eq_append_iff.mp hys.1
      obtain ⟨ab, rfl, hab⟩ := List.map_eq_singleton_iff.mp hlast
      obtain ⟨a',b'⟩ := ab
      change a' = a at hab
      subst a'
      have hb' := necessary_last σ zs a b' B hys.2
      rw [sylvester_project, hzs] at hb'
      have heq : b' = b := hbij.1 (hb'.trans hb.symm)
      subst b'
      have hstep := (lift_step_iff σ zs a b B).mp hys.2
      have hzsP : primal zs = P := by rw [primal_project, hzs]
      have hzsv : variation σ zs = Q := by simpa [R, Q, hzsP] using hstep.2.symm
      rw [huniq zs ⟨hzs, hzsv⟩]


/-- Exact reversed-order recursion. At each step the proposed last
correction has to satisfy both its remainder and its prefix constraint. -/
def compatibleReversed (σ : A →+* A) : List A → A[X] → Prop
  | [], P => P = 0
  | a :: rest, P => ∃ b : A,
      sylvesterRoots (σ a) rest.reverse b = P.eval (σ a) ∧
        compatibleReversed σ rest
          (rightQuotient (P - primalRoots rest.reverse * C b) (σ a))

theorem compatible_iff (σ : A →+* A) (roots : List A) (P : A[X]) :
    compatibleReversed σ roots P ↔
      ∃ xs : List (A × A), xs.map Prod.fst = roots.reverse ∧ variation σ xs = P := by
  induction roots generalizing P with
  | nil =>
    constructor
    · intro h
      exact ⟨[], rfl, h.symm⟩
    · rintro ⟨xs,hxs,hv⟩
      have hempty : xs = [] := List.map_eq_nil_iff.mp hxs
      subst xs
      exact hv.symm
  | cons a rest ih =>
    constructor
    · rintro ⟨b,hb,hrest⟩
      obtain ⟨xs,hxs,hv⟩ := (ih _).mp hrest
      refine ⟨xs ++ [(a,b)], by simp [hxs], (lift_step_iff σ xs a b P).mpr ?_⟩
      exact ⟨by simpa [sylvester_project,hxs] using hb,
        by simpa [primal_project,hxs] using hv.symm⟩
    · rintro ⟨ys,hys,hv⟩
      rw [List.reverse_cons] at hys
      obtain ⟨xs,last,rfl,hxs,hlast⟩ := List.map_eq_append_iff.mp hys
      obtain ⟨ab,rfl,hab⟩ := List.map_eq_singleton_iff.mp hlast
      obtain ⟨a',b⟩ := ab
      change a' = a at hab
      subst a'
      obtain ⟨h1,h2⟩ := (lift_step_iff σ xs a b P).mp hv
      refine ⟨b, by simpa [sylvester_project,hxs] using h1, (ih _).mpr ⟨xs,hxs,?_⟩⟩
      simpa [primal_project,hxs] using h2.symm

section FiniteDimensional

theorem sylvester_pair_bijective (K : Type*) [Field K] [Algebra K A]
    [FiniteDimensional K A] (a c : A)
    (h : Function.Surjective (fun b : A => b*c-a*b)) :
    Function.Bijective (fun b : A => b*c-a*b) := by
  let F := LinearMap.mulRight K c - LinearMap.mulLeft K a
  exact ⟨(LinearMap.injective_iff_surjective (f:=F)).mpr h, h⟩

theorem sylvester_factors (K : Type*) [Field K] [Algebra K A]
    [FiniteDimensional K A] (c : A) (as : List A)
    (h : Function.Surjective (sylvesterRoots c as)) :
    ∀ a ∈ as, Function.Bijective (fun b : A => b*c-a*b) := by
  induction as with
  | nil => simp
  | cons a as ih =>
    have haS : Function.Surjective (fun b : A => b*c-a*b) := by
      intro x
      obtain ⟨b,hb⟩ := h x
      exact ⟨sylvesterRoots c as b,hb⟩
    have ha := sylvester_pair_bijective (K:=K) a c haS
    have hs : Function.Surjective (sylvesterRoots c as) := by
      intro x
      obtain ⟨b,hb⟩ := h (x*c-a*x)
      exact ⟨b,ha.1 hb⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact ha
    · exact ih hs z hz

theorem right_lin_cancel (c : A) {P Q : A[X]} (h : P * lin c = Q * lin c) :
    P = Q := by
  have hm : (lin c).Monic := monic_X_sub_C c
  have hz : (P-Q) * lin c = 0 := by rw [sub_mul, h, sub_self]
  exact sub_eq_zero.mp (hm.mul_left_eq_zero_iff.mp hz)

set_option maxHeartbeats 700000 in
/-- Universal unique factor lifting is equivalent to bijectivity of
all of the pairwise twisted Sylvester operators. -/
theorem universal_lift_iff (K : Type*) [Field K] [Algebra K A] [FiniteDimensional K A]
    [Nontrivial A] (σ : A →+* A) (roots : List A) :
    (∀ B : A[X], B.degree < (roots.length : WithBot ℕ) →
      ∃! xs : List (A × A), xs.map Prod.fst = roots ∧ variation σ xs = B) ↔
      roots.Pairwise (fun a c => Function.Bijective (fun b : A => b * σ c - a * b)) := by
  refine ⟨?_, fun h B hB => unique_lift σ roots h B hB⟩
  induction roots using List.reverseRecOn with
  | nil => simp
  | append_singleton as a ih =>
    intro hall
    let c := σ a
    have hCast : (↑(as.length + 1) : WithBot ℕ) = (as.length : WithBot ℕ) + 1 :=
      WithBot.coe_add as.length 1
    have hlen : ((as ++ [a]).length : WithBot ℕ) = as.length + 1 := by simp
    have hpos : (0 : WithBot ℕ) < ((as ++ [a]).length : WithBot ℕ) := by
      rw [hlen, ← hCast]
      change (↑(0 : ℕ) : WithBot ℕ) < ↑(as.length + 1)
      exact WithBot.coe_lt_coe.mpr (Nat.zero_lt_succ _)
    have hs : Function.Surjective (sylvesterRoots c as) := by
      intro z
      obtain ⟨ys, ⟨hy0,hy1⟩, -⟩ := hall (C z) ((degree_C_le (a:=z)).trans_lt hpos)
      obtain ⟨ls,last,rfl,hls,hlast⟩ := List.map_eq_append_iff.mp hy0
      obtain ⟨ab,rfl,hab⟩ := List.map_eq_singleton_iff.mp hlast
      obtain ⟨a',b⟩ := ab
      change a' = a at hab
      subst a'
      refine ⟨b, ?_⟩
      have hlast := necessary_last σ ls a b (C z) hy1
      simpa [sylvester_project, hls] using hlast
    have hpair := sylvester_factors (K:=K) c as hs
    have hbij := sylvester_bijective c as hpair
    have hprefix : ∀ B : A[X], B.degree < (as.length : WithBot ℕ) →
        ∃! xs : List (A × A), xs.map Prod.fst = as ∧ variation σ xs = B := by
      intro B hB
      let T := B * lin c
      have ht : T.degree < ((as ++ [a]).length : WithBot ℕ) := by
        have hm : (lin c).Monic := monic_X_sub_C c
        rw [show T = B * lin c by rfl, hm.degree_mul,
          show (lin c).degree = 1 from degree_X_sub_C c, hlen]
        exact (WithBot.add_lt_add_iff_right (show (1 : WithBot ℕ) ≠ ⊥ by simp)).mpr hB
      obtain ⟨ys, ⟨hy0,hy1⟩, hyU⟩ := hall T ht
      obtain ⟨ls,last,rfl,hls,hlast⟩ := List.map_eq_append_iff.mp hy0
      obtain ⟨ab,rfl,hab⟩ := List.map_eq_singleton_iff.mp hlast
      obtain ⟨a',b⟩ := ab
      change a' = a at hab
      subst a'
      have hb := necessary_last σ ls a b T hy1
      rw [sylvester_project, hls, show T = B * lin c by rfl, eval_right_lin] at hb
      have hb0 := hbij.1 (hb.trans (sylvesterRoots_zero c as).symm)
      subst b
      have hlv : variation σ ls = B := by
        apply right_lin_cancel c
        simpa [variation_snoc, T, c] using hy1
      refine ⟨ls, ⟨hls,hlv⟩, fun zs hzs => List.append_cancel_right (bs := [(a, 0)]) ?_⟩
      apply hyU
      exact ⟨by simp [hzs.1], by simp [variation_snoc, T, c, hzs.2]⟩
    apply List.pairwise_append.mpr
    refine ⟨ih hprefix, by simp, ?_⟩
    intro z hz x hx
    have hx' : x = a := List.mem_singleton.mp hx
    subst x
    exact hpair z hz

end FiniteDimensional

end
end CliffordLift
