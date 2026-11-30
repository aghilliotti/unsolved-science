import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.RingTheory.TwoSidedIdeal.Kernel
import Mathlib.RingTheory.TwoSidedIdeal.Operations

universe u

namespace SkewRingEmbedding

inductive JoinPolynomial | quadratic | cubic

def JoinPolynomial.eval (p : JoinPolynomial) {R : Type*} [Ring R] (x y : R) : R :=
  match p with
  | .quadratic => x + y - x * y
  | .cubic => x + y + y * x - x * y * x - y * x * y

lemma JoinPolynomial.map (p : JoinPolynomial) {R Q : Type*} [Ring R] [Ring Q]
    (f : R →+* Q) (x y : R) : f (p.eval x y) = p.eval (f x) (f y) := by
  cases p <;> simp [eval]

abbrev MeetRing (S : Type u) [Semigroup S] := MonoidAlgebra ℤ (WithOne S)

noncomputable def generator {S : Type u} [Semigroup S] (x : S) : MeetRing S :=
  MonoidAlgebra.of ℤ (WithOne S) (x : WithOne S)

lemma generator_mul {S : Type u} [Semigroup S] (x y : S) :
    generator (x * y) = generator x * generator y :=
  (MonoidAlgebra.of ℤ (WithOne S)).map_mul (x : WithOne S) (y : WithOne S)

noncomputable def residual {S : Type u} [Semigroup S] (p : JoinPolynomial)
    (join : S → S → S) (x y : S) : MeetRing S :=
  p.eval (generator x) (generator y) - generator (join x y)

noncomputable def relationIdeal {S : Type u} [Semigroup S] (p : JoinPolynomial)
    (join : S → S → S) : TwoSidedIdeal (MeetRing S) :=
  TwoSidedIdeal.span (Set.range fun pair : S × S => residual p join pair.1 pair.2)

lemma residual_mem {S : Type u} [Semigroup S] (p : JoinPolynomial)
    (join : S → S → S) (x y : S) : residual p join x y ∈ relationIdeal p join :=
  TwoSidedIdeal.subset_span ⟨(x, y), rfl⟩

noncomputable def contexts {S : Type u} [Semigroup S] (p : JoinPolynomial)
    (join : S → S → S) : Set (MeetRing S) :=
  {z | ∃ (a b : WithOne S) (x y : S),
      z = MonoidAlgebra.of ℤ (WithOne S) a * residual p join x y *
        MonoidAlgebra.of ℤ (WithOne S) b}

/-- The ideal in the criterion can be computed by integer column operations on the
    basis contexts. An additive subgroup in an abelian group is closed under `ℤ`-multiples. -/
lemma relationIdeal_integerSpan {S : Type u} [Semigroup S] (p : JoinPolynomial)
    (join : S → S → S) (z : MeetRing S) :
    z ∈ relationIdeal p join ↔ z ∈ AddSubgroup.closure (contexts p join) := by
  classical
  let of := MonoidAlgebra.of ℤ (WithOne S)
  let K := AddSubgroup.closure (contexts p join)
  have left_basis (a : WithOne S) {x : MeetRing S} (hx : x ∈ K) : of a * x ∈ K := by
    induction hx using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨b, c, d, e, rfl⟩ := hx
      apply AddSubgroup.subset_closure
      refine ⟨a * b, c, d, e, ?_⟩
      change of a * (of b * residual p join d e * of c) =
        of (a * b) * residual p join d e * of c
      rw [map_mul]
      simp only [mul_assoc]
    | zero => simp
    | add x y _ _ hx hy => simpa [mul_add] using K.add_mem hx hy
    | neg x _ hx => simpa using K.neg_mem hx
  have right_basis (a : WithOne S) {x : MeetRing S} (hx : x ∈ K) : x * of a ∈ K := by
    induction hx using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨b, c, d, e, rfl⟩ := hx
      apply AddSubgroup.subset_closure
      exact ⟨b, c * a, d, e, by simp [of, mul_assoc]⟩
    | zero => simp
    | add x y _ _ hx hy => simpa [add_mul] using K.add_mem hx hy
    | neg x _ hx => simpa using K.neg_mem hx
  have left_all {a x : MeetRing S} (hx : x ∈ K) : a * x ∈ K := by
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => simpa [add_mul] using K.add_mem ha hb
    | single a r =>
      rw [MonoidAlgebra.single_eq_algebraMap_mul_of, mul_assoc, ← Algebra.smul_def]
      exact K.zsmul_mem (left_basis a hx) r
  have right_all {a x : MeetRing S} (hx : x ∈ K) : x * a ∈ K := by
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => simpa [mul_add] using K.add_mem ha hb
    | single a r =>
      rw [MonoidAlgebra.single_eq_algebraMap_mul_of, ← mul_assoc,
        ← Algebra.commutes r x, mul_assoc, ← Algebra.smul_def]
      exact K.zsmul_mem (right_basis a hx) r
  let I : TwoSidedIdeal (MeetRing S) :=
    TwoSidedIdeal.mk' K (K.zero_mem) (fun hx hy => K.add_mem hx hy)
      (fun hx => K.neg_mem hx) left_all right_all
  have eq_mem (x : MeetRing S) : x ∈ I ↔ x ∈ K := by simp [I]
  have hle : relationIdeal p join ≤ I := by
    apply TwoSidedIdeal.span_le.mpr
    rintro _ ⟨⟨a,b⟩, rfl⟩
    apply (eq_mem _).2
    apply AddSubgroup.subset_closure
    refine ⟨1, 1, a, b, ?_⟩
    change residual p join a b = of 1 * residual p join a b * of 1
    rw [map_one, one_mul, mul_one]
  refine ⟨fun h => (eq_mem z).1 (hle h), fun h => ?_⟩
  change z ∈ K at h
  induction h using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨a, b, x, y, rfl⟩ := hx
    exact (relationIdeal p join).mul_mem_right _ _
      ((relationIdeal p join).mul_mem_left _ _ (residual_mem p join x y))
  | zero => exact (relationIdeal p join).zero_mem
  | add x y _ _ hx hy => exact (relationIdeal p join).add_mem hx hy
  | neg x _ hx => exact (relationIdeal p join).neg_mem hx

def HasEmbedding {S : Type u} [Semigroup S] (p : JoinPolynomial)
    (join : S → S → S) : Prop :=
  ∃ (R : Type u) (_ : Ring R) (f : S → R),
    Function.Injective f ∧ (∀ x y, f (x * y) = f x * f y) ∧
      (∀ x y, f (join x y) = p.eval (f x) (f y))

/-- The exact ring-embedding criterion for each join polynomial. If `x * x = x`,
    the image consists of idempotents by multiplicativity. -/
theorem ringEmbedding_iff {S : Type u} [Semigroup S] (p : JoinPolynomial)
    (join : S → S → S) : HasEmbedding p join ↔
    ∀ x y : S, x ≠ y → generator x - generator y ∉ relationIdeal p join := by
  classical
  constructor
  · rintro ⟨R, iR, f, hf, hm, hj⟩ x y hxy hd
    let monoidHom : WithOne S →* R :=
      { toFun := WithOne.recOneCoe 1 f
        map_one' := rfl
        map_mul' := fun a b => a.cases_on (by simp) (fun a =>
          b.cases_on (by simp) (hm a)) }
    let lift := (MonoidAlgebra.lift ℤ R (WithOne S) monoidHom).toRingHom
    have eval_gen (a : S) : lift (generator a) = f a := by
      change MonoidAlgebra.lift ℤ R (WithOne S) monoidHom
        (MonoidAlgebra.of ℤ (WithOne S) (a : WithOne S)) = _
      rw [MonoidAlgebra.lift_of]
      rfl
    have hker : relationIdeal p join ≤ TwoSidedIdeal.ker lift := by
      apply TwoSidedIdeal.span_le.mpr
      rintro _ ⟨⟨a,b⟩, rfl⟩
      change residual p join a b ∈ TwoSidedIdeal.ker lift
      rw [TwoSidedIdeal.mem_ker]
      simp only [residual, map_sub, p.map, eval_gen, hj, sub_self]
    have killed := (TwoSidedIdeal.mem_ker lift).mp (hker hd)
    rw [map_sub, eval_gen, eval_gen, sub_eq_zero] at killed
    exact hxy (hf killed)
  · intro h
    let I := relationIdeal p join
    let q := I.ringCon.mk'
    refine ⟨I.ringCon.Quotient, inferInstance, q ∘ generator, ?_, ?_, ?_⟩
    · intro a b hab
      by_contra hne
      apply h a b hne
      exact (I.rel_iff _ _).mp (Quotient.eq'.1 hab)
    · intro a b
      simp only [Function.comp_apply, generator_mul, map_mul]
    · intro a b
      simp only [Function.comp_apply]
      rw [← p.map q]
      apply Quotient.sound'
      apply (I.rel_iff _ _).mpr
      rw [← neg_sub]
      exact I.neg_mem (residual_mem p join a b)

/-- A necessary and sufficient condition expressed entirely by integer spans of the tables. -/
theorem ringEmbedding_iff_integerSpan {S : Type u} [Semigroup S] (p : JoinPolynomial)
    (join : S → S → S) : HasEmbedding p join ↔
    ∀ x y : S, x ≠ y → generator x - generator y ∉ AddSubgroup.closure (contexts p join) := by
  simp only [ringEmbedding_iff, relationIdeal_integerSpan]

/-- The source embedding condition, specifying both allowed join choices and ring idempotents. -/
theorem embedsInRingIdempotents_iff {S : Type u} [Semigroup S]
    (idem : ∀ x : S, x * x = x) (join : S → S → S) :
    (∃ (p : JoinPolynomial) (R : Type u) (_ : Ring R) (f : S → R),
      Function.Injective f ∧ (∀ x : S, f x * f x = f x) ∧
      (∀ x y, f (x * y) = f x * f y) ∧
      (∀ x y, f (join x y) = p.eval (f x) (f y))) ↔
    ∃ p : JoinPolynomial, ∀ x y : S, x ≠ y →
      generator x - generator y ∉ AddSubgroup.closure (contexts p join) := by
  constructor
  · rintro ⟨p, R, iR, f, hf, _, hm, hj⟩
    exact ⟨p, (ringEmbedding_iff_integerSpan p join).1 ⟨R, iR, f, hf, hm, hj⟩⟩
  · rintro ⟨p, h⟩
    obtain ⟨R, iR, f, hf, hm, hj⟩ := (ringEmbedding_iff_integerSpan p join).2 h
    exact ⟨p, R, iR, f, hf, fun x => by rw [← hm, idem], hm, hj⟩

end SkewRingEmbedding
