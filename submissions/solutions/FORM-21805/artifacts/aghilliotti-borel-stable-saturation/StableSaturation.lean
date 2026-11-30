import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Topology.Algebra.Group.Quotient

namespace StableSaturation

open Set Function MeasureTheory
open scoped Pointwise

section Classes
variable {X : Type*} [TopologicalSpace X]
variable (E : Setoid X)

/-- An equivalence class has a stable witness if it contains a relative
open neighborhood of that witness. -/
def locallyStable (x : X) : Prop :=
  ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, E.r x y

def saturated : Set X := { x | ∃ y, locallyStable E y ∧ E.r x y }

theorem exists_dense_representative {D : Set X} (hD : Dense D)
    {x : X} (hx : x ∈ saturated E) :
    ∃ d : { y : X // y ∈ D ∧ locallyStable E y }, E.r x d.val := by
  obtain ⟨y, ⟨U, hU, hyU, hy⟩, hxy⟩ := hx
  obtain ⟨d, hdD, hdU⟩ := hD.exists_mem_open hU ⟨y, hyU⟩
  have hd := hy d hdU
  exact ⟨⟨d, hdD, ⟨U, hU, hdU, fun z hz => E.trans (E.symm hd) (hy z hz)⟩⟩,
    E.trans hxy hd⟩

variable [SecondCountableTopology X] [MeasurableSpace X]

/-- If all individual equivalence classes are Borel, then saturation of
the stable locus is Borel and equality on the naturals classifies it. -/
theorem classify_saturation
    (hclass : ∀ d : X, MeasurableSet {x : X | E.r x d}) :
    MeasurableSet (saturated E) ∧
    ∃ code : X → ℕ, Measurable code ∧
      ∀ x ∈ saturated E, ∀ y ∈ saturated E, code x = code y ↔ E.r x y := by
  classical
  obtain ⟨D, hDcount, hDdense⟩ := TopologicalSpace.exists_countable_dense (α := X)
  let D₀ := { y : X // y ∈ D ∧ locallyStable E y }
  let : Countable D := hDcount
  have hInjective : Injective (fun d : D₀ => (⟨d.val, d.property.1⟩ : D)) :=
    fun _ _ h => Subtype.ext (congrArg (fun z : D => z.val) h)
  let : Countable D₀ := hInjective.countable
  let e₀ : Setoid D₀ := E.comap Subtype.val
  let Q := Quotient e₀
  let : Countable Q := (show Surjective (Quotient.mk e₀) from Quotient.mk_surjective).countable
  let : MeasurableSpace (Option Q) := ⊤
  have hrepr (x : X) : x ∈ saturated E ↔ ∃ d : D₀, E.r x d.val := by
    constructor
    · exact exists_dense_representative E hDdense
    · rintro ⟨d, hxd⟩
      exact ⟨d.val, d.property.2, hxd⟩
  have hsat : MeasurableSet (saturated E) := by
    have eq : saturated E = ⋃ d : D₀, {x : X | E.r x d.val} := by
      ext x
      simp [hrepr x]
    rw [eq]
    exact MeasurableSet.iUnion fun d => hclass d.val
  let reduce : X → Option Q := fun x =>
    if hx : ∃ d : D₀, E.r x d.val then some (Quotient.mk e₀ hx.choose) else none
  have hnone : reduce ⁻¹' {none} = (saturated E)ᶜ := by
    ext x
    change reduce x = none ↔ x ∉ saturated E
    rw [hrepr]
    by_cases hx : ∃ d : D₀, E.r x d.val <;> simp [reduce, hx]
  have hsome (d : D₀) :
      reduce ⁻¹' {some (Quotient.mk e₀ d)} = {x : X | E.r x d.val} := by
    ext x
    change reduce x = some (Quotient.mk e₀ d) ↔ E.r x d.val
    by_cases hx : ∃ d : D₀, E.r x d.val
    · rw [show reduce x = some (Quotient.mk e₀ hx.choose) by simp [reduce, hx]]
      rw [Option.some.injEq, Quotient.eq]
      constructor
      · intro h
        exact E.trans hx.choose_spec h
      · intro h
        exact E.trans (E.symm hx.choose_spec) h
    · simp only [reduce, dite_eq_right hx, reduceCtorEq, false_iff]
      exact fun h => hx ⟨d, h⟩
  have hmeas : Measurable reduce := by
    apply measurable_to_countable'
    intro v
    cases v with
    | none => rw [hnone]; exact hsat.compl
    | some a =>
      obtain ⟨d, rfl⟩ := Quotient.mk_surjective a
      rw [hsome]
      exact hclass d.val
  obtain ⟨encode, hencode⟩ := Countable.exists_injective_nat (Option Q)
  have hencodeM : Measurable encode := by
    intro s hs
    trivial
  refine ⟨hsat, encode ∘ reduce, hencodeM.comp hmeas, ?_⟩
  intro x hx y hy
  have hx' := (hrepr x).mp hx
  have hy' := (hrepr y).mp hy
  change encode (reduce x) = encode (reduce y) ↔ _
  rw [hencode.eq_iff,
      show reduce x = some (Quotient.mk e₀ hx'.choose) by simp [reduce, hx'],
      show reduce y = some (Quotient.mk e₀ hy'.choose) by simp [reduce, hy'],
      Option.some.injEq, Quotient.eq]
  constructor
  · intro h
    exact E.trans hx'.choose_spec (E.trans h (E.symm hy'.choose_spec))
  · intro h
    exact E.trans (E.symm hx'.choose_spec) (E.trans h hy'.choose_spec)

end Classes

section Action
variable {G Y X : Type*} [Group G] [TopologicalSpace G]
variable [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
variable [MulAction G Y] [ContinuousSMul G Y]

/-- Lusin--Souslin for the continuous injective orbit parametrization.
For a Polish group and a closed stabilizer, Polishness is the standard
topological quotient theorem. -/
theorem orbit_borel (y : Y) [PolishSpace (G ⧸ MulAction.stabilizer G y)] :
    MeasurableSet (MulAction.orbit G y) := by
  let f := MulAction.ofQuotientStabilizer G y
  have hcont : Continuous f := by
    apply (QuotientGroup.isQuotientMap_mk (MulAction.stabilizer G y)).continuous_iff.mpr
    exact continuous_id.smul continuous_const
  have hset : range f = MulAction.orbit G y := by
    ext z
    constructor
    · rintro ⟨g, rfl⟩
      exact MulAction.ofQuotientStabilizer_mem_orbit G y g
    · rintro ⟨g, rfl⟩
      exact ⟨QuotientGroup.mk g, rfl⟩
  rw [← hset]
  exact measurableSet_range_of_continuous_injective hcont
    (MulAction.injective_ofQuotientStabilizer G y)

variable [TopologicalSpace X] [SecondCountableTopology X]
variable [MeasurableSpace X] [BorelSpace X]

/-- An ambient action can classify a Borel saturation in a finer domain
even though that domain is not invariant under the ambient action. -/
theorem ambient_classification (ι : X → Y) (hi : Continuous ι)
    (hQ : ∀ y : Y, PolishSpace (G ⧸ MulAction.stabilizer G y)) :
    let E := (MulAction.orbitRel G Y).comap ι
    MeasurableSet (saturated E) ∧
      ∃ code : X → ℕ, Measurable code ∧
        ∀ x ∈ saturated E, ∀ y ∈ saturated E,
          code x = code y ↔ ∃ g : G, g • ι y = ι x := by
  apply classify_saturation
  intro d
  let := hQ (ι d)
  exact hi.measurable (orbit_borel (G:=G) (ι d))

end Action
end StableSaturation
