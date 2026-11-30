import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Algebra.Group.Action.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Countable

namespace Guran

variable {G L Q : Type*} [Group G] [LinearOrder L] [Group Q] [MulAction G L]

def basic (r : G →* Q) (A : Finset L) : Set G :=
  {g | r g = 1 ∧ ∀ a ∈ A, g • a ≤ a}

theorem basic_mul_mem (orderPreserving : ∀ (g : G), Monotone (fun a : L => g • a))
    (r : G →* Q) (A : Finset L) {g h : G} (hg : g ∈ basic r A) (hh : h ∈ basic r A) :
    g * h ∈ basic r A := by
  refine ⟨by rw [map_mul, hg.1, hh.1, mul_one], ?_⟩
  intro a ha
  rw [mul_smul]
  exact (orderPreserving g (hh.2 a ha)).trans (hg.2 a ha)

theorem right_cover [Countable Q] (r : G →* Q) (onto : Function.Surjective r)
    (transitiveKernel : ∀ a b : L, ∃ k : G, r k = 1 ∧ k • a = b)
    (orderPreserving : ∀ (g : G), Monotone (fun a : L => g • a))
    (c : ℕ → L) (coinitial : ∀ a, ∃ n, c n ≤ a) (o : L) (A : Finset L) :
    ∃ F : Set G, F.Countable ∧ ∀ g : G, ∃ f ∈ F, g * f⁻¹ ∈ basic r A := by
  classical
  let B := insert o A
  have hB : B.Nonempty := Finset.insert_nonempty o A
  let top := B.max' hB
  let bottom := B.min' hB
  have lifts (v : Q) (n : ℕ) : ∃ f : G, r f = v ∧ f • c n = top := by
    obtain ⟨d, hd⟩ := onto v
    obtain ⟨k, hk, hka⟩ := transitiveKernel (d • c n) top
    refine ⟨k * d, ?_, ?_⟩
    · simp only [map_mul, hk, hd, one_mul]
    · simpa only [mul_smul] using hka
  choose f hfq hft using lifts
  let F := Set.range (fun p : Q × ℕ => f p.1 p.2)
  refine ⟨F, Set.countable_range _, ?_⟩
  intro g
  obtain ⟨n, hn⟩ := coinitial (g⁻¹ • bottom)
  let v := r g
  refine ⟨f v n, ⟨(v, n), rfl⟩, ?_⟩
  have hquotient : r (g * (f v n)⁻¹) = 1 := by
    simp only [map_mul, map_inv, hfq v n, v, mul_inv_cancel]
  refine ⟨hquotient, ?_⟩
  intro a ha
  have haB : a ∈ B := Finset.mem_insert_of_mem ha
  have haTop : a ≤ top := Finset.le_max' _ _ haB
  have bottomHa : bottom ≤ a := Finset.min'_le _ _ haB
  have hback : (f v n)⁻¹ • top = c n := by rw [← hft v n, inv_smul_smul]
  calc
    (g * (f v n)⁻¹) • a ≤ (g * (f v n)⁻¹) • top := orderPreserving _ haTop
    _ = g • c n := by rw [mul_smul, hback]
    _ ≤ bottom := by
      have h := orderPreserving g hn
      simpa only [smul_inv_smul] using h
    _ ≤ a := bottomHa

theorem left_cover_fails (orderPreserving : ∀ (g : G), Monotone (fun a : L => g • a))
    (o : L) (transitive : ∀ a : L, ∃ g : G, g • o = a)
    (uncountableCofinality : ∀ S : Set L, S.Countable → ∃ a, ∀ b ∈ S, b < a)
    (F : Set G) (hF : F.Countable) :
    ∃ g : G, ∀ f ∈ F, ¬ ((f⁻¹ * g) • o ≤ o) := by
  obtain ⟨a, ha⟩ := uncountableCofinality ((fun f : G => f • o) '' F) (hF.image _)
  obtain ⟨g, hg⟩ := transitive a
  refine ⟨g, ?_⟩
  intro f hf h
  have horder := orderPreserving f h
  have hle : a ≤ f • o := by
    simpa only [mul_smul, smul_inv_smul, hg] using horder
  exact (not_lt_of_ge hle) (ha (f • o) ⟨f, hf, rfl⟩)


section Topology

open Set

variable {I : Type*} [Nonempty I]
variable {Q' : I → Type*} [∀ i, Group (Q' i)]
variable (r : ∀ i, G →* Q' i)

def localSet (x : G) (i : I) (A : Finset L) : Set G :=
  {y | x⁻¹ * y ∈ basic (r i) A}

def KernelDirected : Prop :=
  ∀ i j, ∃ k, ∀ g : G, r k g = 1 → r i g = 1 ∧ r j g = 1

@[instance_reducible] def BasisTopology (directed : KernelDirected r) : TopologicalSpace G where
  IsOpen s := ∀ x ∈ s, ∃ (i : I) (A : Finset L), localSet r x i A ⊆ s
  isOpen_univ _ _ := ⟨Classical.choice inferInstance, ∅, Set.subset_univ _⟩
  isOpen_inter s t hs ht := by
    classical
    intro x hx
    obtain ⟨i, A, hi⟩ := hs x hx.1
    obtain ⟨j, B, hj⟩ := ht x hx.2
    obtain ⟨k, hk⟩ := directed i j
    refine ⟨k, A ∪ B, fun y hy => ⟨hi ?_, hj ?_⟩⟩
    · exact ⟨(hk _ hy.1).1, fun a ha => hy.2 a (Finset.mem_union_left _ ha)⟩
    · exact ⟨(hk _ hy.1).2, fun a ha => hy.2 a (Finset.mem_union_right _ ha)⟩
  isOpen_sUnion s hs := by
    intro x hx
    obtain ⟨t, ht, hxt⟩ := Set.mem_sUnion.mp hx
    obtain ⟨i, A, hi⟩ := hs t ht x hxt
    exact ⟨i, A, fun y hy => Set.mem_sUnion.mpr ⟨t, ht, hi hy⟩⟩

omit [Nonempty I] in
theorem mem_local_self (x : G) (i : I) (A : Finset L) :
    x ∈ localSet r x i A := by
  simp [localSet, basic]

theorem localSet_open (directed : KernelDirected r)
    (orderPreserving : ∀ (g : G), Monotone (fun a : L => g • a))
    (x : G) (i : I) (A : Finset L) :
    @IsOpen G (BasisTopology (L := L) r directed) (localSet r x i A) := by
  intro y hy
  refine ⟨i, A, fun z hz => ?_⟩
  have h := basic_mul_mem orderPreserving (r i) A hy hz
  simpa only [localSet, Set.mem_ofPred_eq, mul_assoc, mul_inv_cancel_left] using h

omit [Nonempty I] in
lemma conjugate_mem (orderPreserving : ∀ (g : G), Monotone (fun a : L => g • a))
    (h : G) (i : I) (A : Finset L) {g : G}
    (hg : g ∈ basic (r i) (A.image fun a => h • a)) :
    h⁻¹ * g * h ∈ basic (r i) A := by
  classical
  refine ⟨by rw [map_mul, map_mul, map_inv, hg.1, mul_one, inv_mul_cancel], ?_⟩
  intro a ha
  have hle := orderPreserving h⁻¹ (hg.2 (h • a) (Finset.mem_image.mpr ⟨a, ha, rfl⟩))
  simpa only [mul_smul, inv_smul_smul] using hle

theorem continuous_multiplication (directed : KernelDirected r)
    (orderPreserving : ∀ (g : G), Monotone (fun a : L => g • a)) :
    letI : TopologicalSpace G := BasisTopology (L := L) r directed
    Continuous (fun p : G × G => p.1 * p.2) := by
  classical
  let _ : TopologicalSpace G := BasisTopology (L := L) r directed
  rw [continuous_def]
  intro s hs
  apply isOpen_prod_iff.mpr
  intro x y hxy
  obtain ⟨i, A, hi⟩ := hs (x * y) hxy
  let B := A.image (fun a => y • a)
  refine ⟨localSet r x i B, localSet r y i A, localSet_open r directed orderPreserving x i B,
    localSet_open r directed orderPreserving y i A,
    mem_local_self r x i B, mem_local_self r y i A, ?_⟩
  rintro ⟨u,v⟩ huv
  have hu : x⁻¹ * u ∈ basic (r i) B := huv.1
  have hv : y⁻¹ * v ∈ basic (r i) A := huv.2
  apply hi
  have h := basic_mul_mem orderPreserving (r i) A (conjugate_mem r orderPreserving y i A hu) hv
  simpa only [localSet, Set.mem_ofPred_eq, mul_inv_rev, mul_assoc, mul_inv_cancel_left] using h

theorem hausdorff (directed : KernelDirected r)
    (orderPreserving : ∀ (g : G), Monotone (fun a : L => g • a))
    (separates : ∀ x y : G, x ≠ y → ∃ i, r i x ≠ r i y) :
    @T2Space G (BasisTopology (L := L) r directed) := by
  let _ : TopologicalSpace G := BasisTopology (L := L) r directed
  constructor
  intro x y hxy
  obtain ⟨i, hi⟩ := separates x y hxy
  refine ⟨localSet r x i ∅, localSet r y i ∅, localSet_open r directed orderPreserving x i ∅,
    localSet_open r directed orderPreserving y i ∅,
    mem_local_self r x i ∅, mem_local_self r y i ∅, Set.disjoint_left.mpr ?_⟩
  intro z hz₁ hz₂
  have e₁ : r i (x⁻¹ * z) = 1 := hz₁.1
  have e₂ : r i (y⁻¹ * z) = 1 := hz₂.1
  rw [map_mul, map_inv, inv_mul_eq_one] at e₁ e₂
  exact hi (e₁.trans e₂.symm)


theorem topology_right_cover [∀ i, Countable (Q' i)] (directed : KernelDirected r)
    (onto : ∀ i, Function.Surjective (r i))
    (transitiveKernel : ∀ i (a b : L), ∃ k : G, r i k = 1 ∧ k • a = b)
    (orderPreserving : ∀ (g : G), Monotone (fun a : L => g • a))
    (c : ℕ → L) (coinitial : ∀ a, ∃ n, c n ≤ a) (o : L) :
    letI : TopologicalSpace G := BasisTopology (L := L) r directed
    ∀ U : Set G, IsOpen U → 1 ∈ U →
      ∃ F : Set G, F.Countable ∧ ∀ g : G, ∃ f ∈ F, g * f⁻¹ ∈ U := by
  intro U hU hone
  obtain ⟨i, A, hA⟩ := hU 1 hone
  obtain ⟨F, hF, hcover⟩ := right_cover (r i) (onto i) (transitiveKernel i)
    orderPreserving c coinitial o A
  refine ⟨F, hF, fun g => ?_⟩
  obtain ⟨f, hf, hgf⟩ := hcover g
  refine ⟨f, hf, hA ?_⟩
  simpa only [localSet, Set.mem_ofPred_eq, inv_one, one_mul] using hgf

theorem topology_left_cover_fails (directed : KernelDirected r)
    (orderPreserving : ∀ (g : G), Monotone (fun a : L => g • a))
    (o : L) (transitive : ∀ a : L, ∃ g : G, g • o = a)
    (uncountableCofinality : ∀ S : Set L, S.Countable → ∃ a, ∀ b ∈ S, b < a) :
    letI : TopologicalSpace G := BasisTopology (L := L) r directed
    ∃ U : Set G, IsOpen U ∧ 1 ∈ U ∧
      ∀ F : Set G, F.Countable → ∃ g : G, ∀ f ∈ F, f⁻¹ * g ∉ U := by
  let i : I := Classical.choice inferInstance
  refine ⟨localSet r 1 i {o}, localSet_open r directed orderPreserving 1 i {o},
    mem_local_self r 1 i {o}, ?_⟩
  intro F hF
  obtain ⟨g, hg⟩ := left_cover_fails orderPreserving o transitive uncountableCofinality F hF
  refine ⟨g, fun f hf hU => hg f hf ?_⟩
  have hbasic : f⁻¹ * g ∈ basic (r i) {o} := by
    simpa only [localSet, Set.mem_ofPred_eq, inv_one, one_mul] using hU
  exact hbasic.2 o (Finset.mem_singleton_self o)

end Topology

end Guran
