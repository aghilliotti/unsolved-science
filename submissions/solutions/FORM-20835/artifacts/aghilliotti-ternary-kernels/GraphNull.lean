import Mathlib.Analysis.MeanInequalities
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic

open BigOperators
open scoped Matrix
noncomputable section
namespace GraphNull

variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]

inductive Coord (V C : Type*)
  | t | negT | x (v : V) | y (v : V) | s (c : C) | a (c : C) | b (c : C)
  deriving DecidableEq, Fintype

inductive Eqn (V C : Type*)
  | anchor | complement (v : V) | clause (c : C) | lo (c : C) | hi (c : C)
  deriving DecidableEq, Fintype

def members (f : C → Fin 3 → V) : Eqn V C → Finset (Coord V C)
  | .anchor => {.t, .negT}
  | .complement v => {.x v, .y v, .negT}
  | .clause c => {.x (f c 0), .x (f c 1), .x (f c 2), .s c, .negT}
  | .lo c => {.s c, .a c, .t}
  | .hi c => {.s c, .b c, .negT}

def system (f : C → Fin 3 → V) (z : Coord V C → ℝ) : Prop :=
  z .t + z .negT = 0 ∧
  (∀ v, z (.x v) + z (.y v) + z .negT = 0) ∧
  (∀ c, z (.x (f c 0)) + z (.x (f c 1)) + z (.x (f c 2)) + z (.s c) + z .negT = 0) ∧
  (∀ c, z (.s c) + z (.a c) + z .t = 0) ∧
  (∀ c, z (.s c) + z (.b c) + z .negT = 0)

def ternary {I : Type*} (z : I → ℝ) : Prop :=
  ∀ i, z i = -1 ∨ z i = 0 ∨ z i = 1

def sat (f : C → Fin 3 → V) : Prop :=
  ∃ x : V → ℝ, (∀ v, x v = 0 ∨ x v = 1) ∧
    ∀ c, x (f c 0) + x (f c 1) + x (f c 2) = 1

def lift (f : C → Fin 3 → V) (t : ℝ) (x : V → ℝ) : Coord V C → ℝ
  | .t => t
  | .negT => -t
  | .x v => x v
  | .y v => t - x v
  | .s c => t - (x (f c 0) + x (f c 1) + x (f c 2))
  | .a c => -t - (t - (x (f c 0) + x (f c 1) + x (f c 2)))
  | .b c => t - (t - (x (f c 0) + x (f c 1) + x (f c 2)))

theorem lift_system (f : C → Fin 3 → V) (t : ℝ) (x : V → ℝ) :
    system f (lift f t x) := by
  unfold system
  refine ⟨by simp [lift], ?_, ?_, ?_, ?_⟩ <;> intro <;> simp only [lift] <;> ring

theorem system_lift {f : C → Fin 3 → V} {z : Coord V C → ℝ} (hz : system f z) :
    lift f (z .t) (fun v => z (.x v)) = z := by
  obtain ⟨ht,hy,hs,ha,hb⟩ := hz
  funext i
  cases i with
  | t => rfl
  | negT => simp only [lift]; linarith
  | x _ => rfl
  | y v => simp only [lift]; linarith [hy v]
  | s c => simp only [lift]; linarith [hs c]
  | a c => simp only [lift]; linarith [hs c, ha c]
  | b c => simp only [lift]; linarith [hs c, hb c]

theorem sat_of_anchor_one {f : C → Fin 3 → V} {z : Coord V C → ℝ}
    (h : system f z) (hz : ternary z) (ht : z .t = 1) : sat f := by
  obtain ⟨h0,hy,hs,ha,hb⟩ := h
  refine ⟨fun v => z (.x v), ?_, ?_⟩
  · intro v
    rcases hz (.x v) with hx | hx | hx
    · rcases hz (.y v) with h | h | h <;> linarith [hy v]
    · exact Or.inl hx
    · exact Or.inr hx
  · intro c
    have hs0 : z (.s c) = 0 := by
      have ha' : -1 ≤ z (.a c) := by rcases hz (.a c) with h | h | h <;> linarith
      have hb' : z (.b c) ≤ 1 := by rcases hz (.b c) with h | h | h <;> linarith
      apply le_antisymm <;> linarith [ha c, hb c]
    linarith [hs c]

theorem sat_of_ternary_anchor {f : C → Fin 3 → V} {z : Coord V C → ℝ}
    (h : system f z) (hz : ternary z) (ht : z .t ≠ 0) : sat f := by
  rcases hz .t with hneg | hzero | hone
  · have hsys : system f (fun p => -z p) := by
      obtain ⟨ht,hy,hs,ha,hb⟩ := h
      refine ⟨by linarith, fun v => by linarith [hy v], fun c => by linarith [hs c],
        fun c => by linarith [ha c], fun c => by linarith [hb c]⟩
    have hter : ternary (fun p => -z p) := by
      intro p
      rcases hz p with h | h | h <;> simp [h]
    exact sat_of_anchor_one hsys hter (by linarith)
  · exact (ht hzero).elim
  · exact sat_of_anchor_one h hz hone

theorem sat_lift_ternary {f : C → Fin 3 → V} {x : V → ℝ}
    (hx : ∀ v, x v = 0 ∨ x v = 1)
    (hc : ∀ c, x (f c 0) + x (f c 1) + x (f c 2) = 1) :
    ternary (lift f 1 x) := by
  intro p
  cases p with
  | t | negT => norm_num [lift]
  | x v => exact Or.inr (hx v)
  | y v => rcases hx v with h | h <;> norm_num [lift, h]
  | s c | a c | b c => norm_num [lift, hc c]

def coordinate (v : V) : V → ℝ := fun w => if w = v then 1 else 0

theorem coordinate_clause {f : C → Fin 3 → V} (hf : ∀ c, Function.Injective (f c))
    (v : V) (c : C) :
    coordinate v (f c 0) + coordinate v (f c 1) + coordinate v (f c 2) = 0 ∨
    coordinate v (f c 0) + coordinate v (f c 1) + coordinate v (f c 2) = 1 := by
  unfold coordinate
  have h01 : f c 0 ≠ f c 1 := fun hh => by have he := hf c hh; norm_num at he
  have h02 : f c 0 ≠ f c 2 := fun hh => by have he := hf c hh; norm_num at he
  have h12 : f c 1 ≠ f c 2 := fun hh => by have he := hf c hh; norm_num at he
  by_cases h₀ : f c 0 = v <;> by_cases h₁ : f c 1 = v <;> by_cases h₂ : f c 2 = v <;>
    norm_num [h₀, h₁, h₂]
  all_goals first
    | exact h01 (h₀.trans h₁.symm)
    | exact h02 (h₀.trans h₂.symm)
    | exact h12 (h₁.trans h₂.symm)

theorem coordinate_lift_ternary {f : C → Fin 3 → V} (hf : ∀ c, Function.Injective (f c))
    (v : V) : ternary (lift f 0 (coordinate v)) := by
  intro p
  cases p with
  | t | negT => norm_num [lift]
  | x w | y w => by_cases h : w = v <;> norm_num [lift, coordinate, h]
  | s c | a c | b c =>
    rcases coordinate_clause hf v c with h | h <;> norm_num [lift, h]

def witnesses (f : C → Fin 3 → V) : Set (Coord V C → ℝ) :=
  {z | system f z ∧ ternary z}

theorem coordinate_span {f : C → Fin 3 → V} (hf : ∀ c, Function.Injective (f c))
    (x : V → ℝ) : lift f 0 x ∈ Submodule.span ℝ (witnesses f) := by
  have hs (v : V) : x v • lift f 0 (coordinate v) ∈ Submodule.span ℝ (witnesses f) :=
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨lift_system f 0 _, coordinate_lift_ternary hf v⟩)
  have hh : ∑ v, x v • lift f 0 (coordinate v) = lift f 0 x := by
    have hx (w : V) : ∑ v, x v * coordinate v w = x w := by
      simp [coordinate, mul_ite]
    funext p
    cases p <;> simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, lift]
    all_goals try simp
    all_goals
      simp only [mul_neg, mul_add, Finset.sum_neg_distrib, Finset.sum_add_distrib, hx]
  rw [← hh]
  exact Submodule.sum_mem _ fun v _ => hs v

/-- Exact reduction for the unsplit system, with ternary span in the real kernel. -/
theorem ternary_span_iff {f : C → Fin 3 → V} (hf : ∀ c, Function.Injective (f c)) :
    (∀ z, system f z → z ∈ Submodule.span ℝ (witnesses f)) ↔ sat f := by
  constructor
  · intro h
    by_contra hno
    let L : (Coord V C → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj Coord.t
    have hker : Submodule.span ℝ (witnesses f) ≤ LinearMap.ker L := by
      apply Submodule.span_le.mpr
      rintro z ⟨hz,hter⟩
      refine LinearMap.mem_ker.mpr ?_
      change z .t = 0
      by_contra hn
      exact hno (sat_of_ternary_anchor hz hter hn)
    have hbad := LinearMap.mem_ker.mp (hker (h _ (lift_system f 1 (fun _ => 0))))
    change (1:ℝ) = 0 at hbad
    norm_num at hbad
  · rintro ⟨x,hx,hc⟩ z hz
    have hw : lift f 1 x ∈ Submodule.span ℝ (witnesses f) :=
      Submodule.subset_span ⟨lift_system _ _ _, sat_lift_ternary hx hc⟩
    have hdecomp : z = z .t • lift f 1 x +
        lift f 0 (fun v => z (.x v) - z .t * x v) := by
      calc
        _ = lift f (z .t) (fun v => z (.x v)) := (system_lift hz).symm
        _ = _ := by
          funext p
          cases p <;> simp only [lift, Pi.smul_apply, smul_eq_mul, Pi.add_apply] <;> ring
    rw [hdecomp]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ hw) (coordinate_span hf _)

def incidence (f : C → Fin 3 → V) : Matrix (Eqn V C) (Coord V C) ℝ :=
  Matrix.of fun r j => if j ∈ members f r then 1 else 0

theorem incidence_row (f : C → Fin 3 → V) (z : Coord V C → ℝ) (r : Eqn V C) :
    (incidence f *ᵥ z) r = ∑ j ∈ members f r, z j := by
  classical
  simp only [Matrix.mulVec, dotProduct, incidence, Matrix.of_apply, ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter]
  simp

def rowValue (f : C → Fin 3 → V) (z : Coord V C → ℝ) : Eqn V C → ℝ
  | .anchor => z .t + z .negT
  | .complement v => z (.x v) + z (.y v) + z .negT
  | .clause c => z (.x (f c 0)) + z (.x (f c 1)) + z (.x (f c 2)) + z (.s c) + z .negT
  | .lo c => z (.s c) + z (.a c) + z .t
  | .hi c => z (.s c) + z (.b c) + z .negT

theorem incidence_mulVec {f : C → Fin 3 → V} (hf : ∀ c, Function.Injective (f c))
    (z : Coord V C → ℝ) : incidence f *ᵥ z = rowValue f z := by
  funext r
  rw [incidence_row]
  cases r with
  | anchor | complement _ | lo _ | hi _ =>
      simp [members, rowValue, Finset.sum_insert] <;> ring
  | clause c =>
      have h01 : f c 0 ≠ f c 1 := fun hh => by have he := hf c hh; norm_num at he
      have h02 : f c 0 ≠ f c 2 := fun hh => by have he := hf c hh; norm_num at he
      have h12 : f c 1 ≠ f c 2 := fun hh => by have he := hf c hh; norm_num at he
      simp [members, rowValue, Finset.sum_insert, h01, h02, h12] <;> ring

theorem incidence_kernel {f : C → Fin 3 → V} (hf : ∀ c, Function.Injective (f c))
    (z : Coord V C → ℝ) : incidence f *ᵥ z = 0 ↔ system f z := by
  rw [incidence_mulVec hf]
  constructor
  · intro h
    exact ⟨congrFun h .anchor, fun v => congrFun h (.complement v),
      fun c => congrFun h (.clause c), fun c => congrFun h (.lo c), fun c => congrFun h (.hi c)⟩
  · rintro ⟨h₀,hᵥ,h𝓈,hₐ,hᵦ⟩
    funext r
    cases r with
    | anchor => exact h₀
    | complement v => exact hᵥ v
    | clause c => exact h𝓈 c
    | lo c => exact hₐ c
    | hi c => exact hᵦ c

def rhsLift (r : Eqn V C → ℝ) : Coord V C → ℝ
  | .t => 0
  | .negT => r .anchor
  | .x _ => 0
  | .y v => r (.complement v) - r .anchor
  | .s c => r (.clause c) - r .anchor
  | .a c => r (.lo c) - (r (.clause c) - r .anchor)
  | .b c => r (.hi c) - (r (.clause c) - r .anchor) - r .anchor

theorem incidence_surjective {f : C → Fin 3 → V} (hf : ∀ c, Function.Injective (f c)) :
    Function.Surjective (fun z => incidence f *ᵥ z) := by
  intro r
  refine ⟨rhsLift r, ?_⟩
  change incidence f *ᵥ rhsLift r = r
  rw [incidence_mulVec hf]
  funext j
  cases j <;> simp [rowValue, rhsLift] <;> ring

theorem transpose_kernel_zero {f : C → Fin 3 → V} (hf : ∀ c, Function.Injective (f c))
    (r : Eqn V C → ℝ) (hr : (incidence f)ᵀ *ᵥ r = 0) :
    r = 0 := by
  rw [Matrix.mulVec_transpose] at hr
  obtain ⟨z,hz⟩ := incidence_surjective hf r
  have h : r ⬝ᵥ r = 0 := by
    conv_lhs => arg 2; rw [← hz]
    rw [Matrix.dotProduct_mulVec, hr, zero_dotProduct]
  funext i
  have hbound : r i * r i ≤ ∑ j, r j * r j :=
    Finset.single_le_sum (fun j _ => mul_self_nonneg (r j)) (Finset.mem_univ i)
  change r i = 0
  change (∑ j, r j * r j) = 0 at h
  rw [h] at hbound
  nlinarith

def bipartiteGraph (f : C → Fin 3 → V) : SimpleGraph (Eqn V C ⊕ Coord V C) where
  Adj
    | .inl r, .inr j => j ∈ members f r
    | .inr j, .inl r => j ∈ members f r
    | .inl _, .inl _ | .inr _, .inr _ => False
  symm := ⟨by intro i j; cases i <;> cases j <;> simp⟩
  loopless := ⟨by intro i; cases i <;> simp⟩

instance (f : C → Fin 3 → V) : DecidableRel (bipartiteGraph f).Adj := by
  intro i j
  cases i <;> cases j <;> unfold bipartiteGraph <;> dsimp <;> infer_instance

theorem adjacency_blocks (f : C → Fin 3 → V) :
    (bipartiteGraph f).adjMatrix ℝ = Matrix.fromBlocks 0 (incidence f) (incidence f)ᵀ 0 := by
  ext i j
  rw [SimpleGraph.adjMatrix_apply]
  cases i <;> cases j <;>
    simp [bipartiteGraph, incidence, Matrix.transpose_apply, Function.swap]

def extend (z : Coord V C → ℝ) : Eqn V C ⊕ Coord V C → ℝ :=
  Sum.elim (fun _ => 0) z

theorem adjacency_kernel {f : C → Fin 3 → V} (hf : ∀ c, Function.Injective (f c))
    (q : Eqn V C ⊕ Coord V C → ℝ) :
    (bipartiteGraph f).adjMatrix ℝ *ᵥ q = 0 ↔
      ∃ z, system f z ∧ q = extend z := by
  rw [adjacency_blocks, Matrix.fromBlocks_mulVec]
  simp only [Matrix.zero_mulVec, zero_add, add_zero]
  constructor
  · intro h
    have hleft : incidence f *ᵥ (q ∘ Sum.inr) = 0 := by
      funext i
      exact congrFun h (Sum.inl i)
    have hright : (incidence f)ᵀ *ᵥ (q ∘ Sum.inl) = 0 := by
      funext j
      exact congrFun h (Sum.inr j)
    refine ⟨q ∘ Sum.inr, (incidence_kernel hf _).mp hleft, ?_⟩
    have hz := transpose_kernel_zero hf _ hright
    funext j
    cases j with
    | inl i => exact congrFun hz i
    | inr j => rfl
  · rintro ⟨z,hz,rfl⟩
    funext i
    cases i with
    | inl j => exact congrFun ((incidence_kernel hf _).mpr hz) j
    | inr j =>
      change ((incidence f)ᵀ *ᵥ (0 : Eqn V C → ℝ)) j = 0
      simp

def restrictLinear : (Eqn V C ⊕ Coord V C → ℝ) →ₗ[ℝ] (Coord V C → ℝ) where
  toFun q := q ∘ Sum.inr
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def extendLinear : (Coord V C → ℝ) →ₗ[ℝ] (Eqn V C ⊕ Coord V C → ℝ) where
  toFun := extend
  map_add' z w := by funext i; cases i <;> simp [extend]
  map_smul' c z := by funext i; cases i <;> simp [extend]

def graphWitnesses (f : C → Fin 3 → V) : Set (Eqn V C ⊕ Coord V C → ℝ) :=
  {z | (bipartiteGraph f).adjMatrix ℝ *ᵥ z = 0 ∧ ternary z}

/-- The real adjacency kernel is generated by ternary vectors exactly when
the positive exact-one formula is satisfiable. -/
theorem adjacency_ternary_iff {f : C → Fin 3 → V} (hf : ∀ c, Function.Injective (f c)) :
    (∀ q, (bipartiteGraph f).adjMatrix ℝ *ᵥ q = 0 →
      q ∈ Submodule.span ℝ (graphWitnesses f)) ↔ sat f := by
  rw [← ternary_span_iff hf]
  constructor
  · intro h z hz
    have hproj : Submodule.span ℝ (graphWitnesses f) ≤
        (Submodule.span ℝ (witnesses f)).comap restrictLinear := by
      apply Submodule.span_le.mpr
      rintro q ⟨hq,htern⟩
      apply Submodule.subset_span
      obtain ⟨z,hz,hqz⟩ := (adjacency_kernel hf q).mp hq
      subst q
      exact ⟨hz, fun j => htern (Sum.inr j)⟩
    exact hproj (h (extend z) ((adjacency_kernel hf _).mpr ⟨z,hz,rfl⟩))
  · intro h q hq
    obtain ⟨z,hz,rfl⟩ := (adjacency_kernel hf q).mp hq
    have hext : Submodule.span ℝ (witnesses f) ≤
        (Submodule.span ℝ (graphWitnesses f)).comap extendLinear := by
      apply Submodule.span_le.mpr
      rintro v ⟨hv,htern⟩
      apply Submodule.subset_span
      refine ⟨(adjacency_kernel hf _).mpr ⟨v,hv,rfl⟩, ?_⟩
      intro i
      cases i with
      | inl j => exact Or.inr (Or.inl rfl)
      | inr j => exact htern j
    exact hext (h z hz)

theorem splitRow_equiv (p q r s t : ℝ) :
    (∃ u v w k z h : ℝ, p+q+u=0 ∧ u+v=0 ∧ v+r+w=0 ∧ w+k=0 ∧
      k+s+z=0 ∧ z+h=0 ∧ h+t=0) ↔ p+q+r+s+t=0 := by
  constructor
  · rintro ⟨u,v,w,k,z,h,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩
    linarith
  · intro he
    refine ⟨-(p+q),p+q,-(p+q+r),p+q+r,-(p+q+r+s),p+q+r+s,?_,?_,?_,?_,?_,?_,he⟩ <;> ring

theorem splitRow_ternary {p q r s t : ℝ}
    (hp : p = 0 ∨ p = 1) (hq : q = 0 ∨ q = 1) (hr : r = 0 ∨ r = 1)
    (hs : s = -(p+q+r) ∨ s = 0) (hmax : p+q+r ≤ 1) (he : p+q+r+s+t=0) :
    ∃ w : Fin 6 → ℝ, ternary w ∧
      p+q+w 0=0 ∧ w 0+w 1=0 ∧ w 1+r+w 2=0 ∧ w 2+w 3=0 ∧
      w 3+s+w 4=0 ∧ w 4+w 5=0 ∧ w 5+t=0 := by
  refine ⟨![-(p+q),p+q,-(p+q+r),p+q+r,-(p+q+r+s),p+q+r+s],
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, he⟩
  · intro i
    fin_cases i <;>
      rcases hp with hp | hp <;>
      rcases hq with hq | hq <;>
      rcases hr with hr | hr <;>
      rcases hs with hs | hs <;>
      norm_num [hp,hq,hr,hs] at hmax <;> norm_num [hp,hq,hr,hs]
  all_goals simp <;> ring

theorem chain_coordinates (a : ℕ → ℝ) (n : ℕ)
    (h : ∀ i < n, a i + a (i+1) = 0) :
    ∀ i ≤ n, a i = (-1:ℝ)^i * a 0 := by
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    intro hi
    have hi' : i < n := by omega
    have he := h i hi'
    rw [pow_succ, show a (i+1) = -a i by linarith, ih hi'.le]
    ring

theorem chain_even (a : ℕ → ℝ) (n i : ℕ)
    (h : ∀ j < n, a j + a (j+1) = 0) (hi : 2*i ≤ n) :
    a (2*i) = a 0 := by
  rw [chain_coordinates a n h _ hi, pow_mul]
  norm_num

end GraphNull
