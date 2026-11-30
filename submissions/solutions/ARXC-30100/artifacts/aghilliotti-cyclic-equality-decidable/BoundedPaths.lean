import Mathlib.Logic.Relation
import Mathlib.Data.Nat.Basic

/-! Removing high peaks in finite zigzags of strictly descending edges. -/

namespace CyclicEquality

variable {V : Type*} (height : V → ℕ) (step : V → V → Prop)

def BoundedStep (n : ℕ) (x y : V) : Prop :=
  step x y ∧ height x ≤ n

theorem some_bound {x y : V} (path : Relation.EqvGen step x y) :
    ∃ n, Relation.EqvGen (BoundedStep height step n) x y := by
  induction path with
  | rel x y edge =>
    exact ⟨height x, .rel x y ⟨edge, le_rfl⟩⟩
  | refl x =>
    exact ⟨0, .refl x⟩
  | symm x y _ ih =>
    obtain ⟨n, h⟩ := ih
    exact ⟨n, .symm x y h⟩
  | trans x y z _ _ ih₁ ih₂ =>
    obtain ⟨n, hn⟩ := ih₁
    obtain ⟨m, hm⟩ := ih₂
    exact ⟨max n m, .trans x y z
      (Relation.EqvGen.mono (fun _ _ e => ⟨e.1, le_trans e.2 (le_max_left n m)⟩) x y hn)
      (Relation.EqvGen.mono (fun _ _ e => ⟨e.1, le_trans e.2 (le_max_right n m)⟩) y z hm)⟩

theorem remove_level {n : ℕ}
    (lower : ∀ ⦃x y⦄, step x y → height y < height x)
    (join : ∀ ⦃u v w⦄, height u = n + 1 → step u v → step u w →
      Relation.EqvGen (BoundedStep height step n) v w)
    {x y : V} (hx : height x ≤ n) (hy : height y ≤ n)
    (path : Relation.EqvGen (BoundedStep height step (n + 1)) x y) :
    Relation.EqvGen (BoundedStep height step n) x y := by
  classical
  let project (u : V) :=
    if height u ≤ n then u
    else if has : ∃ v, step u v then Classical.choose has else u
  have mapEdge (u v : V) (e : BoundedStep height step (n + 1) u v) :
      Relation.EqvGen (BoundedStep height step n) (project u) (project v) := by
    have hv : height v ≤ n := by
      have := lower e.1
      have := e.2
      omega
    by_cases hu : height u ≤ n
    · simpa [project, hu, hv] using Relation.EqvGen.rel u v
        (show BoundedStep height step n u v from ⟨e.1, hu⟩)
    · have hLevel : height u = n + 1 := by
        have := e.2
        omega
      have has : ∃ w, step u w := ⟨v, e.1⟩
      simpa [project, hu, hv, has] using
        join hLevel (Classical.choose_spec has) e.1
  have mapPath {u v : V}
      (p : Relation.EqvGen (BoundedStep height step (n + 1)) u v) :
      Relation.EqvGen (BoundedStep height step n) (project u) (project v) := by
    induction p with
    | rel u v e => exact mapEdge u v e
    | refl u => exact .refl (project u)
    | symm u v _ ih => exact .symm (project u) (project v) ih
    | trans u v w _ _ ih₁ ih₂ => exact .trans (project u) (project v) (project w) ih₁ ih₂
  simpa [project, hx, hy] using mapPath path

theorem bounded_zigzag {bound : ℕ}
    (lower : ∀ ⦃x y⦄, step x y → height y < height x)
    (join : ∀ ⦃u v w⦄, bound < height u → step u v → step u w →
      Relation.EqvGen (BoundedStep height step (height u - 1)) v w)
    {x y : V} (path : Relation.EqvGen step x y) :
    Relation.EqvGen (BoundedStep height step (max bound (max (height x) (height y)))) x y := by
  obtain ⟨n, hn⟩ := some_bound height step path
  induction n with
  | zero =>
    exact Relation.EqvGen.mono (fun _ _ e => ⟨e.1, le_trans e.2 (Nat.zero_le _)⟩) x y hn
  | succ n ih =>
    by_cases h : n + 1 ≤ max bound (max (height x) (height y))
    · exact Relation.EqvGen.mono (fun _ _ e => ⟨e.1, le_trans e.2 h⟩) x y hn
    · have hb : bound < n + 1 := lt_of_le_of_lt (le_max_left _ _) (Nat.lt_of_not_ge h)
      have hxy : max (height x) (height y) ≤ n :=
        Nat.le_of_lt_succ (lt_of_le_of_lt (le_max_right _ _) (Nat.lt_of_not_ge h))
      apply ih
      apply remove_level height step lower _ (le_trans (le_max_left _ _) hxy)
        (le_trans (le_max_right _ _) hxy) hn
      intro u v w hLevel huv huw
      simpa [hLevel] using join (hLevel ▸ hb) huv huw

end CyclicEquality

#print axioms CyclicEquality.bounded_zigzag
