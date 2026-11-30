import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace TangentialPolygon

theorem projective_polar
    (p s x y z X Y Z : ℝ) (hs : s^2 = 1-p^2) :
    (x-p*z)*(X-p*Z) + (s*y)*(s*Y) - (z-p*x)*(Z-p*X) =
      (1-p^2)*(x*X+y*Y-z*Z) := by
  calc
    _ = (1-p^2)*(x*X-z*Z) + s^2*y*Y := by ring
    _ = _ := by rw [hs]; ring

theorem projective_inverse
    (p s x y z : ℝ) (hs : s^2 = 1-p^2) :
    (x-p*z + p*(z-p*x), s*(s*y), z-p*x + p*(x-p*z)) =
      ((1-p^2)*x, (1-p^2)*y, (1-p^2)*z) := by
  have hy : s*(s*y) = (1-p^2)*y := by
    rw [← hs]
    ring
  rw [hy]
  exact Prod.ext (by ring) (Prod.ext rfl (by ring))

theorem pair_bound {α : Type} (V : Finset α) (F : Finset (α × α))
    (hend : ∀ e ∈ F, e.1 ∈ V ∧ e.2 ∈ V ∧ e.1 ≠ e.2)
    (hdisj : ∀ e ∈ F, ∀ f ∈ F, e ≠ f →
       e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2) :
    2 * F.card ≤ V.card := by
  classical
  let L := F.image Prod.fst
  let R := F.image Prod.snd
  have hL : L.card = F.card := by
    apply Finset.card_image_of_injOn
    intro e he f hf h
    by_contra hne
    exact (hdisj e he f hf hne).1 h
  have hR : R.card = F.card := by
    apply Finset.card_image_of_injOn
    intro e he f hf h
    by_contra hne
    exact (hdisj e he f hf hne).2.2.2 h
  have hab : Disjoint L R := by
    apply Finset.disjoint_left.mpr
    intro a hla hra
    obtain ⟨e,he,h⟩ := Finset.mem_image.mp hla
    obtain ⟨f,hf,k⟩ := Finset.mem_image.mp hra
    have hx : e.1 = f.2 := h.trans k.symm
    by_cases q : e = f
    · exact (hend e he).2.2 (by simpa [q] using hx)
    · exact (hdisj e he f hf q).2.1 hx
  have hsub : L ∪ R ⊆ V := by
    intro a ha
    rcases Finset.mem_union.mp ha with ha | ha
    · obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp ha
      exact (hend e he).1
    · obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp ha
      exact (hend e he).2.1
  have h := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hab, hL, hR] at h
  omega

/-- In half-turn units, splitting (0,w) at t creates midpoints t/2 and (t+w)/2.
The sole surviving direction in its opposite gap is w/2+1. -/
theorem split_gap_excludes_three
    (V : Finset ℝ) (w t : ℝ) (hw : w < 1) (ht : 0 < t) (htw : t < w)
    (range : ∀ a ∈ V, 0 ≤ a ∧ a < 2)
    (near : ∀ a ∈ V, 0 < a → a < w → a = t/2 ∨ a = (t+w)/2)
    (far : ∀ a ∈ V, 1 < a → a < 1+w → a = w/2+1) :
    ∀ a ∈ V, ∀ b ∈ V, b = a+1 →
      a ≠ t/2 ∧ a ≠ (t+w)/2 ∧ a ≠ w/2+1 ∧
      b ≠ t/2 ∧ b ≠ (t+w)/2 ∧ b ≠ w/2+1 := by
  intro a ha b hb hab
  have haR := range a ha
  have hbR := range b hb
  have ha1 : a ≠ t/2 := by
    intro eq
    have hb1 := far b hb (by linarith) (by linarith)
    linarith
  have ha2 : a ≠ (t+w)/2 := by
    intro eq
    have hb1 := far b hb (by linarith) (by linarith)
    linarith
  have ha3 : a ≠ w/2+1 := by intro eq; linarith
  have hb1 : b ≠ t/2 := by intro eq; linarith
  have hb2 : b ≠ (t+w)/2 := by intro eq; linarith
  have hb3 : b ≠ w/2+1 := by
    intro eq
    rcases near a ha (by linarith) (by linarith) with h | h <;> linarith
  exact ⟨ha1,ha2,ha3,hb1,hb2,hb3⟩

theorem odd_split_pair_bound
    (V : Finset ℝ) (F : Finset (ℝ × ℝ)) (m : ℕ)
    (w t : ℝ) (hw : w < 1) (ht : 0 < t) (htw : t < w)
    (hcard : V.card = 2*m+1)
    (hv1 : t/2 ∈ V) (hv2 : (t+w)/2 ∈ V) (hv3 : w/2+1 ∈ V)
    (range : ∀ a ∈ V, 0 ≤ a ∧ a < 2)
    (near : ∀ a ∈ V, 0 < a → a < w → a = t/2 ∨ a = (t+w)/2)
    (far : ∀ a ∈ V, 1 < a → a < 1+w → a = w/2+1)
    (hF : ∀ e ∈ F, e.1 ∈ V ∧ e.2 ∈ V ∧ e.2 = e.1+1) :
    F.card ≤ m-1 := by
  classical
  let W := ((V.erase (t/2)).erase ((t+w)/2)).erase (w/2+1)
  have hv2' : (t+w)/2 ∈ V.erase (t/2) :=
    Finset.mem_erase.mpr ⟨by intro h; linarith, hv2⟩
  have hv3' : w/2+1 ∈ (V.erase (t/2)).erase ((t+w)/2) :=
    Finset.mem_erase.mpr ⟨by intro h; linarith,
      Finset.mem_erase.mpr ⟨by intro h; linarith, hv3⟩⟩
  have hW : W.card = 2*m+1-3 := by
    dsimp [W]
    rw [Finset.card_erase_of_mem hv3', Finset.card_erase_of_mem hv2',
      Finset.card_erase_of_mem hv1, hcard]
    omega
  have hend : ∀ e ∈ F, e.1 ∈ W ∧ e.2 ∈ W ∧ e.1 ≠ e.2 := by
    intro e he
    obtain ⟨ha,hb,hab⟩ := hF e he
    obtain ⟨ha1,ha2,ha3,hb1,hb2,hb3⟩ :=
      split_gap_excludes_three V w t hw ht htw range near far e.1 ha e.2 hb hab
    exact ⟨Finset.mem_erase.mpr ⟨ha3, Finset.mem_erase.mpr ⟨ha2,
      Finset.mem_erase.mpr ⟨ha1,ha⟩⟩⟩, Finset.mem_erase.mpr ⟨hb3,
      Finset.mem_erase.mpr ⟨hb2, Finset.mem_erase.mpr ⟨hb1,hb⟩⟩⟩,
      by intro h; linarith⟩
  have hdis : ∀ e ∈ F, ∀ f ∈ F, e ≠ f →
      e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2 := by
    intro e he f hf hne
    obtain ⟨h1,h2,h3⟩ := hF e he
    obtain ⟨k1,k2,k3⟩ := hF f hf
    have er1 := range e.1 h1
    have er2 := range e.2 h2
    have fr1 := range f.1 k1
    have fr2 := range f.2 k2
    exact ⟨fun h => hne (Prod.ext h (by linarith)),
      by intro h; linarith,
      by intro h; linarith,
      fun h => hne (Prod.ext (by linarith) h)⟩
  have h := pair_bound W F hend hdis
  omega

theorem odd_two_families_bound (m diagonals chords : ℕ) (hm : 1 ≤ m)
    (hd : 2*diagonals ≤ 2*m+1) (hc : 2*chords ≤ 2*m+1)
    (critical : chords = m → diagonals ≤ m-1) : diagonals+chords ≤ 2*m-1 := by
  by_cases hc' : chords = m
  · have := critical hc'
    omega
  · omega

theorem external_odd_bound (m diagonals chords : ℕ) (hm : 1 ≤ m)
    (hd : 2*diagonals ≤ 2*m+1-2) (hc : 2*chords ≤ 2*m+1) :
    diagonals+chords ≤ 2*m-1 := by omega

#print axioms projective_polar
#print axioms projective_inverse
#print axioms pair_bound
#print axioms odd_split_pair_bound
#print axioms odd_two_families_bound
#print axioms external_odd_bound

end TangentialPolygon
