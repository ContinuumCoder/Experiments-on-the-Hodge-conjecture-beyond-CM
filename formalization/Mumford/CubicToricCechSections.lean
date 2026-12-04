import Mumford.CubicToricCechExact
import Mumford.CubicToricCharacterOverlap

/-! Degree-one exactness including the finite Laurent support of
actual sections. The proof takes a common finite list of characters
before constructing the primitive. -/

namespace Mumford.Cubic.Toric

noncomputable section
set_option maxHeartbeats 3200000

theorem laurentCech_H1_exact {A : Type*} [AddCommGroup A] (k : Fin 5)
    (e : Fin 29 → Fin 29 → LatticeCharacter →₀ A)
    (he : ∀ u a b, ¬ overlapAllowsCharacter u k a b → e a b u = 0)
    (hClosed : ∀ u a b c, tripleAllowsCharacter u k a b c → e a b u + e b c u = e a c u) :
    ∃ f : Fin 29 → LatticeCharacter →₀ A,
      (∀ u a, ¬ chartAllowsCharacter u k a → f a u = 0) ∧
      ∀ a b, e a b = f b - f a := by
  classical
  let S : Finset LatticeCharacter := Finset.univ.biUnion fun a : Fin 29 =>
    Finset.univ.biUnion fun b : Fin 29 => (e a b).support
  have hOutside (u : LatticeCharacter) (h : u ∉ S) (a b : Fin 29) : e a b u = 0 := by
    apply Finsupp.notMem_support_iff.mp
    intro hs
    exact h (Finset.mem_biUnion.mpr ⟨a,Finset.mem_univ a,Finset.mem_biUnion.mpr ⟨b,Finset.mem_univ b,hs⟩⟩)
  have hCoeff (u : LatticeCharacter) : ∃ f : Fin 29 → A,
      (∀ a, ¬ chartAllowsCharacter u k a → f a = 0) ∧
      ∀ a b, e a b u = f b - f a :=
    characterCech_H1_exact u k (fun a b => e a b u) (he u) (hClosed u)
  let c (a : Fin 29) (u : LatticeCharacter) := if u ∈ S then (hCoeff u).choose a else 0
  let f (a : Fin 29) : LatticeCharacter →₀ A := Finsupp.onFinset S (c a) (fun u h =>
    by_contra fun hS => h (if_neg hS))
  refine ⟨f,?_,?_⟩
  · intro u a ha
    change c a u = 0
    by_cases h : u ∈ S
    · exact (if_pos h).trans ((hCoeff u).choose_spec.1 a ha)
    · exact if_neg h
  · intro a b
    ext u
    change e a b u = c b u - c a u
    by_cases h : u ∈ S
    · simp only [c,h,if_pos]
      exact (hCoeff u).choose_spec.2 a b
    · simp [c,h,hOutside u h a b]

theorem chartAllowsCharacter_iff_inequalities (u : LatticeCharacter) (k : Fin 5) (a : Fin 29) :
    chartAllowsCharacter u k a ↔ faceCharacterLattice a Finset.univ k u := by
  constructor
  · intro h i _
    rw [chartCharacterPowers_eq_pairing]
    exact le_of_not_gt fun hb => h ((chart a).point i) hb ⟨i,rfl⟩
  · intro h p hb hp
    obtain ⟨i,hi⟩ := hp
    rw [hi] at hb
    exact (not_le_of_gt hb) ((chartCharacterPowers_eq_pairing a u i) ▸ h i (Finset.mem_univ i))

theorem overlapAllowsCharacter_iff_inequalities (u : LatticeCharacter) (k : Fin 5) (a b : Fin 29) :
    overlapAllowsCharacter u k a b ↔ faceCharacterLattice a (overlapFace a b) k u := by
  constructor
  · intro h i hi
    have hi' : rayInChart ((chart a).point i) b := (Finset.mem_filter.mp hi).2
    rw [chartCharacterPowers_eq_pairing]
    exact le_of_not_gt fun hb => h ((chart a).point i) hb ⟨⟨i,rfl⟩,hi'⟩
  · intro h p hp hBoth
    obtain ⟨i,hi⟩ := hBoth.1
    have hi' : i ∈ overlapFace a b := Finset.mem_filter.mpr
      ⟨Finset.mem_univ i,hi ▸ hBoth.2⟩
    rw [hi] at hp
    exact (not_le_of_gt hp) ((chartCharacterPowers_eq_pairing a u i) ▸ h i hi')

theorem tripleAllowsCharacter_iff_inequalities (u : LatticeCharacter) (k : Fin 5) (a b c : Fin 29) :
    tripleAllowsCharacter u k a b c ↔ faceCharacterLattice a (overlapFace a b ∩ overlapFace a c) k u := by
  constructor
  · intro h i hi
    obtain ⟨hiB,hiC⟩ := Finset.mem_inter.mp hi
    rw [chartCharacterPowers_eq_pairing]
    exact le_of_not_gt (fun hb => h ((chart a).point i) hb
      ⟨⟨i,rfl⟩,(Finset.mem_filter.mp hiB).2,(Finset.mem_filter.mp hiC).2⟩)
  · intro h p hp hEach
    obtain ⟨i,hi⟩ := hEach.1
    have hi' : i ∈ overlapFace a b ∩ overlapFace a c := Finset.mem_inter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ i,hi ▸ hEach.2.1⟩,
       Finset.mem_filter.mpr ⟨Finset.mem_univ i,hi ▸ hEach.2.2⟩⟩
    rw [hi] at hp
    exact (not_le_of_gt hp) ((chartCharacterPowers_eq_pairing a u i) ▸ h i hi')

#print axioms laurentCech_H1_exact

end
end Mumford.Cubic.Toric
