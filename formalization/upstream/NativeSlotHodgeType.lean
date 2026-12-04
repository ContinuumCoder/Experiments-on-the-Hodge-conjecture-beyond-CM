import MumfordUpstream.NativeSlotCoefficientNormalization
import MumfordUpstream.ActualExteriorPowers
import MumfordUpstream.AbelianH1Product

/-! # The actual ordered Betti classes carry their exterior Hodge types -/

namespace Mumford.AbelianProducts

open Module OAI.AlgebraicGeometry OAI.AlgebraicGeometry.ComplexMultiplication
open OAI.AlgebraicGeometry.ComplexMultiplication.CMAbelianVariety.CM
open ExteriorBaseChange.CM CohomologyBaseChange.CM WeightOne.CM
open Mumford.ExteriorSquare (CupComparison HodgeOne)
open Mumford.GeometricCorrespondences (orderedDegreeOneCup_abelian)
open Mumford.Betti (pullback)
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1700000

variable (K : Type*) [Field K] [Algebra ℚ K]

private abbrev H1 (A : AbelianVariety) := A.variety.rationalCohomology 1

/-- The ordered coefficient cup is the actual exterior comparison over the
same coefficient field, including for complex marked eigenvectors. -/
theorem coefficientOrderedSlotCup_eq_exterior {A : AbelianVariety} {H : HodgeOne A}
    (C : CupComparison A H) (n : ℕ) (v : Fin n → K ⊗[ℚ] H1 A) :
    letI : FiniteDimensional ℚ (H1 A) := H.finiteDimensional
    coefficientOrderedSlotCup K A.variety n v =
      ((C.rational n).toLinearMap.baseChange K)
        ((exteriorBaseChangeEquiv K (H1 A) n).symm (exteriorPower.ιMulti K n v)) := by
  let : FiniteDimensional ℚ (H1 A) := H.finiteDimensional
  let E := exteriorBaseChangeEquiv K (H1 A) n
  let L := ((C.rational n).toLinearMap.baseChange K).comp E.symm.toLinearMap
  let W := L.compMultilinearMap (exteriorPower.ιMulti K n (M := K ⊗[ℚ] H1 A)).toMultilinearMap
  have h : coefficientOrderedSlotCup K A.variety n = W := by
    let b := Basis.ofVectorSpace ℚ (H1 A)
    apply Basis.ext_multilinear (fun _ => b.baseChange K)
    intro a
    let u (i : Fin n) : H1 A := b (a i)
    simp only [Basis.baseChange_apply, coefficientOrderedSlotCup_rational, orderedDegreeOneCup_abelian]
    have he : E.symm (exteriorPower.ιMulti K n (fun i => (1 : K) ⊗ₜ[ℚ] u i)) =
        (1 : K) ⊗ₜ[ℚ] exteriorPower.ιMulti ℚ n u := by
      apply E.injective
      rw [E.apply_symm_apply]
      simp only [E, exteriorBaseChangeEquiv_apply, exteriorBaseChange_tmul_ιMulti, one_smul]
    change (1 : K) ⊗ₜ[ℚ] A.rationalH1Cup n u =
      ((C.rational n).toLinearMap.baseChange K) (E.symm (exteriorPower.ιMulti K n (fun i => 1 ⊗ₜ[ℚ] u i)))
    rw [he, LinearMap.baseChange_tmul, LinearEquiv.coe_coe, C.wedge]
  exact congrArg (fun (T : MultilinearMap K _ _) => T v) h

/-- The actual ordered cup of classes of the indicated Hodge types belongs
to the corresponding geometric pure Betti subspace. -/
theorem coefficientOrderedSlotCup_mem_pure {A : AbelianVariety} {H : HodgeOne A}
    (C : CupComparison A H) (p q : ℕ) (v : Fin (p + q) → Complexification (H1 A))
    (t : Fin (p + q) → Bool)
    (hp : Fintype.card {i // t i = true} = p) (hq : Fintype.card {i // t i = false} = q)
    (hv : ∀ i, v i ∈ H.signSubspace (t i)) :
    singularCohomologyComplexification (Betti.Scheme.schemePointSpace A.toOver) (p + q)
      (coefficientOrderedSlotCup ℂ A.variety (p + q) v) ∈ A.variety.pureBettiSubspace p q := by
  let : FiniteDimensional ℚ (H1 A) := H.finiteDimensional
  rw [coefficientOrderedSlotCup_eq_exterior ℂ C]
  exact (C.pure p q _).mpr (H.exteriorPureSubspace_contains_wedge p q t v hp hq hv)

private theorem auxiliary_slotPullback_of_type (B E : AbelianVariety) {J : HodgeOne (auxiliaryProduct B E)}
    (h₁ : J.holomorphic = (auxiliaryProduct B E).h1Holomorphic)
    (h₂ : J.antiholomorphic = (auxiliaryProduct B E).h1Antiholomorphic)
    (t : Fin 5 → Bool) (v : ∀ i, Complexification (H1 (auxiliaryFactor B E i)))
    (hv : ∀ i, v i ∈
      if t i then (auxiliaryFactor B E i).h1Holomorphic else (auxiliaryFactor B E i).h1Antiholomorphic)
    (i : Fin 5) :
    ((pullback (factorProjection 4 (auxiliaryFactor B E) i) 1).baseChange ℂ (v i)) ∈
      J.signSubspace (t i) := by
  have h := Mumford.AbelianH1Product.h1Pullback_preserves_types (factorProjection 4 (auxiliaryFactor B E) i)
  cases hi : t i
  · change ((pullback (factorProjection 4 (auxiliaryFactor B E) i) 1).baseChange ℂ (v i)) ∈ J.antiholomorphic
    rw [h₂]
    exact h.2 _ (by simpa only [hi, Bool.false_eq_true, ↓reduceIte] using (hv i))
  · change ((pullback (factorProjection 4 (auxiliaryFactor B E) i) 1).baseChange ℂ (v i)) ∈ J.holomorphic
    rw [h₁]
    exact h.1 _ (by simpa only [hi, ↓reduceIte] using (hv i))

/-- Explicitly typed degree-one inputs give pure bidegree (3,2) in the
actual auxiliary fifth cohomology, before taking the Tate twist. -/
theorem nativeAuxiliaryWord_mem_32 (B E : AbelianVariety) {J : HodgeOne (auxiliaryProduct B E)}
    (C : CupComparison (auxiliaryProduct B E) J)
    (h₁ : J.holomorphic = (auxiliaryProduct B E).h1Holomorphic)
    (h₂ : J.antiholomorphic = (auxiliaryProduct B E).h1Antiholomorphic)
    (t : Fin 5 → Bool) (hp : Fintype.card {i // t i = true} = 3) (hq : Fintype.card {i // t i = false} = 2)
    (v : ∀ i, Complexification (H1 (auxiliaryFactor B E i)))
    (hv : ∀ i, v i ∈
      if t i then (auxiliaryFactor B E i).h1Holomorphic else (auxiliaryFactor B E i).h1Antiholomorphic) :
    singularCohomologyComplexification (Betti.Scheme.schemePointSpace (auxiliaryProduct B E).toOver) 5
      (nativeH1ProductClass ℂ 4 (auxiliaryFactor B E) v) ∈
        (auxiliaryProduct B E).variety.pureBettiSubspace 3 2 := by
  rw [nativeH1ProductClass_eq_coefficientOrderedSlotCup]
  exact coefficientOrderedSlotCup_mem_pure C 3 2 _ t hp hq (auxiliary_slotPullback_of_type B E h₁ h₂ t v hv)

/-- Explicitly typed degree-one inputs give pure bidegree (2,3) in the
actual auxiliary fifth cohomology, before taking the Tate twist. -/
theorem nativeAuxiliaryWord_mem_23 (B E : AbelianVariety) {J : HodgeOne (auxiliaryProduct B E)}
    (C : CupComparison (auxiliaryProduct B E) J)
    (h₁ : J.holomorphic = (auxiliaryProduct B E).h1Holomorphic)
    (h₂ : J.antiholomorphic = (auxiliaryProduct B E).h1Antiholomorphic)
    (t : Fin 5 → Bool) (hp : Fintype.card {i // t i = true} = 2) (hq : Fintype.card {i // t i = false} = 3)
    (v : ∀ i, Complexification (H1 (auxiliaryFactor B E i)))
    (hv : ∀ i, v i ∈
      if t i then (auxiliaryFactor B E i).h1Holomorphic else (auxiliaryFactor B E i).h1Antiholomorphic) :
    singularCohomologyComplexification (Betti.Scheme.schemePointSpace (auxiliaryProduct B E).toOver) 5
      (nativeH1ProductClass ℂ 4 (auxiliaryFactor B E) v) ∈
        (auxiliaryProduct B E).variety.pureBettiSubspace 2 3 := by
  rw [nativeH1ProductClass_eq_coefficientOrderedSlotCup]
  exact coefficientOrderedSlotCup_mem_pure C 2 3 _ t hp hq (auxiliary_slotPullback_of_type B E h₁ h₂ t v hv)

#print axioms coefficientOrderedSlotCup_eq_exterior
#print axioms nativeAuxiliaryWord_mem_32
#print axioms nativeAuxiliaryWord_mem_23

end

end Mumford.AbelianProducts
