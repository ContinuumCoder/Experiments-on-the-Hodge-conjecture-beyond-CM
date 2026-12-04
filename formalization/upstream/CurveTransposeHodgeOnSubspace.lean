import MumfordUpstream.CurveTransposeHodge
import MumfordUpstream.CurveRetractionKernel
import OAI.AlgebraicGeometry.HodgeConjecture.DegreeTwo.Transport

/-! # Hodge type after pullback to the fivefold -/

namespace Mumford.Betti

open CategoryTheory OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.Albanese.HodgeComparisonIs.CM.Construction
open OAI.AlgebraicGeometry.ComplexMultiplication WeightOne.CM CohomologyBaseChange.CM

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

private abbrev coefficients (X : Variety) (n : ℕ) :=
  singularCohomologyComplexification (Betti.Scheme.schemePointSpace X.toOver) n

/-- Transposition followed by a Hodge-typed comparison on the normalized
source requires no polarization of the ambient fifth cohomology. -/
theorem sumTranspose_isHodgeMap_of_geometric_type {I : Type} [Fintype I] [DecidableEq I]
    {C : I → Variety} {X : Variety} {U : Type*} [AddCommGroup U] [Module ℚ U]
    (Z : ∀ i, CurveCorrespondence (C i) X)
    (H : WeightOneHodgeStructure U) (K : WeightOneHodgeStructure (CurveCohomology C))
    (Kᵢ : ∀ i, WeightOneHodgeStructure ((C i).rationalCohomology 1))
    (hcanonical : ∀ i, IsCanonicalH1 (C i) (Kᵢ i))
    (hTypes : ∀ x : Complexification (CurveCohomology C),
      x ∈ K.holomorphic ↔ ∀ i, (LinearMap.proj i).baseChange ℂ x ∈ (Kᵢ i).holomorphic)
    (PU : CM.Polarization.WeightOnePolarization K) (hPU : PU.form = curvePairing Z)
    (i : U →ₗ[ℚ] X.rationalCohomology 5)
    (hPure : ∀ u ∈ H.holomorphic, coefficients X 5 (i.baseChange ℂ u) ∈ X.pureBettiSubspace 3 2) :
    IsHodgeMap H K ((sumTranspose Z).comp i) := by
  intro u hu
  apply (hTypes _).mpr
  intro k
  obtain ⟨P,hP⟩ := exists_curve_summand_polarization Z K Kᵢ hTypes PU hPU k
  have hk : (LinearMap.proj k).comp (sumTranspose Z) = (Z k).transpose := rfl
  rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, ← LinearMap.comp_assoc,
    hk, LinearMap.baseChange_comp, LinearMap.comp_apply]
  exact (Z k).transpose_mem_holomorphic (Kᵢ k) (hcanonical k) P hP _ (hPure u hu)

/-- Pullback by the actual scheme comparison preserves type `(3,2)`
on the normalized subspace. -/
theorem pullback_subspace_mem_fifth_hodge_type {X Y : Variety}
    (g : X.toOver ⟶ Y.toOver) (U : Submodule ℚ (Y.rationalCohomology 5))
    (u : Complexification U)
    (hu : coefficients Y 5 (U.subtype.baseChange ℂ u) ∈ Y.pureBettiSubspace 3 2) :
    coefficients X 5 (((pullback g 5).comp U.subtype).baseChange ℂ u) ∈ X.pureBettiSubspace 3 2 := by
  rw [LinearMap.baseChange_comp, LinearMap.comp_apply]
  have h := HodgeConjecture.DegreeTwo.Transport.Constructions.complexification_pullback
    (pointsMap g) 5 (U.subtype.baseChange ℂ u)
  exact h.symm ▸ X.complexBettiPullback_mem_pureBettiSubspace g 3 2 hu

#print axioms sumTranspose_isHodgeMap_of_geometric_type
#print axioms pullback_subspace_mem_fifth_hodge_type

end

end Mumford.Betti
