import MumfordUpstream.CubicWitnessSaitoFilteredSupport
import MumfordUpstream.GaussianCofiniteCubicFibres

/-! The filtered calculation on the witness controls the integral
compact cubic at the original Gaussian base parameter. -/

namespace MumfordUpstream.GaussianCompactCubicChart

open AlgebraicGeometry CategoryTheory TopologicalSpace
open Mumford.Cubic Mumford.CubicPlaneConfiguration
open MumfordUpstream.CubicAmbientTopology MumfordUpstream.CubicProjectiveTopology
open MumfordUpstream.CubicAlgebraicDivisorGlobal
open MumfordUpstream.CubicIntrinsicOddComplement MumfordUpstream.CubicIntrinsicShiftedImageDeck
open MumfordUpstream.CubicSupportDeligneComparison MumfordUpstream.CubicNormalizedIntrinsicDeck
open MumfordUpstream.RelativeBettiCoefficientExtension
open MumfordUpstream.MarkedWhitneyHypersurfaceFamily
open MumfordUpstream.SaitoProjectiveAnalyticIHVariation
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open OAI.LinearAlgebra.Foundations.HodgeStructureOf.HodgeStructure

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1350000

local instance : HasDerivedCategory (ambientTop.Sheaf AddCommGrpCat.{0}) :=
  HasDerivedCategory.standard _

private abbrev supportComplexMap
    (f : compactShiftedAdditiveImage ⟶ compactCubicAdditiveSupportModel) :=
  (relativeCohomologyCoefficientMap ℂ ambientTop (ambientComplement : Set ambientTop) 6).comp
    ((cubicIntrinsicSupportRationalMap f).baseChange ℂ)

private abbrev boundary := relativeCohomologyConnecting (ModuleCat.of ℂ ℂ) ambientTop
  (ambientComplement : Set ambientTop) 5

/-- One branch restriction yields cofinite integral Gaussian cubic fibres
whose odd intersection cohomology is of type `(2, 2)`. The filtered
comparison is imposed on the original compact witness. -/
theorem exists_gaussianCofiniteCubicFibres_of_filtered_witness
    (H : AbsoluteIntersectionHodgeReadout)
    (e : EyralOkaIsolatedNewtonWhitneyB)
    (saito : SaitoAnalyticProjectiveIHDirectImage H)
    (A : WitnessHodgeIdealTerms) (Frel : Submodule ℂ WitnessRelativeBetti6)
    (f : compactShiftedAdditiveImage ⟶ compactCubicAdditiveSupportModel)
    (hOrientation : compactIntrinsicSupportHasPositiveNormalOrientation f)
    (hTate : (compactWitnessHodgeFiltration (compactWitnessHodgeOfSaito H) 3).map
      (supportComplexMap f) ≤ Frel)
    (hStrict : A.filteredBettiMap.hom.range.map boundary.hom = Frel ⊓ boundary.hom.range) :
    ∃ r : PeriodBranchRestriction, ∀ t : CubicBranchParameter, r.certifies t →
      ∃ bad : Set ℂ, bad.Finite ∧ ∀ c ∉ bad,
        let q := gaussianCubicParameter t.points c
        c ≠ 0 ∧ Function.Injective t.points ∧ q ∈ certifiedCubicPlaneParameters ∧
        cubicProjectiveJacobianLocus (cubicCoefficientsAt t.points (c ^ 2)) =
          Set.range (movingSectionAmbientPoint q.rows q.2) ∧
        IsIntegral (cubicDivisorScheme (cubicCoefficientsAt t.points (c ^ 2))) ∧
        ∀ x : cubicFamilyIntersectionCohomology q 4,
          cubicFamilyIH4Sign q x = -x → x ∈ (cubicFamilyHodgeOfSaito H q).hodgeClasses 2 := by
  have hZero := cubicWitnessSaito_oddF3_zero H A Frel f hOrientation hTate hStrict
  obtain ⟨d, hd, hD⟩ := exists_integral_branch_open_odd_type22_of_Saito H e saito hZero
  exact exists_gaussianCofiniteCubicFibres d hd (cubicFamilyHodgeOfSaito H)
    (fun t ht => (hD t ht).2.2.2.2)

#print axioms exists_gaussianCofiniteCubicFibres_of_filtered_witness

end
end MumfordUpstream.GaussianCompactCubicChart
