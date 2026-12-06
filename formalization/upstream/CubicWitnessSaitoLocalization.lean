import MumfordUpstream.CubicWitnessSaitoFilteredSupport
import MumfordUpstream.SaitoAlgebraicBettiLocalization

/-! Apply the uniform algebraic localization comparison to the
ordinary filtered support calculation on the original compact witness. -/

namespace MumfordUpstream.CubicIntrinsicOddComplement

open CategoryTheory TopologicalSpace
open MumfordUpstream.CubicAmbientTopology MumfordUpstream.CubicProjectiveTopology
open MumfordUpstream.CubicSupportDeligneComparison MumfordUpstream.CubicIntrinsicShiftedImageDeck
open MumfordUpstream.CubicNormalizedIntrinsicDeck MumfordUpstream.RelativeBettiCoefficientExtension
open MumfordUpstream.HodgeFiltrationVariation MumfordUpstream.PureHodgeTransport
open MumfordUpstream.SaitoProjectiveAnalyticIHVariation
open MumfordUpstream.SaitoAlgebraicBettiLocalization
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

local instance witnessAmbientDerived :
    HasDerivedCategory (ambientTop.Sheaf AddCommGrpCat.{0}) := HasDerivedCategory.standard _

private abbrev supportComplexMap
    (f : compactShiftedAdditiveImage ⟶ compactCubicAdditiveSupportModel) :=
  (relativeCohomologyCoefficientMap ℂ ambientTop (ambientComplement : Set ambientTop) 6).comp
    ((cubicIntrinsicSupportRationalMap f).baseChange ℂ)

/-- The uniform strict localization input supplies the fourth filtration
on both ordinary Betti groups. The filtered de Rham step only requires
the inclusion into the range of the independently realized terms. -/
theorem cubicWitnessSaito_oddF3_zero_of_localization
    (H : AbsoluteIntersectionHodgeReadout)
    (L : HodgeFiltrationReadout) (hL : LocalizationStrict L)
    (A : WitnessHodgeIdealTerms)
    (hDR : L.onComplement compactWitnessAlgebraicPair 5 4 ≤ A.filteredBettiMap.hom.range)
    (f : compactShiftedAdditiveImage ⟶ compactCubicAdditiveSupportModel)
    (hOrientation : compactIntrinsicSupportHasPositiveNormalOrientation f)
    (hTate : (compactWitnessHodgeFiltration (compactWitnessHodgeOfSaito H) 3).map (supportComplexMap f) ≤
      L.onSupport compactWitnessAlgebraicPair 6 4) :
    pureFiltration (cubicFamilyHodgeOfSaito H cubicWitnessPlaneParameter) 3 ⊓
      cubicFamilyOddIH4 cubicWitnessPlaneParameter = ⊥ := by
  have hw := witnessOddF3_zero_of_oriented_filtered_support A (compactWitnessHodgeOfSaito H)
    (L.onComplement compactWitnessAlgebraicPair 5 4) (L.onSupport compactWitnessAlgebraicPair 6 4)
    hDR f hOrientation hTate (compactWitnessLocalizationStrict L hL)
  let e := cubicWitnessFamilyIHEquiv 4
  have h : e.toLinearMap.comp compactWitnessSignIH4.toLinearMap =
      (cubicFamilyIH4Sign cubicWitnessPlaneParameter).toLinearMap.comp e.toLinearMap :=
    LinearMap.ext cubicWitnessFamilyIHEquiv_sign
  exact oddFiltration_eq_bot_of_pullback e (cubicFamilyHodgeOfSaito H cubicWitnessPlaneParameter)
    compactWitnessSignIH4.toLinearMap (cubicFamilyIH4Sign cubicWitnessPlaneParameter).toLinearMap h 3 hw

/-- The canonical Betti arrow only needs to preserve the indicated
filtration on the odd part of the actual compact witness. -/
theorem cubicWitnessSaito_oddF3_zero_of_intrinsic_localization
    (H : AbsoluteIntersectionHodgeReadout) (L : HodgeFiltrationReadout)
    (hL : LocalizationStrict L) (A : WitnessHodgeIdealTerms)
    (hDR : L.onComplement compactWitnessAlgebraicPair 5 4 ≤ A.filteredBettiMap.hom.range)
    (hTate : (compactWitnessHodgeFiltration (compactWitnessHodgeOfSaito H) 3 ⊓ compactWitnessOddIH4).map
      compactIntrinsicComplexIH4ToRelative ≤ L.onSupport compactWitnessAlgebraicPair 6 4) :
    pureFiltration (cubicFamilyHodgeOfSaito H cubicWitnessPlaneParameter) 3 ⊓
      cubicFamilyOddIH4 cubicWitnessPlaneParameter = ⊥ := by
  have hw := witnessOddF3_zero_of_localHodgeIdeals A (compactWitnessHodgeFiltration (compactWitnessHodgeOfSaito H))
    (L.onComplement compactWitnessAlgebraicPair 5 4) (L.onSupport compactWitnessAlgebraicPair 6 4)
    hDR hTate (compactWitnessLocalizationStrict L hL)
  let e := cubicWitnessFamilyIHEquiv 4
  have h : e.toLinearMap.comp compactWitnessSignIH4.toLinearMap =
      (cubicFamilyIH4Sign cubicWitnessPlaneParameter).toLinearMap.comp e.toLinearMap :=
    LinearMap.ext cubicWitnessFamilyIHEquiv_sign
  exact oddFiltration_eq_bot_of_pullback e (cubicFamilyHodgeOfSaito H cubicWitnessPlaneParameter)
    compactWitnessSignIH4.toLinearMap (cubicFamilyIH4Sign cubicWitnessPlaneParameter).toLinearMap h 3 hw

#print axioms cubicWitnessSaito_oddF3_zero_of_intrinsic_localization

#print axioms cubicWitnessSaito_oddF3_zero_of_localization

end
end MumfordUpstream.CubicIntrinsicOddComplement
