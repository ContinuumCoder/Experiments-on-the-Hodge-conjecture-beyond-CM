import MumfordUpstream.CubicSaitoCertifiedLine
import MumfordUpstream.CubicRegularIHBettiSign
import MumfordUpstream.CubicWitnessCanonicalFilteredSupport
import MumfordUpstream.PureHodgeTransport

/-! The Hodge module of the witness is read on the same Deligne
intersection cohomology as the Hodge module of the reference fibre.
The pole argument then supplies the vanishing input for the certified line. -/

namespace MumfordUpstream.CubicIntrinsicOddComplement

open CategoryTheory TopologicalSpace
open MumfordUpstream.CubicAmbientTopology MumfordUpstream.CubicProjectiveTopology
open MumfordUpstream.CubicIntrinsicShiftedImageDeck MumfordUpstream.CubicSupportDeligneComparison
open MumfordUpstream.CubicNormalizedIntrinsicDeck MumfordUpstream.RelativeBettiCoefficientExtension
open MumfordUpstream.HodgeFiltrationVariation MumfordUpstream.PureHodgeTransport
open MumfordUpstream.SaitoProjectiveAnalyticIHVariation
open MumfordUpstream.MarkedWhitneyHypersurfaceFamily
open MumfordUpstream.CubicWitnessIrreducible
open Mumford.Cubic Mumford.CubicPlaneConfiguration
open MvPolynomial
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open OAI.LinearAlgebra.Foundations.HodgeStructureOf.HodgeStructure

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1350000

local instance : HasDerivedCategory (ambientTop.Sheaf AddCommGrpCat.{0}) :=
  HasDerivedCategory.standard _

private abbrev δ := relativeCohomologyConnecting (ModuleCat.of ℂ ℂ) ambientTop
  (ambientComplement : Set ambientTop) 5
private abbrev SupportMorphism := compactShiftedAdditiveImage ⟶ compactCubicAdditiveSupportModel
private abbrev witnessIHTransport := cubicWitnessFamilyIHEquiv 4

private abbrev complexWitnessSupport (f : SupportMorphism) :=
  (relativeCohomologyCoefficientMap ℂ ambientTop (ambientComplement : Set ambientTop) 6).comp
    ((cubicIntrinsicSupportRationalMap f).baseChange ℂ)

/-- Read the reference fibre's pure Hodge structure on the original
compact witness via the actual homeomorphism of the two Deligne pairs. -/
def compactWitnessHodgeOfSaito (H : AbsoluteIntersectionHodgeReadout) : Pure compactWitnessIH4 4 :=
  pullbackPure witnessIHTransport (cubicFamilyHodgeOfSaito H cubicWitnessPlaneParameter)

/-- Apply the two filtered comparisons on the already normalized
intrinsic support map and the original complement boundary. -/
theorem cubicWitnessSaito_oddF3_zero_of_canonical_support (H : AbsoluteIntersectionHodgeReadout)
    (A : WitnessHodgeIdealTerms) (Frel : Submodule ℂ WitnessRelativeBetti6)
    (hTate : (compactWitnessHodgeFiltration (compactWitnessHodgeOfSaito H) 3).map
      compactIntrinsicComplexIH4ToRelative ≤ Frel)
    (hStrict : A.filteredBettiMap.hom.range.map δ.hom = Frel ⊓ δ.hom.range) :
    pureFiltration (cubicFamilyHodgeOfSaito H cubicWitnessPlaneParameter) 3 ⊓
      cubicFamilyOddIH4 cubicWitnessPlaneParameter = ⊥ := by
  have hw := witnessOddF3_zero_of_localHodgeIdeals A
    (compactWitnessHodgeFiltration (compactWitnessHodgeOfSaito H))
    A.filteredBettiMap.hom.range Frel le_rfl ((Submodule.map_mono inf_le_left).trans hTate) hStrict
  have h : witnessIHTransport.toLinearMap.comp compactWitnessSignIH4.toLinearMap =
      (cubicFamilyIH4Sign cubicWitnessPlaneParameter).toLinearMap.comp witnessIHTransport.toLinearMap :=
    LinearMap.ext cubicWitnessFamilyIHEquiv_sign
  exact oddFiltration_eq_bot_of_pullback witnessIHTransport
    (cubicFamilyHodgeOfSaito H cubicWitnessPlaneParameter) compactWitnessSignIH4.toLinearMap
    (cubicFamilyIH4Sign cubicWitnessPlaneParameter).toLinearMap h 3 hw

/-- The independently realized filtered de Rham terms and the
localization and support comparisons give the initial Hodge
filtration vanishing on Saito's actual reference fibre. -/
theorem cubicWitnessSaito_oddF3_zero (H : AbsoluteIntersectionHodgeReadout)
    (A : WitnessHodgeIdealTerms) (Frel : Submodule ℂ WitnessRelativeBetti6)
    (f : SupportMorphism)
    (hOrientation : compactIntrinsicSupportHasPositiveNormalOrientation f)
    (hTate : (compactWitnessHodgeFiltration (compactWitnessHodgeOfSaito H) 3).map
      (complexWitnessSupport f) ≤ Frel)
    (hStrict : A.filteredBettiMap.hom.range.map δ.hom = Frel ⊓ δ.hom.range) :
    pureFiltration (cubicFamilyHodgeOfSaito H cubicWitnessPlaneParameter) 3 ⊓
      cubicFamilyOddIH4 cubicWitnessPlaneParameter = ⊥ := by
  apply cubicWitnessSaito_oddF3_zero_of_canonical_support H A Frel _ hStrict
  rw [compactIntrinsicComplexIH4ToRelative_eq_of_normal_support f
    (compactIntrinsicSupport_hom_eq_of_regular_stalk_orientation f hOrientation)]
  exact hTate

/-- The fixed filtered support comparison gives the middle-type odd
classes on the same integral fibres selected by the period restriction.
The finite exceptional set is taken after the chosen power base change. -/
theorem exists_periodRestriction_cofinite_integral_odd_type22_of_filtered_witness
    (H : AbsoluteIntersectionHodgeReadout)
    (e : EyralOkaIsolatedNewtonWhitneyB) (iso : ThomFirstIsotopyForMarkedHypersurfaces)
    (saito : SaitoAnalyticProjectiveIHDirectImage H)
    (A : WitnessHodgeIdealTerms) (Frel : Submodule ℂ WitnessRelativeBetti6)
    (f : SupportMorphism)
    (hOrientation : compactIntrinsicSupportHasPositiveNormalOrientation f)
    (hTate : (compactWitnessHodgeFiltration (compactWitnessHodgeOfSaito H) 3).map
      (complexWitnessSupport f) ≤ Frel)
    (hStrict : A.filteredBettiMap.hom.range.map δ.hom = Frel ⊓ δ.hom.range) :
    ∃ r : PeriodBranchRestriction, ∀ t : CubicBranchParameter, r.certifies t →
      ∀ m : ℕ, 0 < m → ∃ bad : Set ℂ, bad.Finite ∧ ∀ c ∉ bad,
        let u : CubicBranchParameter := Sum.elim t.points (fun _ => c ^ m)
        c ≠ 0 ∧ Function.Injective u.points ∧ u.toPlaneParameter ∈ certifiedCubicPlaneParameters ∧
          cubicProjectiveJacobianLocus (coefficients u.rows u.gamma) =
            Set.range (movingSectionAmbientPoint u.rows u.gamma) ∧
          (∀ b, cubicIrreducibilityTest (coefficients u.rows u.gamma) b ≠ 0) ∧
          ∀ x : cubicFamilyIntersectionCohomology u.toPlaneParameter 4,
            cubicFamilyIH4Sign u.toPlaneParameter x = -x →
              x ∈ (cubicFamilyHodgeOfSaito H u.toPlaneParameter).hodgeClasses 2 := by
  have hZero := cubicWitnessSaito_oddF3_zero H A Frel f hOrientation hTate hStrict
  obtain ⟨d, hd, hGood⟩ := exists_integral_branch_open_odd_type22_of_Saito H e iso saito hZero
  obtain ⟨r, hR⟩ := exists_periodBranchRestriction_of_jointPrincipalOpen d hd
  refine ⟨r, fun t ht m hm => ?_⟩
  obtain ⟨bad, hFin, hOutside⟩ := (hR t ht).2 m hm
  refine ⟨bad, hFin, fun c hc => ?_⟩
  obtain ⟨hn, hD⟩ := hOutside c hc
  exact ⟨hn, hGood _ hD⟩

#print axioms compactWitnessHodgeOfSaito
#print axioms cubicWitnessSaito_oddF3_zero_of_canonical_support
#print axioms cubicWitnessSaito_oddF3_zero
#print axioms exists_periodRestriction_cofinite_integral_odd_type22_of_filtered_witness

end
end MumfordUpstream.CubicIntrinsicOddComplement
