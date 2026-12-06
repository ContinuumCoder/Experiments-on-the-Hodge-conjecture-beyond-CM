import MumfordUpstream.GaussianClassicalTateSurfaces
import MumfordUpstream.ProjectiveFourfoldNativePolarization
import MumfordUpstream.Mumford1969GaussianBoundaryAssembly
import MumfordUpstream.GaussianSurfaceCorrectionApplication
import MumfordUpstream.GaussianPrincipalMonodromy
import MumfordUpstream.ProjectiveLineGenericSmoothness
import MumfordUpstream.ProjectiveLineFibreDimension
import MumfordUpstream.GaussianFibreDensity
import MumfordUpstream.CurveDegreeOneProjection
import MumfordUpstream.GaussianOmittedFibreResolutions
import MumfordUpstream.ClassicalLocalSystemMonodromy
import MumfordUpstream.HilbertComponentPaths
import MumfordUpstream.GaussianSurfaceCoversFromHilbert
import MumfordUpstream.DegreeFiveCurveGenerationFromLocalization
import MumfordUpstream.DegreeFiveConiveauPullback
import MumfordUpstream.CurveBlochSrinivasConiveau
import MumfordUpstream.RationalConnectivityBettiDiagonalProof
import MumfordUpstream.ConteMurreFromSupportedDiagonal
import MumfordUpstream.RelativeNewtonWhitneyProof
import MumfordUpstream.ProjectiveSNCIsotopyProof
import MumfordUpstream.ProjectiveBoundaryAtlasPieces
import MumfordUpstream.ProjectiveBoundaryLocalizationProof
import OAI.ArithmeticGeometry.OrdinaryLocus.Openness.SmoothReduced

/-! Classical inputs in the proof of support for the conductor-seven
Mumford datum. Each field is a theorem on a class of spaces or
families specified in its own statement. -/

namespace Mumford.MumfordSquare

open Module
open Mumford.Betti Mumford.Cubic Mumford.CubicPlaneConfiguration Mumford.CyclicPeriodField
open Mumford.QuaternionHodgeStructure
open Mumford.Coniveau (projectiveBoundaryLocalizationDegreeFive_proved)
open MumfordUpstream MumfordUpstream.CubicAmbientTopology MumfordUpstream.CubicAnalyticJets
open MumfordUpstream.CubicRelativePurity
open MumfordUpstream.CurveProjectiveHilbertFamilies
open MumfordUpstream.CyclicPeriodCompactCurve
open MumfordUpstream.GaussianCompactCubicChart
open MumfordUpstream.GaussianWeierstrassGraphComparison MumfordUpstream.GaussianWeierstrassScheme
open MumfordUpstream.IsolatedHypersurfaceBettiSupport
open MumfordUpstream.MarkedWhitneyHypersurfaceFamily
open MumfordUpstream.ProjectiveHypersurfaceFilteredPoles
open MumfordUpstream.SaitoAlgebraicBettiLocalization MumfordUpstream.SaitoProjectiveAnalyticIHVariation
open OAI.AlgebraicGeometry.ComplexMultiplication

theorem smoothComplexSchemeIsReduced : SmoothComplexSchemeIsReduced :=
  fun f hf =>
    @OAI.ArithmeticGeometry.OrdinaryLocus.Openness.SmoothReduced.Construction.isReduced_smooth_over_field
      ℂ _ _ f hf

structure Mumford1969ClassicalTheory where
  ideals : LocalHodgeIdealReadout
  newton : NewtonHodgeIdealFormula ideals
  analyticCoordinates : HodgeIdealCoordinateInvariance ideals
  intersectionHodge : AbsoluteIntersectionHodgeReadout
  filtration : HodgeFiltrationReadout
  strictLocalization : LocalizationStrict filtration
  dualSupport : WitnessFilteredSupportComparison intersectionHodge filtration
  filteredDeRham : SaitoPointIdealFilteredDeRham ideals filtration
  directImageHodge : SaitoAnalyticProjectiveIHDirectImage intersectionHodge
  intersectionRestriction : SaitoRegularCubicHodgeRestriction intersectionHodge

theorem coniveauThreeOfRationalConnectivity :
    RationalConnectivityConiveauThree :=
  rationalConnectivityConiveauThree_of_bettiDiagonal rationalConnectivityBettiDiagonal

theorem degreeFourAlgebraicityOfRationalConnectivity :
    ConteMurreForRationallyConnectedFourfolds :=
  conteMurre_of_bettiDiagonal rationalConnectivityBettiDiagonal
    (MumfordUpstream.GaussianAuxiliaryCurves.compactAuxiliaryVariety .E₀)
    (MumfordUpstream.GaussianAuxiliaryCurves.compactAuxiliary_complexDimension .E₀)

theorem degreeFiveCurveGeneration :
    ClassicalDegreeFiveCurveGeneration :=
  fun P hP =>
    Mumford.Mumford1969LeraySupportAssembly.degreeFiveCurveGeneration_of_boundaryLocalization
      projectiveBoundaryLocalizationDegreeFive_proved
      (MumfordUpstream.GaussianAuxiliaryCurves.compactAuxiliaryVariety .E₀)
      (MumfordUpstream.GaussianAuxiliaryCurves.compactAuxiliary_complexDimension .E₀) P hP

theorem degreeFiveConiveauPullback :
    GeometricConiveauPullbackInDegreeFive :=
  fun {_ Y} f hX hY _ h =>
    Mumford.Mumford1969LeraySupportAssembly.geometricConiveau_five_pullback_of_curveGeneration
      f hX (degreeFiveCurveGeneration Y hY) h

theorem Mumford1969ClassicalTheory.principalSurfaceBasis (T : Mumford1969ClassicalTheory) :
    ∃ r : PeriodBranchRestriction, ∀ (t : CubicBranchParameter), r.certifies t → Function.Injective t.points →
      ∀ (Y : GaussianQuotientFamily t.points), Y.W.complexDimension = 5 →
        CompactSNCBoundary Y.W Y.openChart → GaussianPrincipalSurfaceBasis Y :=
  exists_principalGaussianSurfaceBasis_of_classical_Hodge_comparisons T.ideals T.newton T.analyticCoordinates
    T.intersectionHodge T.filtration T.strictLocalization T.dualSupport T.filteredDeRham
    eyralOkaIsolatedNewtonWhitneyB T.directImageHodge
    genericSmoothnessOverComplexProjectiveLine generalFibreOpenDensity
    smoothComplexSchemeIsReduced
    PrincipalCurveFibre.dimensionOfDominantSmoothProjectiveCurveFibre
    projectiveSNCIsotopy_proved degreeFourAlgebraicityOfRationalConnectivity
    T.intersectionRestriction projectiveBoundaryLocalizationDegreeFive_proved
    rationallyConnectedFourfoldMiddlePolarization

#print axioms smoothComplexSchemeIsReduced
#print axioms coniveauThreeOfRationalConnectivity
#print axioms degreeFourAlgebraicityOfRationalConnectivity
#print axioms Mumford1969ClassicalTheory.principalSurfaceBasis

private abbrev K := PrimitiveDeckField .gaussian

variable {E : Type} [Field E] [NumberField E] [Algebra ℚ E] [NumberField.IsCMField E]
  [NumberField K] [NumberField.IsCMField K]
  [Algebra K E] [Algebra K ℂ] [IsScalarTower ℚ K E] [IsScalarTower ℚ K ℂ]
  [FiniteDimensional K E] [Algebra.IsSeparable K E]

theorem classicalGaussianSupports_of_branchCorrections
    (hE : finrank K E = 3) (r : PeriodBranchRestriction) (h : GaussianBranchCorrections r)
    (τ : Fin 3 ≃ (E →ₐ[K] ℂ)) (m : MarkedPeriod E) : ClassicalGaussianSupports m τ r :=
  classicalGaussianSupports_of_projectiveMarkedCorrections hE m τ r
    orthogonalDegreeOneCurveProjection degreeFiveCurveGeneration
    equivariantProjectiveLogResolutionForInvolution classicalProjectiveCurveFibreResolutions
    coniveauThreeOfRationalConnectivity degreeFiveConiveauPullback projectiveBoundaryLocalizationDegreeFive_proved h

#print axioms classicalGaussianSupports_of_branchCorrections

end Mumford.MumfordSquare
