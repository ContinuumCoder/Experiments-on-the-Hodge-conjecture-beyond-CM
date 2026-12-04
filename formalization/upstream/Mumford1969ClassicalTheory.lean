import MumfordUpstream.GaussianClassicalTateSurfaces
import MumfordUpstream.Mumford1969GaussianBoundaryAssembly
import MumfordUpstream.GaussianSurfaceCorrectionApplication
import MumfordUpstream.GaussianPrincipalMonodromy
import MumfordUpstream.ClassicalLocalSystemMonodromy
import MumfordUpstream.HilbertComponentPaths
import MumfordUpstream.GaussianSurfaceCoversFromHilbert
import MumfordUpstream.CurveHilbertDimensionBounds
import MumfordUpstream.FlatSurfaceCycleSpecialization

/-! Classical inputs in the proof of support for the conductor-seven
Mumford datum. Each field is a theorem on a class of spaces or
families specified in its own statement. -/

namespace Mumford.MumfordSquare

open Module
open Mumford.Betti Mumford.Cubic Mumford.CubicPlaneConfiguration Mumford.CyclicPeriodField
open Mumford.QuaternionHodgeStructure
open Mumford.Coniveau (ProjectiveBoundaryLocalizationDegreeFive)
open MumfordUpstream MumfordUpstream.CubicAmbientTopology MumfordUpstream.CubicAnalyticJets
open MumfordUpstream.CubicRelativePurity
open MumfordUpstream.CurveProjectiveHilbertFamilies
open MumfordUpstream.CyclicPeriodCompactCurve
open MumfordUpstream.FlatSurfaceCycleSpecialization
open MumfordUpstream.GaussianCompactCubicChart
open MumfordUpstream.GaussianWeierstrassGraphComparison MumfordUpstream.GaussianWeierstrassScheme
open MumfordUpstream.IsolatedHypersurfaceBettiSupport
open MumfordUpstream.MarkedWhitneyHypersurfaceFamily
open MumfordUpstream.ProjectiveHypersurfaceFilteredPoles
open MumfordUpstream.SaitoAlgebraicBettiLocalization MumfordUpstream.SaitoProjectiveAnalyticIHVariation
open OAI.AlgebraicGeometry.ComplexMultiplication

structure Mumford1969ClassicalTheory where
  ideals : LocalHodgeIdealReadout
  newton : NewtonHodgeIdealFormula ideals
  analyticCoordinates : HodgeIdealCoordinateInvariance ideals
  intersectionHodge : AbsoluteIntersectionHodgeReadout
  filtration : HodgeFiltrationReadout
  strictLocalization : LocalizationStrict filtration
  dualSupport : ShiftedDualHodgeSupport intersectionHodge filtration
  filteredDeRham : SaitoPointIdealFilteredDeRham ideals filtration
  whitney : EyralOkaIsolatedNewtonWhitneyB
  thom : ThomFirstIsotopyForMarkedHypersurfaces
  directImageHodge : SaitoAnalyticProjectiveIHDirectImage intersectionHodge
  smooth : GenericSmoothnessOverComplexProjectiveLine
  density : GeneralFibreOpenDensity
  reduced : SmoothComplexSchemeIsReduced
  dimension : DimensionOfDominantSmoothProjectiveCurveFibre
  connectedFibres : SmoothProperGeometricConnectedness
  quarticFano : SmoothQuarticDoubleSolidModel
  affineRationalConnectedness : RationalConnectivityFromAffineGeneralFibres
  projectiveRationalConnectedness : RationalConnectivityOverProjectiveLine
  sncIsotopy : ProjectiveSNCIsotopy
  algebraicityFourfold : ConteMurreForRationallyConnectedFourfolds
  smoothWeights : DeligneSmoothWeightFour
  intersectionRestriction : SaitoProjectiveIntersectionRestriction intersectionHodge smoothWeights
  markedResolution : ProjectiveCommonMarkedResolution
  intersectionDecomposition : IsolatedFourfoldDecompositionImage
  compactifyEtaleCover : CompactifyFiniteEtaleCoverOfLine
  analyticallyPathConnected : IntegralComplexAnalyticOpenPathConnected
  localSystemMonodromy : ClassicalLocalSystemMonodromy
  finiteRemoval : FundamentalGroupSurjectionAfterFiniteRemoval
  flatTransport : ClassicalFlatHilbertSurfaceParallelTransport
  hilbertPolynomialDimension : ClassicalProjectiveHilbertDimension
  flatSupportDimension : ClassicalFlatFamilySupportDimension
  fibreSpecialization : ClassicalFlatSurfaceCycleFibre
  directImageDecomposition : ProjectiveCurveDecompositionOrdinaryTruncation
  invariantPolarization : ProjectiveInvariantPolarization
  invariantCycles : ProjectiveCurveInvariantCycles
  coniveauThree : RationalConnectivityConiveauThree
  coniveauPullback : GeometricConiveauPullback
  curveProjection : OrthogonalDegreeOneCurveProjection
  curveGeneration : ClassicalDegreeFiveCurveGeneration
  equivariantLogResolution : EquivariantProjectiveLogResolutionForInvolution
  omittedFibreResolutions : ClassicalProjectiveCurveFibreResolutions
  boundaryLocalization : ProjectiveBoundaryLocalizationDegreeFive

theorem Mumford1969ClassicalTheory.principalSurfaceBasis (T : Mumford1969ClassicalTheory) :
    ∃ r : PeriodBranchRestriction, ∀ (t : CubicBranchParameter), r.certifies t → Function.Injective t.points →
      ∀ (Y : GaussianQuotientFamily t.points), Y.W.complexDimension = 5 →
        CompactSNCBoundary Y.W Y.openChart → GaussianPrincipalSurfaceBasis Y :=
  exists_principalGaussianSurfaceBasis_of_classical_Hodge_comparisons T.ideals T.newton T.analyticCoordinates
    T.intersectionHodge T.filtration T.strictLocalization T.dualSupport T.filteredDeRham
    T.whitney T.thom T.directImageHodge T.smooth T.density T.reduced T.dimension T.connectedFibres
    T.quarticFano T.affineRationalConnectedness T.sncIsotopy T.algebraicityFourfold T.smoothWeights
    T.intersectionRestriction T.markedResolution T.intersectionDecomposition

#print axioms Mumford1969ClassicalTheory.principalSurfaceBasis

private abbrev K := PrimitiveDeckField .gaussian

variable {E : Type} [Field E] [NumberField E] [Algebra ℚ E] [NumberField.IsCMField E]
  [NumberField K] [NumberField.IsCMField K]
  [Algebra K E] [Algebra K ℂ] [IsScalarTower ℚ K E] [IsScalarTower ℚ K ℂ]
  [FiniteDimensional K E] [Algebra.IsSeparable K E]

theorem classicalGaussianSupports_of_branchCorrections (T : Mumford1969ClassicalTheory)
    (hE : finrank K E = 3) (r : PeriodBranchRestriction) (h : GaussianBranchCorrections r)
    (τ : Fin 3 ≃ (E →ₐ[K] ℂ)) (m : MarkedPeriod E) : ClassicalGaussianSupports m τ r :=
  classicalGaussianSupports_of_projectiveMarkedCorrections hE m τ r T.curveProjection T.curveGeneration
    T.equivariantLogResolution T.omittedFibreResolutions T.quarticFano T.affineRationalConnectedness
    T.coniveauThree T.coniveauPullback T.boundaryLocalization h

#print axioms classicalGaussianSupports_of_branchCorrections

end Mumford.MumfordSquare
