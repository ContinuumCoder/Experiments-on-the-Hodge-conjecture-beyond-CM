import MumfordUpstream.CubicWitnessNativeSaitoDeRham
import MumfordUpstream.GaussianPrincipalTateHilbert

/-! The two local point-ideal calculations on the fixed cubic yield
surface generators for the Gaussian odd fibre quotient on the
certified branch open. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open CategoryTheory AlgebraicGeometry
open Mumford.Cubic Mumford.Betti Mumford.CubicPlaneConfiguration
open Mumford.Coniveau (ProjectiveBoundaryLocalizationDegreeFive)
open MumfordUpstream.CubicAmbientTopology MumfordUpstream.CubicAnalyticJets
open MumfordUpstream.CubicRelativePurity
open MumfordUpstream.GaussianWeierstrassScheme MumfordUpstream.GaussianCompactCubicChart
open MumfordUpstream.MarkedWhitneyHypersurfaceFamily
open MumfordUpstream.SaitoProjectiveAnalyticIHVariation MumfordUpstream.SaitoAlgebraicBettiLocalization
open MumfordUpstream.IsolatedHypersurfaceBettiSupport
open MumfordUpstream.ProjectiveHypersurfaceFilteredPoles MumfordUpstream.CurveProjectiveHilbertFamilies

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2900000

theorem exists_principalGaussianSurfaceBasis_of_classical_Hodge_comparisons
    (I : LocalHodgeIdealReadout) (hI : NewtonHodgeIdealFormula I)
    (hCov : HodgeIdealCoordinateInvariance I)
    (H : AbsoluteIntersectionHodgeReadout) (L : HodgeFiltrationReadout) (hL : LocalizationStrict L)
    (hCdm : WitnessFilteredSupportComparison H L) (hDR : SaitoPointIdealFilteredDeRham I L)
    (whitney : EyralOkaIsolatedNewtonWhitneyB)
    (variation : SaitoAnalyticProjectiveIHDirectImage H)
    (smooth : GenericSmoothnessOverComplexProjectiveLine) (density : GeneralFibreOpenDensity)
    (reduced : SmoothComplexSchemeIsReduced) (dim : DimensionOfDominantSmoothProjectiveCurveFibre)
    (isotopy : ProjectiveSNCIsotopy) (conteMurre : ConteMurreForRationallyConnectedFourfolds)
    (saito : SaitoRegularCubicHodgeRestriction H)
    (loc : ProjectiveBoundaryLocalizationDegreeFive)
    (polarize : RationallyConnectedFourfoldMiddlePolarization) :
    ∃ r : PeriodBranchRestriction, ∀ (t : CubicBranchParameter), r.certifies t → Function.Injective t.points →
      ∀ (Y : GaussianQuotientFamily t.points), Y.W.complexDimension = 5 →
        CompactSNCBoundary Y.W Y.openChart → GaussianPrincipalSurfaceBasis Y := by
  obtain ⟨r,hr⟩ := exists_gaussianCofiniteCubicFibres_of_point_ideal_filtration I hI hCov H L hL hCdm hDR
    whitney variation
  refine ⟨r,fun t ht hp Y hW D => ?_⟩
  obtain ⟨bad,hBad,hFibre⟩ := hr t ht
  apply exists_gaussianPrincipalTateHilbertBasis Y D hW hp smooth density reduced dim
    isotopy conteMurre H saito loc polarize bad hBad
  intro c hc
  obtain ⟨hC,_,_,hJ,hInt,hType⟩ := hFibre c hc
  exact ⟨hC,hJ,hInt,hType⟩

#print axioms exists_principalGaussianSurfaceBasis_of_classical_Hodge_comparisons

end
end MumfordUpstream.GaussianWeierstrassGraphComparison
