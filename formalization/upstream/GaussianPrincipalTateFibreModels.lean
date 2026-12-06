import MumfordUpstream.GaussianClassicalTateSurfaces
import MumfordUpstream.GaussianTateViaRegularCubic

/-! The certified smooth Gaussian fibres before the choice of surface
supports. This makes it possible to choose primal supports after the
dual compact tests have acquired a common smooth open. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open AlgebraicGeometry CategoryTheory Set Polynomial
open Mumford.Betti Mumford.Cubic Mumford.CubicPlaneConfiguration
open Mumford.Coniveau (ProjectiveBoundaryLocalizationDegreeFive)
open MumfordUpstream.CubicAmbientTopology MumfordUpstream.CubicAnalyticJets
open MumfordUpstream.CubicAlgebraicDivisorGlobal MumfordUpstream.CubicRelativePurity
open MumfordUpstream.GaussianCompactCubicChart MumfordUpstream.GaussianWeierstrassScheme
open MumfordUpstream.CurveProjectiveHilbertFamilies
open MumfordUpstream.MarkedWhitneyHypersurfaceFamily
open MumfordUpstream.SaitoProjectiveAnalyticIHVariation MumfordUpstream.SaitoAlgebraicBettiLocalization
open MumfordUpstream.IsolatedHypersurfaceBettiSupport
open MumfordUpstream.ProjectiveHypersurfaceFilteredPoles

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000

private abbrev S (g : ℂ[X]) := (gaussianPrincipalParameterOpen g).opensRange

/-- The odd restriction quotient of the indicated smooth fibre is
spanned by images of rational Hodge classes. -/
def GaussianTateFibreQuotient {p : IncidenceIndex → ℂ} (Y : GaussianQuotientFamily p)
    (c : ℂ) (F : GaussianSmoothFibre Y c) : Prop :=
  (F.F.rationalHodgeClasses 2).map (gaussianActualFibreOddRestriction Y c F) = ⊤

/-- All fibres on a single nonempty principal open admit their actual
smooth fourfold models and have Tate odd restriction quotient. -/
def GaussianPrincipalTateFibreModels {p : IncidenceIndex → ℂ}
    (Y : GaussianQuotientFamily p) (g : ℂ[X]) : Prop :=
  g ≠ 0 ∧ Polynomial.X ∣ g ∧ Smooth (Y.parameter.left ∣_ S g) ∧
    ContractibleProductChartBasis (gaussianPrincipalRestrictedMap Y g) ∧
    ContractibleProductChartBasis (gaussianPrincipalMarkedInclusion Y g ≫ gaussianPrincipalRestrictedMap Y g) ∧
    Mumford.CurveFiberStalk.HasBasePreservingProductCharts (gaussianPrincipalRestrictedMap Y g) ∧
    ∃ fibre : ∀ c : ℂ, g.eval c ≠ 0 → GaussianSmoothFibre Y c,
      ∀ (c : ℂ) (hc : g.eval c ≠ 0), GaussianTateFibreQuotient Y c (fibre c hc)

private theorem exists_gaussianPrincipalTateFibreModels_of_cofinite_quotients
    {p : IncidenceIndex → ℂ} (Y : GaussianQuotientFamily p)
    (D : CompactSNCBoundary Y.W Y.openChart) (hW : Y.W.complexDimension = 5)
    (hp : Function.Injective p)
    (smooth : GenericSmoothnessOverComplexProjectiveLine) (density : GeneralFibreOpenDensity)
    (reduced : SmoothComplexSchemeIsReduced) (dim : DimensionOfDominantSmoothProjectiveCurveFibre)
    (isotopy : ProjectiveSNCIsotopy)
    (bad : Set ℂ) (hBad : bad.Finite)
    (hTate : ∀ c ∉ bad, ∀ M : GaussianSmoothFibre Y c, GaussianTateFibreQuotient Y c M) :
    ∃ g : ℂ[X], GaussianPrincipalTateFibreModels Y g := by
  classical
  obtain ⟨d,hd,_,hF⟩ := exists_gaussianRationalSmoothFibres Y smooth density reduced dim hp hW 1 one_ne_zero
  obtain ⟨g,hg,hdg,hX,hAvoid,hSmooth,hCompact,hMarked,hProducts⟩ :=
    gaussianSNC_principalProductCharts_avoiding isotopy Y D smooth d hd bad hBad
  have hEval (c : ℂ) (hc : g.eval c ≠ 0) : d.eval c ≠ 0 := by
    obtain ⟨e,he⟩ := hdg
    rw [he,eval_mul,mul_ne_zero_iff] at hc
    exact hc.1
  let F (c : ℂ) (hc : g.eval c ≠ 0) := (hF c (hEval c hc)).some
  refine ⟨g,hg,hX,hSmooth,hCompact,hMarked,hProducts,F,?_⟩
  intro c hc
  exact hTate c (hAvoid c hc) (F c hc)

theorem exists_gaussianPrincipalTateFibreModels
    {p : IncidenceIndex → ℂ} (Y : GaussianQuotientFamily p)
    (D : CompactSNCBoundary Y.W Y.openChart) (hW : Y.W.complexDimension = 5)
    (hp : Function.Injective p)
    (smooth : GenericSmoothnessOverComplexProjectiveLine) (density : GeneralFibreOpenDensity)
    (reduced : SmoothComplexSchemeIsReduced) (dim : DimensionOfDominantSmoothProjectiveCurveFibre)
    (isotopy : ProjectiveSNCIsotopy)
    (H : AbsoluteIntersectionHodgeReadout) (saito : SaitoRegularCubicHodgeRestriction H)
    (loc : ProjectiveBoundaryLocalizationDegreeFive) (polarize : RationallyConnectedFourfoldMiddlePolarization)
    (bad : Set ℂ) (hBad : bad.Finite)
    (hCubic : ∀ c ∉ bad,
      let q := gaussianCubicParameter p c
      c ≠ 0 ∧ cubicProjectiveJacobianLocus (cubicCoefficientsAt p (c ^ 2)) =
        range (movingSectionAmbientPoint q.rows q.2) ∧
      IsIntegral (cubicDivisorScheme (cubicCoefficientsAt p (c ^ 2))) ∧
      ∀ x : cubicFamilyIntersectionCohomology q 4,
        cubicFamilyIH4Sign q x = -x → x ∈ (cubicFamilyHodgeOfSaito H q).hodgeClasses 2) :
    ∃ g : ℂ[X], GaussianPrincipalTateFibreModels Y g := by
  apply exists_gaussianPrincipalTateFibreModels_of_cofinite_quotients Y D hW hp smooth density reduced dim
    isotopy bad hBad
  intro c hc M
  obtain ⟨hn,hJ,hI,hType⟩ := hCubic c hc
  exact gaussianActualFibreOddRestriction_tate_via_regularCubic Y c hp hn hJ hI H saito loc hType polarize M

/-- A cofinite native Tate condition on the cubic fibres gives the actual
smooth Gaussian models and all Tate quotients on one principal open. -/
theorem exists_gaussianPrincipalTateFibreModels_of_nativeInterior
    {p : IncidenceIndex → ℂ} (Y : GaussianQuotientFamily p)
    (D : CompactSNCBoundary Y.W Y.openChart) (hW : Y.W.complexDimension = 5)
    (hp : Function.Injective p)
    (smooth : GenericSmoothnessOverComplexProjectiveLine) (density : GeneralFibreOpenDensity)
    (reduced : SmoothComplexSchemeIsReduced) (dim : DimensionOfDominantSmoothProjectiveCurveFibre)
    (isotopy : ProjectiveSNCIsotopy) (loc : ProjectiveBoundaryLocalizationDegreeFive)
    (polarize : RationallyConnectedFourfoldMiddlePolarization)
    (bad : Set ℂ) (hBad : bad.Finite)
    (hCubic : ∀ c ∉ bad,
      let q := gaussianCubicParameter p c
      c ≠ 0 ∧ cubicProjectiveJacobianLocus (cubicCoefficientsAt p (c ^ 2)) =
        range (movingSectionAmbientPoint q.rows q.2) ∧
      IsIntegral (cubicDivisorScheme (cubicCoefficientsAt p (c ^ 2))) ∧ CubicNativeOddTate q) :
    ∃ g : ℂ[X], GaussianPrincipalTateFibreModels Y g := by
  apply exists_gaussianPrincipalTateFibreModels_of_cofinite_quotients Y D hW hp smooth density reduced dim
    isotopy bad hBad
  intro c hc M
  obtain ⟨hn,hJ,hI,hType⟩ := hCubic c hc
  exact gaussianActualFibreOddRestriction_tate_via_nativeInterior Y c hp hn hJ hI loc hType polarize M

/-- The same certified branch open as in the surface-basis theorem
provides smooth fibre models before choosing any Hilbert points. -/
theorem exists_principalGaussianModels_of_classical_Hodge_comparisons
    (I : LocalHodgeIdealReadout) (hI : NewtonHodgeIdealFormula I)
    (hCov : HodgeIdealCoordinateInvariance I)
    (H : AbsoluteIntersectionHodgeReadout) (L : HodgeFiltrationReadout) (hL : LocalizationStrict L)
    (hCdm : WitnessFilteredSupportComparison H L) (hDR : SaitoPointIdealFilteredDeRham I L)
    (whitney : EyralOkaIsolatedNewtonWhitneyB)
    (variation : SaitoAnalyticProjectiveIHDirectImage H)
    (smooth : GenericSmoothnessOverComplexProjectiveLine) (density : GeneralFibreOpenDensity)
    (reduced : SmoothComplexSchemeIsReduced) (dim : DimensionOfDominantSmoothProjectiveCurveFibre)
    (isotopy : ProjectiveSNCIsotopy)
    (saito : SaitoRegularCubicHodgeRestriction H)
    (loc : ProjectiveBoundaryLocalizationDegreeFive)
    (polarize : RationallyConnectedFourfoldMiddlePolarization) :
    ∃ r : PeriodBranchRestriction, ∀ (t : CubicBranchParameter), r.certifies t → Function.Injective t.points →
      ∀ (Y : GaussianQuotientFamily t.points), Y.W.complexDimension = 5 →
        CompactSNCBoundary Y.W Y.openChart → ∃ g : ℂ[X], GaussianPrincipalTateFibreModels Y g := by
  obtain ⟨r,hr⟩ := exists_gaussianCofiniteCubicFibres_of_point_ideal_filtration I hI hCov H L hL hCdm hDR
    whitney variation
  refine ⟨r,fun t ht hp Y hW D => ?_⟩
  obtain ⟨bad,hBad,hFibre⟩ := hr t ht
  apply exists_gaussianPrincipalTateFibreModels Y D hW hp smooth density reduced dim isotopy H saito loc
    polarize bad hBad
  intro c hc
  obtain ⟨hC,_,_,hJ,hInt,hType⟩ := hFibre c hc
  exact ⟨hC,hJ,hInt,hType⟩

#print axioms exists_gaussianPrincipalTateFibreModels
#print axioms exists_gaussianPrincipalTateFibreModels_of_nativeInterior
#print axioms exists_principalGaussianModels_of_classical_Hodge_comparisons

end
end MumfordUpstream.GaussianWeierstrassGraphComparison
