import MumfordUpstream.GaussianPrincipalTateFibreModels
import MumfordUpstream.GaussianPointedDualSurfaceTests
import MumfordUpstream.GaussianDualTestFamilies
import MumfordUpstream.GaussianCompactDualTestParabolicity
import MumfordUpstream.GaussianPrincipalSurfaceCorrectionsParabolic
import MumfordUpstream.GaussianHilbertSurfaceRealization
import MumfordUpstream.IntegralAffineAnalyticPaths
import OAI.AlgebraicGeometry.Resolution.Blowups.Strong

/-! First choose the dual Hilbert multisections and a good open for
their compact tests. Then choose the primal Hilbert basis and perform
the actual marked restriction correction on the final common open. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open AlgebraicGeometry CategoryTheory TopologicalSpace Polynomial
open Mumford.Betti Mumford.Cubic Mumford.MumfordSquare
open Mumford.CubicPlaneConfiguration
open Mumford.Coniveau (ProjectiveBoundaryLocalizationDegreeFive projectiveBoundaryLocalizationDegreeFive_proved)
open MumfordUpstream.CurveProjectiveHilbertFamilies MumfordUpstream.CyclicPeriodCompactCurve
open MumfordUpstream.MarkedWhitneyHypersurfaceFamily
open OAI.AlgebraicGeometry OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicTopology.Kunneth.ProjectiveFinitenessLe.Construction.ProjectiveFiniteness

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5200000

private abbrev S (g : ℂ[X]) := (gaussianPrincipalParameterOpen g).opensRange

private theorem eval_ne_zero_of_dvd {d e : ℂ[X]} (h : d ∣ e) {c : ℂ} (hc : e.eval c ≠ 0) :
    d.eval c ≠ 0 := by
  obtain ⟨k,hk⟩ := h
  rw [hk,eval_mul,mul_ne_zero_iff] at hc
  exact hc.1

/-- The odd Gaussian correction needs only the ordinary Leray edge and
the parabolic coefficient read out by the actual compact tests. -/
theorem exists_gaussianMarkedCorrections_of_tateFibreModels
    (localization : ProjectiveBoundaryLocalizationDegreeFive)
    (moving : GeometricConiveauPullbackInDegreeFive)
    {p : IncidenceIndex → ℂ} (Y : GaussianQuotientFamily p)
    (hp : Function.Injective p) (hW : Y.W.complexDimension = 5)
    {d : ℂ[X]} (B : GaussianPrincipalTateFibreModels Y d)
    (realize : ∀ {g : ℂ[X]} (hg : g ≠ 0) (_ : Smooth (Y.parameter.left ∣_ S g))
      (_ : GaussianIntegralPrincipalFibres Y g)
      {c : ℂ} {F : GaussianSmoothFibre Y c} {Z : DimensionCycleSupport F.F 2}
      (D : GaussianSurfaceMultisection Y F g Z), Nonempty (GaussianHilbertRealizedSurface Y hg D)) :
    ∃ g : ℂ[X], g ≠ 0 ∧ GaussianMarkedRestrictionCorrections Y g := by
  classical
  obtain ⟨hd,hX,hSd,hCd,hMd,hPd,fibre,tate⟩ := B
  let hF (c : ℂ) (hc : d.eval c ≠ 0) : Nonempty (GaussianSmoothFibre Y c) := ⟨fibre c hc⟩
  let hId := gaussianIntegralPrincipalFibres_of_smoothFibreModels Y d hF
  have h0 (c : ℂ) (hc : d.eval c ≠ 0) : c ≠ 0 := by
    have hx := eval_ne_zero_of_dvd hX hc
    rwa [eval_X] at hx
  obtain ⟨c₀,hc₀,n,Z,hDual,hSpread⟩ := exists_gaussianPointedDualSurfaceTests Y d hd h0
    degreeFourAlgebraicityOfRationalConnectivity localization fibre tate
  let F₀ := fibre c₀ hc₀
  obtain ⟨k,hk,hdk,hComplete⟩ := exists_completedGaussianPointedSurfaceMultisections F₀ Z hSpread
    compactifyFiniteEtaleCoverOfLine d hd
  let D (i : Fin n) := (hComplete i).choose
  have hAnchor (i : Fin n) := (hComplete i).choose_spec
  obtain ⟨hSk,hIk,_,_,_,_⟩ := gaussianHilbertCoverOpen_good Y hdk hk hSd hF hCd hMd
  let _ : Smooth (Y.parameter.left ∣_ S k) := hSk
  let _ : GaussianIntegralPrincipalFibres Y k := hIk
  obtain ⟨e,he,hke,I,hI,R,b,hGood,hCover⟩ := exists_gaussianDualTestFamilies Y D hk hW
    Resolution.Blowups.Strong.Construction.resolution_of_singularities equivariantProjectiveLogResolutionForInvolution
  let _ : Fintype I := hI
  obtain ⟨c₁,hc₁,hHilbert⟩ := exists_complexFiber_pointedHilbertMultisection
    (gaussianFiniteFamilyProjectivePresentation Y) e he
  let hc₁' := eval_ne_zero_of_dvd (dvd_trans hdk hke) hc₁
  let F₁ := fibre c₁ hc₁'
  let q := gaussianActualFibreOddRestriction Y c₁ F₁
  let _ : FiniteDimensional ℚ (F₁.F.rationalCohomology 4) := integralProjective_cohomology_finite F₁.F 4
  let _ : FiniteDimensional ℚ (gaussianActualFibreOddSpace Y c₁ F₁) :=
    Module.Finite.of_surjective q (by intro a; obtain ⟨x,hx⟩ := a.property; exact ⟨x,Subtype.ext hx⟩)
  obtain ⟨m,L,_,hSpan⟩ := exists_surface_basis_of_rationallyConnected_fourfold_tate_quotient
    degreeFourAlgebraicityOfRationalConnectivity F₁.F F₁.dimension F₁.rationallyConnected q (tate c₁ hc₁')
  have hPointed (i : Fin m) : PointedSurfaceHilbertMultisection F₁ (L i) :=
    hHilbert (hilbertFamilyOfCycleSupport (gaussianFiniteFamilyPoint c₁)
      F₁.hilbertFibreIso F₁.hilbertFibreIso_over (L i))
  obtain ⟨g,hg,heg,hPrimal⟩ := exists_completedGaussianPointedSurfaceMultisections F₁ L hPointed
    compactifyFiniteEtaleCoverOfLine e he
  let hkg := dvd_trans hke heg
  let hdg := dvd_trans hdk hkg
  obtain ⟨hSg,hIg,hCg,hMg,_,c,hc,⟨F⟩⟩ := gaussianHilbertCoverOpen_good Y hdg hg hSd hF hCd hMd
  let hPt := gaussianPrincipalFinitePoint_underlying_mem g c hc
  obtain ⟨C,a,hTest,hRange⟩ := exists_logSurfaceTests_after_principalRestriction Y.parameter R b
    (fun i => (hGood i).1) (fun i => (hGood i).2.1) equivariantProjectiveLogResolutionForInvolution
    hg heg (fun i => (hGood i).2.2)
  have hCover' : GaussianDualTestCovers Y D a g hkg := by
    intro i c hc F t ht z hz
    let hc' := gaussianPrincipalParameterOpen_le_of_dvd heg hc
    obtain ⟨j,hj⟩ := hCover i c hc' F t ht z hz
    let w := (F.iso.hom ≫ CategoryTheory.Limits.pullback.fst Y.parameter.left
      (finiteParameterPoint c).left) z.val
    have hw : Y.parameter.left w ∈ S g := gaussianCompactFibrePoint_parameter_mem Y g c hc F z.val
    exact ⟨j,hRange j w hw hj⟩
  have parabolicity := gaussianCompactParabolicReadout_of_dualHilbertTests Y hd hk hg hdk hkg hW
    hSd hId hCd hMd hPd hCg hMg c₀ c hc₀ hPt F₀ F Z hDual
    D hAnchor C a (fun i => (hTest i).1) (fun i => (hTest i).2.1) (fun i => (hTest i).2.2.1)
    (fun i => (hTest i).2.2.2) hCover'
  exact ⟨g,hg,gaussianMarkedCorrections_of_realized_surfaces_and_parabolicReadout Y moving hp hW
    hd hg hdg hSd hSg hId hIg hCd hMd hCg hMg hPd
    c₁ hc₁' F₁ c hc F L hSpan hPrimal parabolicity realize⟩

#print axioms exists_gaussianMarkedCorrections_of_tateFibreModels

/-- Substitute the compact test proof for the marked correction in
the branch argument, preserving the certified branch restriction. -/
theorem exists_gaussianBranchCorrections_of_compactDualTests (T : Mumford1969ClassicalTheory)
    (realize : ∀ {p : IncidenceIndex → ℂ} (Y : GaussianQuotientFamily p), Y.W.complexDimension = 5 →
      ∀ {g : ℂ[X]} (hg : g ≠ 0), Smooth (Y.parameter.left ∣_ S g) →
        GaussianIntegralPrincipalFibres Y g →
        ∀ {c : ℂ} {F : GaussianSmoothFibre Y c} {Z : DimensionCycleSupport F.F 2}
          (D : GaussianSurfaceMultisection Y F g Z), Nonempty (GaussianHilbertRealizedSurface Y hg D)) :
    ∃ r, GaussianBranchCorrections r := by
  obtain ⟨r,hr⟩ := exists_principalGaussianModels_of_classical_Hodge_comparisons T.ideals T.newton
    T.analyticCoordinates T.intersectionHodge T.filtration T.strictLocalization T.dualSupport T.filteredDeRham
    MumfordUpstream.CubicAmbientTopology.eyralOkaIsolatedNewtonWhitneyB T.directImageHodge
    genericSmoothnessOverComplexProjectiveLine generalFibreOpenDensity smoothComplexSchemeIsReduced
    MumfordUpstream.PrincipalCurveFibre.dimensionOfDominantSmoothProjectiveCurveFibre
    projectiveSNCIsotopy_proved T.intersectionRestriction projectiveBoundaryLocalizationDegreeFive_proved
    rationallyConnectedFourfoldMiddlePolarization
  refine ⟨r,fun t hp ht Y hW D => ?_⟩
  obtain ⟨d,B⟩ := hr t ht hp Y hW D
  exact exists_gaussianMarkedCorrections_of_tateFibreModels projectiveBoundaryLocalizationDegreeFive_proved
    degreeFiveConiveauPullback Y hp hW B
    (fun {g} hg hS hI {c} {F} {Z} M =>
      realize Y hW (g := g) hg hS hI (c := c) (F := F) (Z := Z) M)

#print axioms exists_gaussianBranchCorrections_of_compactDualTests

end
end MumfordUpstream.GaussianWeierstrassGraphComparison
