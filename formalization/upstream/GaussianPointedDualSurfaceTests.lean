import MumfordUpstream.TateQuotientDualCycles
import MumfordUpstream.PureOddRestrictionKernel
import MumfordUpstream.FourfoldBoundaryHodgeKernel
import MumfordUpstream.GaussianPrincipalTateHilbert

/-! The actual Gaussian odd quotient has Poincaré-dual surface tests
that retain their marked Hilbert points. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open AlgebraicGeometry CategoryTheory Set Polynomial
open Mumford Mumford.Betti Mumford.Cubic Mumford.Coniveau
open MumfordUpstream.PureHodgeTransport MumfordUpstream.ProjectiveBettiPure
open MumfordUpstream.CurveProjectiveHilbertFamilies MumfordUpstream.CurveFiniteSurfaceLeray
open MumfordUpstream.CyclicPeriodCompactCurve MumfordUpstream.GaussianWeierstrassScheme
open MumfordUpstream.GaussianCompactCubicChart
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open OAI.AlgebraicTopology.Kunneth.ProjectiveFinitenessLe.Construction.ProjectiveFiniteness
open scoped TensorProduct

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

/-- The restricted odd coefficient of the actual fourfold fibre has a
Hodge-stable complexified kernel. -/
theorem gaussianActualFibreOddRestriction_kernel_stable
    (loc : ProjectiveBoundaryLocalizationDegreeFive)
    {p : IncidenceIndex → ℂ} (Y : GaussianQuotientFamily p) (c : ℂ) (hc : c ≠ 0)
    (F : GaussianSmoothFibre Y c) :
    ∀ i x, (gaussianActualFibreOddRestriction Y c F).baseChange ℂ x = 0 →
      (gaussianActualFibreOddRestriction Y c F).baseChange ℂ
        (pureProjector (projectiveBettiPure F.F 4 (by decide)) i x) = 0 := by
  let s := finiteParameterPoint c
  let U := actualComplexFibre (Y.openChart ≫ Y.parameter) s
  let v := complexFibreMap Y.parameter s Y.openChart
  let e : F.F.toOver ≅ actualComplexFibre Y.parameter s := Over.isoMk F.iso F.above
  let j := gaussianSmoothFibreOpen Y c F
  let σ := gaussianSmoothFibreSign Y c F
  let _ : IsOpenImmersion v.left := complexFibreMap_isOpenImmersion _ _ _ Y.chartOpen
  let _ : IsIso e.inv.left := inferInstanceAs (IsIso ((Over.forget _).map e.inv))
  let _ : IsOpenImmersion j.left := inferInstanceAs (IsOpenImmersion (v.left ≫ e.inv.left))
  obtain ⟨r,hr,_⟩ := exists_gaussianCubicRootParameter p c hc
  let e₀ := gaussianOriginalToMarkedFibre Y c r hr
  let _ : IsIntegral (originalGaussianFibreOver p r).left := gaussianOriginalMarkedFibre_isIntegral p r (hr.symm ▸ hc)
  let _ : Nonempty U.left := Nonempty.map e₀.hom.left (inferInstance : Nonempty (originalGaussianFibreOver p r).left)
  let P := projectiveBettiPure F.F 4 (by decide)
  apply stableKernel_oddRestrictionQuotient P (pullback σ 4)
    (schemeBettiMap (ModuleCat.of ℚ ℚ) 4 j).hom
  · intro i x hx
    exact projectiveBettiPure_pullback_piece σ 4 (by decide) i.1 i.2 x hx
  · exact fourfold_openRestriction_stableHodgeKernel loc F.F F.dimension j

/-- At a point suitable for all Hilbert polynomials, choose actual
irreducible surface supports detecting the prescribed odd quotient
and retain the original classifying point for each support. -/
theorem exists_gaussianPointedDualSurfaceTests
    {p : IncidenceIndex → ℂ} (Y : GaussianQuotientFamily p)
    (g : ℂ[X]) (hg : g ≠ 0) (h0 : ∀ c, g.eval c ≠ 0 → c ≠ 0)
    (algebraicity : ConteMurreForRationallyConnectedFourfolds)
    (loc : ProjectiveBoundaryLocalizationDegreeFive)
    (F : ∀ c : ℂ, g.eval c ≠ 0 → GaussianSmoothFibre Y c)
    (hQ : ∀ c hc, ((F c hc).F.rationalHodgeClasses 2).map
      (gaussianActualFibreOddRestriction Y c (F c hc)) = ⊤) :
    ∃ (c : ℂ) (hc : g.eval c ≠ 0) (n : ℕ) (T : Fin n → DimensionCycleSupport (F c hc).F 2),
      (∀ x : (F c hc).F.rationalCohomology 4,
        (∀ i, pairing (F c hc).F 4 4 (by rw [(F c hc).dimension]) (T i).rationalCycleClass x = 0) →
        gaussianActualFibreOddRestriction Y c (F c hc) x = 0) ∧
      ∀ i, PointedSurfaceHilbertMultisection (F c hc) (T i) := by
  obtain ⟨c,hc,hHilbert⟩ := exists_complexFiber_pointedHilbertMultisection
    (gaussianFiniteFamilyProjectivePresentation Y) g hg
  let M := F c hc
  let q := gaussianActualFibreOddRestriction Y c M
  let _ : FiniteDimensional ℚ (M.F.rationalCohomology 4) :=
    integralProjective_cohomology_finite M.F 4
  let _ : FiniteDimensional ℚ (gaussianActualFibreOddSpace Y c M) :=
    Module.Finite.of_surjective q (by intro a; obtain ⟨x,hx⟩ := a.property; exact ⟨x,Subtype.ext hx⟩)
  obtain ⟨n,T,hT⟩ := exists_surfaceSupports_detecting_Tate_middleQuotient M.F q M.dimension
    (hQ c hc) (gaussianActualFibreOddRestriction_kernel_stable loc Y c (h0 c hc) M)
    (algebraicity M.F M.dimension M.rationallyConnected)
  refine ⟨c,hc,n,T,hT,fun i => ?_⟩
  exact hHilbert (hilbertFamilyOfCycleSupport (gaussianFiniteFamilyPoint c)
    M.hilbertFibreIso M.hilbertFibreIso_over (T i))

#print axioms gaussianActualFibreOddRestriction_kernel_stable
#print axioms exists_gaussianPointedDualSurfaceTests

end

end MumfordUpstream.GaussianWeierstrassGraphComparison

