import MumfordUpstream.GaussianActualSurfaceSheetReadout
import MumfordUpstream.GaussianHilbertRealizedSurface

/-! Construct the compact correspondence equipped with both the
absolute and the sheetwise readouts of its original Hilbert cycle. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Polynomial
open Mumford.Betti Mumford.Cubic
open Mumford.GeometricCorrespondences (nativeProductSnd)
open MumfordUpstream.CurveProjectiveHilbertFamilies MumfordUpstream.CurveSmoothRelativeProductModel
open MumfordUpstream.FlatSurfaceCycleSpecialization
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles

noncomputable section

set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option maxHeartbeats 3300000

private abbrev S (g : ℂ[X]) := (gaussianPrincipalParameterOpen g).opensRange

private theorem nativeProductSecond_proper (X Y : Variety) :
    IsProper (nativeProductSnd X Y).left := by
  let : IsProper X.toOver.hom := X.presentation.projective.isProper
  change IsProper (pullback.snd X.toOver.hom Y.toOver.hom)
  infer_instance

theorem exists_gaussianHilbertRealizedSurface
    {p : IncidenceIndex → ℂ} (Y : GaussianQuotientFamily p) {g : ℂ[X]} (hg : g ≠ 0)
    {c : ℂ} {F : GaussianSmoothFibre Y c} {Z : DimensionCycleSupport F.F 2}
    (D : GaussianSurfaceMultisection Y F g Z)
    (degree : ClassicalProjectiveHilbertDimension) (total : ClassicalFlatFamilySupportDimension)
    (specialize : ClassicalFlatSurfaceCycleFibre) (connected : IntegralComplexAnalyticOpenPathConnected)
    (hW : Y.W.complexDimension = 5)
    (hS : Smooth (Y.parameter.left ∣_ S g))
    (hI : GeometricallyIntegral (Y.parameter.left ∣_ S g)) :
    Nonempty (GaussianHilbertRealizedSurface Y hg D) := by
  have hClosure := @exists_gaussianHilbertSurfaceCorrespondence_preservingProjections
    p Y D.1 D.2.1 D.2.2.2.1 D.2.2.2.2.1 g D.2.2.2.2.2.val hS hI hW
  obtain ⟨M,u,j,hu,hj,hM,w,_,_,hComp,hBase,hPB,hRes⟩ := hClosure
  let B : CurveCorrespondence D.completion.E Y.W :=
    @relativeSurfaceCorrespondence D.completion.E Y.W M D.completion.dimension hW hM u hu w
  let L : GaussianCompactHilbertAction Y g hg D.completion B :=
    gaussianCompactHilbertAction Y g hg D.completion connected hS hI hW u j hu hM w hBase hPB
  have hProper : IsProper B.second.left := nativeProductSecond_proper D.completion.E Y.W
  refine ⟨⟨B,⟨L,hProper,?_⟩⟩⟩
  intro b hb F' z hz t ht h
  exact gaussianActualSurfaceSheetReadout Y hg D degree total specialize connected hS hI hW u j hu hM w
    hj hComp hBase hPB
    (by intro N; exact hRes) b hb F' z hz t ht h

#print axioms exists_gaussianHilbertRealizedSurface

end
end MumfordUpstream.GaussianWeierstrassGraphComparison
