import MumfordUpstream.GaussianCompactSurfaceGeometry
import MumfordUpstream.GaussianCompactSurfaceAction
import MumfordUpstream.GaussianCompactLerayCorrections

/-! The compact model of a Hilbert surface family acts on the actual
compact Gaussian cohomology by its algebraic curve correspondence. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Polynomial
open Mumford.Betti Mumford.Cubic Mumford.DeligneIntersectionComplex
open Mumford.GeometricCorrespondences (nativeProduct nativeProductFst nativeProductSnd)
open MumfordUpstream.CyclicPeriodCompactCurve MumfordUpstream.CurveProjectiveHilbertFamilies
open MumfordUpstream.CurveSmoothRelativeProductModel
open OAI.AlgebraicGeometry OAI.AlgebraicGeometry.Foundations.Scheme
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open OAI.AlgebraicGeometry.Cycles.Functoriality
open OAI.AlgebraicGeometry.Cycles.Functoriality.AnalyticRestriction.Construction
open OAI.AlgebraicTopology.Cohomology.Singular

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000

private abbrev CS := Over ProjectiveSpace.complexBase
private abbrev S (g : ℂ[X]) := (gaussianPrincipalParameterOpen g).opensRange
private abbrev A {p : IncidenceIndex → ℂ} (Y : GaussianQuotientFamily p) (g : ℂ[X]) := Y.parameter.left ⁻¹ᵁ S g
private abbrev W {p : IncidenceIndex → ℂ} (Y : GaussianQuotientFamily p) := schemeComplexPointsFunctor.obj Y.W.toOver

local instance gaussianHilbertActionAmbientPaths {p : IncidenceIndex → ℂ} (Y : GaussianQuotientFamily p) :
    LocallyPathConnectedSpace (W Y) :=
  ChartLocalContractible.locallyPathConnectedSpace_of_chartedSpace Y.W.analyticModel Y.W.analyticSpace
local instance gaussianHilbertActionAmbientContractible {p : IncidenceIndex → ℂ} (Y : GaussianQuotientFamily p) :
    StronglyLocallyContractibleSpace (W Y) :=
  ChartLocalContractible.stronglyLocallyContractibleSpace_of_chartedSpace Y.W.analyticModel Y.W.analyticSpace
local instance gaussianHilbertActionAmbientMetrizable {p : IncidenceIndex → ℂ} (Y : GaussianQuotientFamily p) :
    MetrizableSpace (W Y) := inferInstanceAs (MetrizableSpace Y.W.analyticSpace)

variable {p : IncidenceIndex → ℂ} (Y : GaussianQuotientFamily p) (g : ℂ[X]) (hg : g ≠ 0)
  {U V : CS} {r : U ⟶ V} {a : V ⟶ compactPeriodParameterLine} (D : CompletedHilbertMultisection r a g)

/-- The derived action and its normalization on total cohomology use
the same compact algebraic cycle. -/
def GaussianCompactHilbertAction (Z : CurveCorrespondence D.E Y.W) :=
  Σ u : GaussianSurfaceAction Y g (D.cover hg),
    { β : (D.cover hg).cohomology →ₗ[ℚ] D.E.rationalCohomology 1 //
      ∀ x : (D.cover hg).cohomology, surfaceCoverAction Y g (D.cover hg) u x =
        surfaceCorrespondenceAction Y g (gaussianCompactResolution Y) D.E Z (β x) }

namespace GaussianCompactHilbertAction

variable {Y g hg D} {Z : CurveCorrespondence D.E Y.W} (G : GaussianCompactHilbertAction Y g hg D Z)

abbrev action := G.1
abbrev comparison := G.2.val
theorem total (x : (D.cover hg).cohomology) :
    surfaceCoverAction Y g (D.cover hg) G.action x =
      surfaceCorrespondenceAction Y g (gaussianCompactResolution Y) D.E Z (G.comparison x) :=
  G.2.property x

end GaussianCompactHilbertAction

/-- The two projections of the algebraic cycle are those of the literal
finite relative product. No normalization factor changes the action. -/
def gaussianCompactHilbertAction
    (connected : IntegralComplexAnalyticOpenPathConnected)
    (hSmooth : Smooth (Y.parameter.left ∣_ S g)) (hIntegral : GeometricallyIntegral (Y.parameter.left ∣_ S g))
    (hW : Y.W.complexDimension = 5)
    {R : Variety} (F : R.toOver ⟶ (nativeProduct D.E Y.W).toOver)
    (j : relativeProductOpen D.parameter Y.parameter (A Y g) ⟶ R.toOver)
    (hF : IsProper F.left) (hR : R.complexDimension = 5) (w : RationalDimensionCycle R 2)
    (hk : (F ≫ nativeProductFst D.E Y.W) ≫ D.parameter = (F ≫ nativeProductSnd D.E Y.W) ≫ Y.parameter)
    (hPB : IsPullback (relativeProductOpenSecond D.parameter Y.parameter (A Y g)).left j.left
      (A Y g).ι (F ≫ nativeProductSnd D.E Y.W).left) :
    GaussianCompactHilbertAction Y g hg D (relativeSurfaceCorrespondence D.dimension hW hR F hF w) := by
  let Z := relativeSurfaceCorrespondence D.dimension hW hR F hF w
  let G := F ≫ Z.second
  let V₀ := G.left ⁻¹ᵁ A Y g
  let B := openSchemeOver R.toOver V₀
  let T := (Opens.map (pointsMap G)).obj (gaussianPrincipalTotalOpen Y g)
  let X := gaussianPrincipalTotalSpace Y g
  let C := D.cover hg
  let L := C.compactCurve
  have hGeom := gaussianCompactSurfaceGeometry Y g D G j hPB hSmooth hIntegral connected
  let : Nonempty V₀ := hGeom.1
  let : IsFinite (G.left ∣_ A Y g) := hGeom.2.1
  let : Etale (G.left ∣_ A Y g) := hGeom.2.2.1
  let : PathConnectedSpace T := hGeom.2.2.2.some
  let : IsNoetherian R.toOver.left := R.presentation.projective.isNoetherian
  let : IsIntegral R.toOver.left := R.property
  let : Smooth R.toOver.hom := R.presentation.smooth
  let : MetrizableSpace R.analyticSpace := inferInstance
  let : IsIntegral B.left := isIntegral_of_isOpenImmersion V₀.ι
  let : Smooth B.hom := inferInstanceAs (Smooth (V₀.ι ≫ R.toOver.hom))
  let : IsNoetherian B.left := gaussianCompactModel_openNoetherian R V₀
  let : MetrizableSpace (schemeComplexPoints B) := gaussianCompactModel_openMetrizable R V₀
  let : LocallyPathConnectedSpace (gaussianPrincipalTotalOpen Y g) :=
    (gaussianPrincipalTotalOpen Y g).isOpenEmbedding.locallyPathConnectedSpace
  let : StronglyLocallyContractibleSpace (gaussianPrincipalTotalOpen Y g) :=
    (gaussianPrincipalTotalOpen Y g).isOpenEmbedding.stronglyLocallyContractibleSpace
  let : MetrizableSpace (gaussianPrincipalTotalOpen Y g) :=
    (gaussianPrincipalTotalOpen Y g).isOpenEmbedding.isEmbedding.metrizableSpace
  let : LocallyPathConnectedSpace L :=
    ChartLocalContractible.locallyPathConnectedSpace_of_chartedSpace D.E.analyticModel D.E.analyticSpace
  let : StronglyLocallyContractibleSpace L :=
    ChartLocalContractible.stronglyLocallyContractibleSpace_of_chartedSpace D.E.analyticModel D.E.analyticSpace
  let : MetrizableSpace L := inferInstanceAs (MetrizableSpace D.E.analyticSpace)
  let : LocallyPathConnectedSpace C.openCurve := C.openEmbedding.locallyPathConnectedSpace
  let : StronglyLocallyContractibleSpace C.openCurve := C.openEmbedding.stronglyLocallyContractibleSpace
  let : MetrizableSpace C.openCurve := C.openEmbedding.isEmbedding.metrizableSpace
  let IX := injectiveResolution (constantRationalSheaf X)
  let IC := injectiveResolution (constantRationalSheaf C.openCurve)
  let IB := injectiveResolution (constantRationalSheaf L)
  have hn : 3 + 2 = TranscendenceDimension.schemeTranscendenceDimension R.toOver.hom :=
    hR.symm.trans R.complexDimension_eq_transcendenceDimension
  let u := gaussianCompactSurfaceDerivedAction Y g hg D Z F hk IX IC 3 hn w
  let β := gaussianCompactSurfaceCurveComparison g hg D IB
  refine ⟨u,⟨β,fun x => ?_⟩⟩
  exact gaussianCompactSurfaceAction_eq_compactCorrespondence Y g hg D Z F hk IX IC IB hR hF 3 hn w rfl x

#print axioms gaussianCompactHilbertAction

end
end MumfordUpstream.GaussianWeierstrassGraphComparison
