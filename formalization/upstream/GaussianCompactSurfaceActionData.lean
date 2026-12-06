import MumfordUpstream.GaussianMarkedRestrictedFamily
import MumfordUpstream.CurveFiniteSurfaceCoverSum
import MumfordUpstream.RationalBettiOpenRestriction
import MumfordUpstream.CurveCorrespondence

/-! The compact curve surface action and the comparison with its
Betti correspondence on the unmarked smooth open. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open AlgebraicGeometry CategoryTheory TopologicalSpace Polynomial
open Mumford.Cubic Mumford.Betti
open Mumford.DeligneIntersectionComplex Mumford.DerivedOpenSupport
open Mumford.CurveDerivedPushforward
open MumfordUpstream.CyclicPeriodCompactCurve
open MumfordUpstream.CurveFiniteSurfaceLeray MumfordUpstream.RationalBettiOpenRestriction
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

local instance gaussianActionDataDerived (X : TopCat.{0}) :
    HasDerivedCategory (RationalSheaves X) := HasDerivedCategory.standard _

variable {p : IncidenceIndex → ℂ} (Y : GaussianQuotientFamily p) (g : ℂ[X])

private abbrev W := schemeComplexPointsFunctor.obj Y.W.toOver

abbrev gaussianCompactResolution := injectiveResolution (constantRationalSheaf (W Y))

private abbrev B := schemeComplexPointsFunctor.obj compactPeriodParameterLine
private abbrev V := gaussianPrincipalAnalyticParameter g
private abbrev S := gaussianPrincipalTotalSpace Y g
private abbrev T := gaussianPrincipalTotalOpen Y g
private abbrev f := gaussianAnalyticParameter Y
private abbrev f₀ := gaussianPrincipalRestrictedMap Y g
private abbrev K := directImageConstant (f₀ Y g)

variable [LocallyPathConnectedSpace (W Y)] [StronglyLocallyContractibleSpace (W Y)]
  [MetrizableSpace (W Y)] (J : InjectiveResolution (constantRationalSheaf (W Y)))

private abbrev α := (compactBettiSheafIso J 5).hom
private abbrev ρ := restrictCohomology (T Y g).inclusion' (T Y g).isOpenEmbedding 5
private abbrev C5 (X : TopCat.{0}) := rationalSheafCohomology X 5 (constantRationalSheaf X)
abbrev GaussianSurfaceCover := @CompactSurfaceCover B (V g)
private abbrev Cover := GaussianSurfaceCover g
private abbrev CoverImage (C : Cover g) :=
  directImageConstant (@CompactSurfaceCover.ν B (V g) C)

abbrev GaussianSurfaceAction (C : Cover g) :=
  (CoverImage g C)⟦(-4 : ℤ)⟧ ⟶ K Y g

def surfaceCoverAction (C : Cover g)
    (u : GaussianSurfaceAction Y g C) (z : C.cohomology) : C5 (S Y g) :=
  compactSurfaceCoverAction (f Y) C u z

def surfaceCorrespondenceAction (A : Variety) (Z : CurveCorrespondence A Y.W)
    (a : A.rationalCohomology 1) : C5 (S Y g) := ρ Y g (α Y J (Z.forward a))

end

end MumfordUpstream.GaussianWeierstrassGraphComparison
