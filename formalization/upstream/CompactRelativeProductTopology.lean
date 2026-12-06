import MumfordUpstream.CompactSchemeCartesianPoints
import MumfordUpstream.CurveSmoothRelativeProductModel
import MumfordUpstream.CartesianOpenRestriction

/-! The compact relative product and the ordinary analytic topology on
its open restriction. -/

namespace MumfordUpstream.CurveSmoothRelativeProductModel

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open Mumford.Betti Mumford.FiberBettiStalk Mumford.GeometricCorrespondences
open MumfordUpstream.RationalDirectImageOpenBaseChange
open OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Cycles.Functoriality.AnalyticRestriction.Construction

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000

private abbrev CS := Over (Spec (.of ℂ))
private abbrev top := schemeComplexPointsFunctor.obj
private abbrev map {X Y : CS} (f : X ⟶ Y) := schemeComplexPointsFunctor.map f

variable {S : CS} [IsSeparated S.hom] {E X : Mumford.Betti.Variety}
  (a : E.toOver ⟶ S) (f : X.toOver ⟶ S)

/-- The compact relative product is projective as the closed fibre
product inside the Segre product. -/
def relativeProductProjectivePresentation :
    Foundations.Scheme.SmoothProjective.ProjectivePresentation (relativeProduct a f).left
      (relativeProduct a f).hom := by
  let P := (nativeProduct E X).presentation.projective
  let i := relativeInclusion a f
  exact ⟨P.ambientDimension,i.left ≫ P.embedding,by
    let : IsClosedImmersion P.embedding := P.closedImmersion
    infer_instance,by
    rw [Category.assoc,P.over_base]
    exact i.w⟩

theorem relativeProduct_cartesianComplexPoints :
    Nonempty (CartesianFibreSquare (map f) (map (relativeFirst a f))
      (map (relativeSecond a f)) (map a)) := by
  let : CompactSpace (top (relativeProduct a f)) :=
    (relativeProductProjectivePresentation a f).compactSpace_complexPoints
  let : T2Space (top E.toOver) := E.presentation.projective.t2Space_complexPoints
  let : T2Space (top X.toOver) := X.presentation.projective.t2Space_complexPoints
  apply complexPoints_cartesianSquare_of_compact
  exact (IsPullback.of_hasPullback a.left f.left).flip

omit [IsSeparated S.hom] in
theorem relativeProductAnalyticSquare :
    map (relativeSecond a f) ≫ map f = map (relativeFirst a f) ≫ map a := by
  rw [← schemeComplexPointsFunctor.map_comp, ← schemeComplexPointsFunctor.map_comp, relative_over]

variable (U : Opens (top S))

abbrev relativeProductOpenParameter := (Opens.map (map a)).obj U

theorem relativeProductOpen_cartesianComplexPoints :
    Nonempty (CartesianFibreSquare
      (restrictedMap (map f) U)
      (restrictedMap (map (relativeFirst a f)) (relativeProductOpenParameter a U))
      (totalMapOnOpens (relativeProductAnalyticSquare a f) (le_refl (relativeProductOpenParameter a U)))
      (baseMapOnOpens (b := map a) (le_refl (relativeProductOpenParameter a U)))) := by
  obtain ⟨D⟩ := relativeProduct_cartesianComplexPoints a f
  exact ⟨D.restrictOpens (relativeProductAnalyticSquare a f)
    (le_refl (relativeProductOpenParameter a U))⟩

#print axioms relativeProductOpen_cartesianComplexPoints

end

end MumfordUpstream.CurveSmoothRelativeProductModel
