import MumfordUpstream.ClosedSNCColumnConstants
import MumfordUpstream.ClosedCechTopologicalProjection

/-! Naturality of the closed Čech projections on the smooth compact
components of the strata. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open AlgebraicGeometry CategoryTheory Opposite Set TopologicalSpace
open Mumford.Betti
open OAI.AlgebraicGeometry.Foundations.Scheme.SmoothProjective
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.IntersectionTheory.ProjectionFormula.Component
open MumfordUpstream.ClosedProjectiveDeRhamColumn
open MumfordUpstream.ProjectiveClosedRotationCodifferential
open Mumford.ClosedCechLocalSections Mumford.ClosedCechCoface

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000

private abbrev CS := Over OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace.complexBase

variable {U : CS} {W : Variety} {j : U ⟶ W.toOver} (D : CompactSNCBoundary W j)

private theorem tupleMapsToClosed (n : ℕ) (t : D.Tuple (.mk n))
    (i : irreducibleComponents (D.tupleStratum t).carrier)
    (y : ((D.tupleStratum t).componentVariety i).analyticSpace) :
    componentPointsMap (D.tupleAmbient t) i y ∈ intersection D.closedComponent t :=
  (D.closedComponentSectionPoint n t i ⊤ ⟨y,trivial⟩).property.2

private theorem cechComponentPart_eq_projection (n : ℕ) (t : D.Tuple (.mk n))
    (i : irreducibleComponents (D.tupleStratum t).carrier) :
    D.cechComponentPart n t i = Mumford.ClosedCechTopologicalProjection.projection D.closedComponent t
      (componentPointsMap (D.tupleAmbient t) i) (tupleMapsToClosed D n t i) := by
  apply Mumford.ComplexSheafComposition.eq_of_apply
  intro O a
  rw [D.cechComponentPart_apply n t i O.unop,
    Mumford.ClosedCechTopologicalProjection.projection_apply]
  apply LocallyConstant.ext
  intro x
  rfl

private abbrev componentTopArrow {P Q : SmoothProjectivePresentation} (f : P.toOver ⟶ Q.toOver)
    (i : irreducibleComponents P.carrier) :
    TopCat.of (P.componentVariety i).analyticSpace ⟶ TopCat.of (Q.componentVariety (imageComponent f i)).analyticSpace :=
  schemeComplexPointsFunctor.map (componentMorphism f i)

private theorem componentTopArrow_over {P Q : SmoothProjectivePresentation} (f : P.toOver ⟶ Q.toOver)
    (p : P.toOver ⟶ W.toOver) (q : Q.toOver ⟶ W.toOver) (h : f ≫ q = p)
    (i : irreducibleComponents P.carrier) :
    componentTopArrow f i ≫ componentPointsMap q (imageComponent f i) = componentPointsMap p i := by
  apply TopCat.ext
  intro x
  exact componentOpenMap_over f p q h i ⊤ ⟨x,trivial⟩

private theorem componentPullback_eq_topological {P Q : SmoothProjectivePresentation}
    (f : P.toOver ⟶ Q.toOver) (p : P.toOver ⟶ W.toOver) (q : Q.toOver ⟶ W.toOver) (h : f ≫ q = p)
    (i : irreducibleComponents P.carrier) :
    componentConstantPullback f p q h i =
      Mumford.ClosedCechTopologicalProjection.pullbackOver (componentPointsMap q (imageComponent f i))
        (componentPointsMap p i) (componentTopArrow f i) (componentTopArrow_over f p q h i) := rfl

theorem CompactSNCBoundary.cechComponentPart_natural (m n : ℕ) (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n)
    (t : D.Tuple (.mk n)) (i : irreducibleComponents (D.tupleStratum t).carrier) :
    D.cechComponentPart m (t ∘ f.toOrderHom) (imageComponent (D.tupleFace f t) i) ≫
      componentConstantPullback (D.tupleFace f t) (D.tupleAmbient t) (D.tupleAmbient (t ∘ f.toOrderHom))
        (D.tupleFace_ambient f t) i =
    coface D.closedComponent f.toOrderHom ≫ D.cechComponentPart n t i := by
  rw [cechComponentPart_eq_projection D m, cechComponentPart_eq_projection D n, componentPullback_eq_topological]
  exact Mumford.ClosedCechTopologicalProjection.projection_coface D.closedComponent f.toOrderHom t _ _ _ _ _ _

#print axioms CompactSNCBoundary.cechComponentPart_natural

end
end MumfordUpstream.GaussianWeierstrassGraphComparison
