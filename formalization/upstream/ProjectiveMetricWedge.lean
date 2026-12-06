import OAI.AlgebraicTopology.Kunneth.ClosedManifoldWedge
import OAI.Analysis.HodgeTheory.Decomposition.ProjectiveFormMetric

/-! Coefficients of the normalized exterior product in a metric chart. -/

namespace Mumford.Betti

open OAI.AlgebraicGeometry.Foundations.Scheme.IntegralProjective
open OAI.AlgebraicTopology.Kunneth.ClosedManifoldWedge.Constructions
open OAI.AlgebraicTopology.Kunneth.CovectorWedge.Constructions
open OAI.AlgebraicTopology.Kunneth.ManifoldWedge.Constructions
open OAI.Analysis.DifferentialForms.Manifold.Algebra
open OAI.Analysis.DifferentialForms.Manifold.Basic
open OAI.Analysis.DifferentialForms.Manifold.ManifoldDeRham
open OAI.Analysis.HodgeTheory.Decomposition.ProjectiveFormMetric.Constructions

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4500
set_option maxHeartbeats 1800000

private theorem metricCoordinateForm_smul (X : IntegralProjectiveVariety)
    (e : OpenPartialHomeomorph X.analyticSpace X.analyticModel)
    (he : e ∈ atlas X.analyticModel X.analyticSpace) (y : X.analyticModel) (hy : y ∈ e.target)
    (n : ℕ) (c : ℂ) (f : FormValue X.analyticModel n) :
    metricCoordinateForm X e he y hy n (c • f) =
      c • metricCoordinateForm X e he y hy n f := by
  ext v
  rfl

theorem metricCoordinateForm_covectorWedge (X : IntegralProjectiveVariety)
    (e : OpenPartialHomeomorph X.analyticSpace X.analyticModel)
    (he : e ∈ atlas X.analyticModel X.analyticSpace) (y : X.analyticModel) (hy : y ∈ e.target)
    (p q : ℕ) (f : FormValue X.analyticModel p) (g : FormValue X.analyticModel q) :
    metricCoordinateForm X e he y hy (p+q) (covectorWedge f g) =
      covectorWedge (metricCoordinateForm X e he y hy p f)
        (metricCoordinateForm X e he y hy q g) :=
  (covectorWedge_pullback _ f g).symm

theorem metricCoordinateForm_closedWedge_smul (X : IntegralProjectiveVariety)
    (e : OpenPartialHomeomorph X.analyticSpace X.analyticModel)
    (he : e ∈ atlas X.analyticModel X.analyticSpace) (y : X.analyticModel) (hy : y ∈ e.target)
    (p q : ℕ) (c : ℂ)
    (a : manifoldClosedForms X.analyticModel X.analyticSpace p)
    (b : manifoldClosedForms X.analyticModel X.analyticSpace q) :
    metricCoordinateForm X e he y hy (p+q) ((c • closedManifoldWedge a b).val.val.inChart e y) =
      c • covectorWedge (metricCoordinateForm X e he y hy p (a.val.val.inChart e y))
        (metricCoordinateForm X e he y hy q (b.val.val.inChart e y)) := by
  change metricCoordinateForm X e he y hy (p+q)
    ((c • rawManifoldWedge a.val.val b.val.val).inChart e y) = _
  rw [RawManifoldForm.inChart_smul, rawManifoldWedge_inChart]
  change metricCoordinateForm X e he y hy (p+q)
    (c • covectorWedge (a.val.val.inChart e y) (b.val.val.inChart e y)) = _
  rw [metricCoordinateForm_smul, metricCoordinateForm_covectorWedge]

#print axioms metricCoordinateForm_covectorWedge
#print axioms metricCoordinateForm_closedWedge_smul

end
end Mumford.Betti
