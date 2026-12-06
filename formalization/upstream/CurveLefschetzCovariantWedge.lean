import MumfordUpstream.BettiPushforward
import OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.KahlerFormParallel
import OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.ProjectiveCurvatureIntegration
import OAI.AlgebraicTopology.Kunneth.ManifoldWedge

/-! Covariant differentiation commutes with multiplication by the actual
Fubini–Study form in any projective chart. -/

namespace Mumford.Betti

open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.EuclideanMetric.CM.Construction
open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.KahlerFormParallel.CM.Construction
open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.WedgeCovariantDerivative.CM.Construction
open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.ProjectiveCurvatureIntegration.CM.Construction
open OAI.AlgebraicTopology.Kunneth.CovectorWedge.Constructions
open OAI.AlgebraicTopology.Kunneth.ManifoldWedge.Constructions
open OAI.AlgebraicTopology.Kunneth.WedgeAlgebra.Constructions
open OAI.Analysis.DifferentialForms.Manifold.Algebra
open OAI.Analysis.DifferentialForms.Manifold.Basic
open OAI.Analysis.HodgeTheory.Decomposition.CovectorConnection.Constructions
open OAI.Analysis.HodgeTheory.Decomposition.EuclideanForms.Constructions
open OAI.Analysis.HodgeTheory.Decomposition.ProjectiveCovectorConnection.Constructions
open scoped ContDiff

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- The chart wedge identity from `KahlerPowersParallel`, using just the
underlying chart and wedge operations. -/
theorem projectiveEuclideanChartForm_wedge (X : Variety)
    (e : OpenPartialHomeomorph X.analyticSpace X.analyticModel) {p q : ℕ}
    (a : SmoothManifoldForm X.analyticModel X.analyticSpace p)
    (b : SmoothManifoldForm X.analyticModel X.analyticSpace q) :
    euclideanChartForm X e (p + q) (manifoldWedge a b).val =
      fun z => covectorWedge (euclideanChartForm X e p a.val z) (euclideanChartForm X e q b.val z) := by
  funext z
  unfold euclideanChartForm
  dsimp only [manifoldWedge]
  rw [rawManifoldWedge_inChart]
  exact (covectorWedge_pullback _ _ _).symm

private theorem covariantDerivative_wedge_of_parallel_right {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {p q : ℕ}
    (Γ : E → E →L[ℝ] E →L[ℝ] E) {a : E → FormValue E p} {b : E → FormValue E q} {x : E}
    (ha : ContDiffAt ℝ 1 a x) (hb : ContDiffAt ℝ 1 b x)
    (hpb : covectorConnectionDerivative q Γ b x = 0) (u : E) :
    covectorConnectionDerivative (p + q) Γ (fun y => covectorWedge (a y) (b y)) x u =
      covectorWedge (covectorConnectionDerivative p Γ a x u) (b x) := by
  have hbp : fderiv ℝ b x u = covectorInfinitesimalAction q (Γ x u) (b x) :=
    sub_eq_zero.mp (congrArg (fun L : E →L[ℝ] FormValue E q => L u) hpb)
  rw [covectorConnectionDerivative_apply, covectorWedge_fderiv ha hb, hbp,
    covectorInfinitesimalAction_wedge, covectorConnectionDerivative_apply]
  have hsub (c d : FormValue E p) : covectorWedge (c - d) (b x) =
      covectorWedge c (b x) - covectorWedge d (b x) := by
    apply eq_sub_of_add_eq
    rw [← covectorWedge_add_left, sub_add_cancel]
  rw [hsub]
  abel

theorem projectiveCovariantDerivative_wedge_fubiniStudy (X : Variety)
    (e : OpenPartialHomeomorph X.analyticSpace X.analyticModel) (he : e ∈ atlas X.analyticModel X.analyticSpace)
    (n : ℕ) (a : SmoothManifoldForm X.analyticModel X.analyticSpace n)
    {x : varietyEuclideanModel X} (hx : x ∈ varietyEuclideanDomain X e) (u : varietyEuclideanModel X) :
    projectiveFormCovariantDerivative X e (n + 2) (manifoldWedge a (fubiniStudyClosedForm X).val) x u =
      covectorWedge (projectiveFormCovariantDerivative X e n a x u)
        (euclideanChartForm X e 2 (fubiniStudyClosedForm X).val.val x) := by
  let kform := (fubiniStudyClosedForm X).val
  have ha := (euclideanChartForm_smooth X e he n a).contDiffAt
    ((varietyEuclideanDomain X e).isOpen.mem_nhds hx)
  have hk := (euclideanChartForm_smooth X e he 2 kform).contDiffAt
    ((varietyEuclideanDomain X e).isOpen.mem_nhds hx)
  have hw : euclideanChartForm X e (n + 2) (manifoldWedge a kform).val =
      fun y => covectorWedge (euclideanChartForm X e n a.val y) (euclideanChartForm X e 2 kform.val y) :=
    projectiveEuclideanChartForm_wedge X e a kform
  unfold projectiveFormCovariantDerivative
  rw [hw]
  exact covariantDerivative_wedge_of_parallel_right _ (ha.of_le (by simp)) (hk.of_le (by simp))
    (fubiniStudyForm_parallel X e he hx) u

#print axioms projectiveCovariantDerivative_wedge_fubiniStudy

end
end Mumford.Betti
