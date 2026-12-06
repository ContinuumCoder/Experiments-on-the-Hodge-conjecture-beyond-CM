import MumfordUpstream.CurveLefschetzCovariantWedge

/-! Degree-cast normalization for left multiplication by the parallel
Fubini–Study form. -/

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
set_option maxRecDepth 3200

def fubiniStudyLeftWedge (X : Variety) {n : ℕ}
    (a : SmoothManifoldForm X.analyticModel X.analyticSpace n) :
    SmoothManifoldForm X.analyticModel X.analyticSpace (n+2) :=
  cast (congrArg (SmoothManifoldForm X.analyticModel X.analyticSpace) (Nat.add_comm 2 n))
    (manifoldWedge (fubiniStudyClosedForm X).val a)

private theorem covariantDerivative_wedge_of_parallel_left {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {p q : ℕ}
    (Γ : E → E →L[ℝ] E →L[ℝ] E) {a : E → FormValue E p} {b : E → FormValue E q} {x : E}
    (ha : ContDiffAt ℝ 1 a x) (hb : ContDiffAt ℝ 1 b x)
    (hpa : covectorConnectionDerivative p Γ a x = 0) (u : E) :
    covectorConnectionDerivative (p+q) Γ (fun y => covectorWedge (a y) (b y)) x u =
      covectorWedge (a x) (covectorConnectionDerivative q Γ b x u) := by
  have hap : fderiv ℝ a x u = covectorInfinitesimalAction p (Γ x u) (a x) :=
    sub_eq_zero.mp (congrArg (fun L : E →L[ℝ] FormValue E p => L u) hpa)
  rw [covectorConnectionDerivative_apply, covectorWedge_fderiv ha hb, hap,
    covectorInfinitesimalAction_wedge, covectorConnectionDerivative_apply]
  have hsub (c d : FormValue E q) : covectorWedge (a x) (c-d) =
      covectorWedge (a x) c - covectorWedge (a x) d := by
    apply eq_sub_of_add_eq
    rw [← covectorWedge_add_right, sub_add_cancel]
  rw [hsub]
  abel

private theorem projectiveCovariantDerivative_cast (X : Variety)
    (e : OpenPartialHomeomorph X.analyticSpace X.analyticModel) {p q : ℕ} (h : p=q)
    (a : SmoothManifoldForm X.analyticModel X.analyticSpace p)
    (x v : varietyEuclideanModel X) :
    projectiveFormCovariantDerivative X e q
      (cast (congrArg (SmoothManifoldForm X.analyticModel X.analyticSpace) h) a) x v =
      covectorDegreeCast h (projectiveFormCovariantDerivative X e p a x v) := by
  subst q
  rfl

theorem projectiveCovariantDerivative_fubiniStudyLeftWedge (X : Variety)
    (e : OpenPartialHomeomorph X.analyticSpace X.analyticModel) (he : e ∈ atlas X.analyticModel X.analyticSpace)
    (n : ℕ) (a : SmoothManifoldForm X.analyticModel X.analyticSpace n)
    {x : varietyEuclideanModel X} (hx : x ∈ varietyEuclideanDomain X e) (u : varietyEuclideanModel X) :
    projectiveFormCovariantDerivative X e (n+2) (fubiniStudyLeftWedge X a) x u =
      covectorDegreeCast (Nat.add_comm 2 n)
        (covectorWedge
          (euclideanChartForm X e 2 (fubiniStudyClosedForm X).val.val x)
          (projectiveFormCovariantDerivative X e n a x u)) := by
  unfold fubiniStudyLeftWedge
  rw [projectiveCovariantDerivative_cast X e (Nat.add_comm 2 n)]
  apply congrArg (covectorDegreeCast (Nat.add_comm 2 n))
  let w := (fubiniStudyClosedForm X).val
  have ha := (euclideanChartForm_smooth X e he n a).contDiffAt
    ((varietyEuclideanDomain X e).isOpen.mem_nhds hx)
  have hw := (euclideanChartForm_smooth X e he 2 w).contDiffAt
    ((varietyEuclideanDomain X e).isOpen.mem_nhds hx)
  unfold projectiveFormCovariantDerivative
  rw [projectiveEuclideanChartForm_wedge]
  exact covariantDerivative_wedge_of_parallel_left _ (hw.of_le (by simp)) (ha.of_le (by simp))
    (fubiniStudyForm_parallel X e he hx) u

theorem euclideanChartForm_fubiniStudyLeftWedge (X : Variety)
    (e : OpenPartialHomeomorph X.analyticSpace X.analyticModel) (n : ℕ)
    (a : SmoothManifoldForm X.analyticModel X.analyticSpace n) (x : varietyEuclideanModel X) :
    euclideanChartForm X e (n+2) (fubiniStudyLeftWedge X a).val x =
      covectorDegreeCast (Nat.add_comm 2 n)
        (covectorWedge (euclideanChartForm X e 2 (fubiniStudyClosedForm X).val.val x)
          (euclideanChartForm X e n a.val x)) := by
  have castChart {p q : ℕ} (h : p=q) (b : SmoothManifoldForm X.analyticModel X.analyticSpace p) :
      euclideanChartForm X e q
        (cast (congrArg (SmoothManifoldForm X.analyticModel X.analyticSpace) h) b).val x =
      covectorDegreeCast h (euclideanChartForm X e p b.val x) := by
    subst q
    rfl
  unfold fubiniStudyLeftWedge
  rw [castChart, projectiveEuclideanChartForm_wedge]

#print axioms projectiveCovariantDerivative_fubiniStudyLeftWedge
#print axioms euclideanChartForm_fubiniStudyLeftWedge

end
end Mumford.Betti
