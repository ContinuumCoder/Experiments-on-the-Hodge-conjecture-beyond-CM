import MumfordUpstream.HolomorphicExteriorImageRestriction

/-! A local scalar coefficient vanishing at a complex point gives
vanishing of the realized holomorphic form, including after pullback. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory Opposite
open OAI.AlgebraicGeometry.Comparison.Betti Open
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.Analysis.DifferentialForms.Manifold
open scoped ContDiff Manifold

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

attribute [local instance] ComplexCharts.complexManifold_isRealSmooth

theorem exteriorHolomorphicReadout_smul (X : Over complexBase) [IsIntegral X.left] [Smooth X.hom]
    (U : X.left.Opens) (q : ℕ) (a : Γ(X.left,U)) (w : exteriorForms X q (op U)) :
    exteriorHolomorphicReadout X U q (a • w) =
      Holomorphic.RegularSections.regularHolomorphicSectionMap X U a • exteriorHolomorphicReadout X U q w :=
  (Holomorphic.CoefficientLinearity.exteriorToHolomorphicFormMap X U q).map_smulₛₗ a w

theorem exteriorHolomorphicReadout_point_zero_of_linearCoordinate
    (X : Over complexBase) [IsIntegral X.left] [Smooth X.hom] (U : X.left.Opens) (q : ℕ)
    (e : exteriorForms X q (op U) ≃ₗ[Γ(X.left,U)] Γ(X.left,U)) (w : exteriorForms X q (op U))
    (x : AffineIsoEvaluation.analyticOpen X U) (h : AffineIsoEvaluation.sectionEvaluationOn X U (e w) x = 0) :
    Holomorphic.DeRhamComplex.inclusion (RegularSmoothness.NativeModel X) (AffineIsoEvaluation.analyticOpen X U) q
      (exteriorHolomorphicReadout X U q w) x = 0 := by
  let a := e w
  let v := e.symm (1 : Γ(X.left,U))
  have he : w = a • v := by
    apply e.injective
    rw [map_smul]
    change a = a * e (e.symm 1)
    rw [e.apply_symm_apply,mul_one]
  rw [he,exteriorHolomorphicReadout_smul]
  change (AffineIsoEvaluation.sectionEvaluationOn X U a x) •
    Holomorphic.DeRhamComplex.inclusion (RegularSmoothness.NativeModel X) (AffineIsoEvaluation.analyticOpen X U) q
      (exteriorHolomorphicReadout X U q v) x = 0
  rw [show AffineIsoEvaluation.sectionEvaluationOn X U a x = (0 : ℂ) from h]
  ext v
  change (0 : ℂ) * _ = 0
  exact zero_mul _

theorem holomorphicPullback_point_zero {E F M N : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℂ,F) ∞ N]
    (f : M → N) (hf : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ f) (q : ℕ)
    (w : Holomorphic.DeRhamComplex.forms F N q) (x : M)
    (h : Holomorphic.DeRhamComplex.inclusion F N q w (f x) = 0) :
    Holomorphic.DeRhamComplex.inclusion E M q (Holomorphic.HolomorphicPullback.pullback f hf q w) x = 0 := by
  rw [Holomorphic.HolomorphicPullback.pullback_inclusion,Algebra.SmoothManifoldForm.pullback_apply,h]
  ext v
  rfl

#print axioms exteriorHolomorphicReadout_point_zero_of_linearCoordinate
#print axioms holomorphicPullback_point_zero

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
