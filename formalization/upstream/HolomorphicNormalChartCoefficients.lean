import MumfordUpstream.HolomorphicNormalChartPoincare
import OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic.CoefficientIndependence
import OAI.AlgebraicGeometry.Comparison.Betti.Pure.CovectorComplexTopology
import OAI.Analysis.SymmetricDomains.AnalyticNhdDifferentiableAffine

/-! Coefficients of the actual holomorphic de Rham complex on an open
coordinate domain, in complex alternating-map coordinates. -/

namespace MumfordUpstream.LogarithmicMeridian

open TopologicalSpace
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.Analysis.DifferentialForms.Manifold
open scoped ContDiff Manifold

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3400000

attribute [local instance] ComplexCharts.complexManifold_isRealSmooth

theorem analyticOnNhd_of_complex_biholomorphic_coordinates {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {U : Set E} (hU : IsOpen U) {f : E → F} (hf : DifferentiableOn ℂ f U) :
    AnalyticOnNhd ℂ f U := by
  let e := (Module.finBasis ℂ E).equivFunL
  let d := (Module.finBasis ℂ F).equivFunL
  let g := fun z => d (f (e.symm z))
  have hg : DifferentiableOn ℂ g (e.symm ⁻¹' U) :=
    d.differentiable.differentiableOn.comp (hf.comp e.symm.differentiable.differentiableOn (fun _ hx => hx))
      (fun _ _ => Set.mem_univ _)
  have ha := OAI.Release061.analyticOnNhd_of_differentiableOn_affine (hU.preimage e.symm.continuous) hg
  intro x hx
  have hxe : e x ∈ e.symm ⁻¹' U := by simpa only [Set.mem_preimage,e.symm_apply_apply] using hx
  have h : AnalyticAt ℂ (fun z => d.symm (g z)) (e x) :=
    (d.symm.analyticAt (g (e x))).comp (ha (e x) hxe)
  have hh : AnalyticAt ℂ (fun z => d.symm (g (e z))) x := h.comp (e.analyticAt x)
  simpa only [g,e.symm_apply_apply,d.symm_apply_apply] using hh

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]

/-- Every section of the native holomorphic complex of an actual open
comes from analytic complex alternating-map coefficients on that open. -/
theorem exists_analyticChartHolomorphicCoefficients (U : Opens E) (q : ℕ)
    (w : Holomorphic.DeRhamComplex.forms E U q) :
    ∃ a : E → (E [⋀^Fin q]→L[ℂ] ℂ), ∃ ha : AnalyticOnNhd ℂ a U,
      analyticChartHolomorphicForm U q a ha = w := by
  let δ := Pure.CovectorComplexTopology.Holomorphic.pureCovectorComplexIsometry E q
  let c := Holomorphic.CoefficientIndependence.openFormHolomorphicSectionFunctionEquiv U q w
  let L := δ.toContinuousLinearEquiv
  let a := fun x => L (Holomorphic.CoefficientMem.openCoefficientExtension U c.val x)
  let : FiniteDimensional ℂ (E [⋀^Fin q]→L[ℂ] ℂ) :=
    Pure.CovectorComplexTopology.Holomorphic.complexCovectors_finiteDimensional q
  have hc : ContDiffOn ℂ ∞ (Holomorphic.CoefficientMem.openCoefficientExtension U c.val) U := c.property
  have ha := analyticOnNhd_of_complex_biholomorphic_coordinates U.isOpen
    (L.differentiable.differentiableOn.comp (hc.differentiableOn (by simp)) (fun _ _ => Set.mem_univ _))
  refine ⟨a,ha,?_⟩
  apply Holomorphic.HolomorphicPullback.inclusion_injective q
  rw [analyticChartHolomorphicForm_inclusion]
  apply (OpenEquivalence.smoothOpenManifoldEquiv U q).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  apply OpenD.SmoothOpenForm.ext
  intro x
  change (L (Holomorphic.CoefficientMem.openCoefficientExtension U c.val x)).restrictScalars ℝ = _
  rw [Holomorphic.CoefficientMem.openCoefficientExtension_apply]
  exact Holomorphic.CoefficientIndependence.openFormHolomorphicSectionFunctionEquiv_apply q w x

#print axioms analyticOnNhd_of_complex_biholomorphic_coordinates
#print axioms exists_analyticChartHolomorphicCoefficients

end
end MumfordUpstream.LogarithmicMeridian
