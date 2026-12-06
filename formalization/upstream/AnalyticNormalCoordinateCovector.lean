import MumfordUpstream.AnalyticChartUnitResidueMeridian
import OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic.Factorization
import OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic.FunctionDifferential
import OAI.AlgebraicGeometry.Comparison.Betti.IteratedCovectorDeterminant

/-! The evaluated derivative of a defining function that is literally
the normal coordinate has unit normal and zero tangential covectors. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open TopologicalSpace ContinuousAlternatingMap
open MumfordUpstream.LogarithmicMeridian
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic
open OAI.Analysis.DifferentialForms.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000

attribute [local instance] ComplexCharts.complexManifold_isRealSmooth
  Smooth.SymbolPointwise.tangentNormedGroup Smooth.SymbolPointwise.tangentNormedSpace

variable {A E : Type} [CommRing A] [Algebra ℂ A] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] (V : Opens (E × ℂ))
  (φ : A →ₐ[ℂ] C(V,ℂ))
  (hc : ∀ a, ContMDiff 𝓘(ℂ,E × ℂ) 𝓘(ℂ) ∞ (φ a))

private abbrev hs (a : A) := Holomorphic.contMDiff_real_of_complex (hc a)

theorem functionCovector_normalChart_eq (g : A) (hG : ∀ z : V, φ g z = z.val.2)
    (x : V) (v : E × ℂ) :
    Smooth.SymbolPointwise.functionCovector φ (hs V φ hc) g x
      (fun _ => (OpenEquivalence.openTangentEquiv x).symm v) = v.2 := by
  let f : C^∞⟮𝓘(ℂ,E × ℂ), V; 𝓘(ℂ), ℂ⟯ := ⟨φ g,hc g⟩
  have h := FunctionDifferential.holomorphicFunctionDifferential_coefficients f x (fun _ => v)
  have hEq : CoefficientMem.openCoefficientExtension V f =ᶠ[𝓝 (x : E × ℂ)]
      (fun z : E × ℂ => z.2) := by
    filter_upwards [V.isOpen.mem_nhds x.property] with z hz
    rw [CoefficientMem.openCoefficientExtension_apply V f ⟨z,hz⟩]
    exact hG ⟨z,hz⟩
  rw [DeRhamComplex.inclusion_differential,hEq.fderiv_eq] at h
  let L := ContinuousLinearMap.snd ℂ E ℂ
  exact h.trans (congrArg (fun a : (E × ℂ) →L[ℂ] ℂ => a v) (L.fderiv))

theorem chartMeridianNumerator_apply (z : E × ℂ) (v : Fin 1 → E × ℂ) :
    chartMeridianNumerator z v = (v 0).2 := by
  have h₀ : (ambientHorizontalExtension (0 : E [⋀^Fin 1]→L[ℂ] ℂ)) v = 0 := rfl
  change z.2 * ambientHorizontalExtension (0 : E [⋀^Fin 1]→L[ℂ] ℂ) v +
    ambientVerticalExtension (chartUnitResidue (E := E)) v = _
  rw [h₀,mul_zero,zero_add]
  simp [ambientVerticalExtension,ContinuousAlternatingMap.alternatizeUncurryFin_apply,
    ambientHorizontalExtension,chartUnitResidue]

theorem holomorphicFormMap_normalChart_symbol (g : A) (hG : ∀ z : V, φ g z = z.val.2) :
    Factorization.Smooth.holomorphicFormMap φ (hs V φ hc) hc 1
        (Algebraic.Forms.formSymbol A (Fin.cons 1 (fun _ : Fin 1 => g))) =
      analyticChartHolomorphicForm V 1 chartMeridianNumerator (chartMeridianNumerator_analytic V) := by
  apply HolomorphicPullback.inclusion_injective 1
  rw [analyticChartHolomorphicForm_inclusion]
  apply (OpenEquivalence.smoothOpenManifoldEquiv V 1).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  ext x v
  let w : Fin 1 → TangentSpace 𝓘(ℝ,E × ℂ) x := fun i => (OpenEquivalence.openTangentEquiv x).symm (v i)
  change Smooth.CochainMap.smoothFormMap φ (hs V φ hc) 1
      (Algebraic.Forms.formSymbol A (Fin.cons 1 (fun _ : Fin 1 => g))) x w =
    chartMeridianNumerator x.val v
  rw [Smooth.CochainMap.smoothFormMap_symbol,Smooth.SymbolPointwise.smoothSymbol_covectors,
    chartMeridianNumerator_apply]
  erw [IteratedCovectorDeterminant.Smooth.iteratedCovectorWedge_eq_det]
  change φ 1 x * _ = (v 0).2
  rw [map_one,ContinuousMap.one_apply,one_mul,Matrix.det_fin_one]
  exact functionCovector_normalChart_eq V φ hc g hG x (v 0)

#print axioms functionCovector_normalChart_eq
#print axioms holomorphicFormMap_normalChart_symbol

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
