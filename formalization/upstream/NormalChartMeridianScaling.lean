import MumfordUpstream.HolomorphicMeridianComparison
import MumfordUpstream.HolomorphicNormalChartPoincare

/-! The actual normal-chart logarithmic representative is the same
meridian used by ordinary Betti integration, with the literal period factor. -/

namespace MumfordUpstream.LogarithmicMeridian

open Filter ContinuousAlternatingMap TopologicalSpace
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.Analysis.DifferentialForms.Manifold
open scoped ContDiff Manifold

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3100000

attribute [local instance] ComplexCharts.complexManifold_isRealSmooth

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]

private abbrev Form (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (n : ℕ) :=
  E [⋀^Fin n]→L[ℂ] ℂ
private abbrev κ := 2 * (Real.pi : ℂ) * Complex.I
private abbrev normalOpen (U : Opens (E × ℂ)) := normalChartPuncturedOpen U

/-- Projection to the genuine punctured normal plane. -/
def normalCoordinateProjection (U : Opens (E × ℂ)) : normalOpen U → puncturedPlane :=
  fun z => ⟨z.val.2,z.property.2⟩

theorem normalCoordinateProjection_smooth (U : Opens (E × ℂ)) :
    ContMDiff 𝓘(ℂ,E × ℂ) 𝓘(ℂ,ℂ) ∞ (normalCoordinateProjection U) := by
  rw [← ContMDiff.subtypeVal_comp_iff]
  exact contDiff_snd.contMDiff.comp contMDiff_subtype_val

private theorem open_inclusion_derivative {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (U : Opens F) (x : U) :
    mfderiv 𝓘(ℝ,F) 𝓘(ℝ,F) (Subtype.val : U → F) x = ContinuousLinearMap.id ℝ F := by
  change mfderiv 𝓘(ℝ,F) 𝓘(ℝ,F) (chartAt F x) x = _
  rw [mfderiv_chartAt_eq_tangentCoordChange (mem_chart_source F x)]
  apply ContinuousLinearMap.ext
  intro ξ
  exact tangentCoordChange_self (I := 𝓘(ℝ,F)) (x := x) (z := x)
    (v := ξ) (mem_extChartAt_source x)

private theorem open_tangent_apply {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (U : Opens F) (x : U) (v : F) : OpenEquivalence.openTangentEquiv x v = v := by
  exact congrArg (fun b : F →L[ℝ] F => b v) (mfderiv_extChartAt_self (I := 𝓘(ℝ,F)) (x := x))

private theorem normalCoordinateProjection_mfderiv (U : Opens (E × ℂ)) (z : normalOpen U) :
    mfderiv 𝓘(ℝ,E × ℂ) 𝓘(ℝ,ℂ) (normalCoordinateProjection U) z = ContinuousLinearMap.snd ℝ E ℂ := by
  let f := normalCoordinateProjection U
  let g : E × ℂ →L[ℝ] ℂ := ContinuousLinearMap.snd ℝ E ℂ
  have hf₀ := Holomorphic.contMDiff_real_of_complex (normalCoordinateProjection_smooth U)
  have hf := hf₀.mdifferentiableAt (by simp) (x := z)
  have hu : ContMDiff 𝓘(ℝ,E × ℂ) 𝓘(ℝ,E × ℂ) ∞
      (Subtype.val : normalOpen U → E × ℂ) := contMDiff_subtype_val
  have hv : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ (Subtype.val : puncturedPlane → ℂ) := contMDiff_subtype_val
  have hg : MDifferentiableAt 𝓘(ℝ,E × ℂ) 𝓘(ℝ,ℂ) g z.val := g.differentiableAt.mdifferentiableAt
  have hl := mfderiv_comp z (hv.mdifferentiableAt (by simp)) hf
  have hr := mfderiv_comp z hg (hu.mdifferentiableAt (by simp))
  change mfderiv 𝓘(ℝ,E × ℂ) 𝓘(ℝ,ℂ)
    (g ∘ (Subtype.val : normalOpen U → E × ℂ)) z = _ at hl
  rw [hr,open_inclusion_derivative,open_inclusion_derivative] at hl
  have hh : fderiv ℝ g z.val = mfderiv 𝓘(ℝ,E × ℂ) 𝓘(ℝ,ℂ) (normalCoordinateProjection U) z := by
    simpa only [ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id, mfderiv_eq_fderiv] using! hl
  exact hh.symm.trans g.fderiv

private def residueValue (b : Form E 0) : ℂ := b (fun i => Fin.elim0 i)

private theorem normalConstantForm_apply (b : Form E 0) (z : E × ℂ) (v : Fin 1 → E × ℂ) :
    logarithmicFormOfCoefficients (0 : E × ℂ → Form E 1) (fun _ => b) z v =
      z.2⁻¹ * residueValue b * (v 0).2 := by
  have he : (Prod.fst ∘ Fin.tail v) = (fun i => Fin.elim0 i) :=
    funext (fun i => Fin.elim0 i)
  have hh : ambientHorizontalExtension (0 : Form E 1) v = 0 := rfl
  change ambientHorizontalExtension (0 : Form E 1) v + z.2⁻¹ * ambientVerticalExtension b v = _
  rw [hh,zero_add]
  simp [ambientVerticalExtension,ContinuousAlternatingMap.alternatizeUncurryFin_apply,
    ambientHorizontalExtension,he,residueValue]
  ring

/-- Under the native holomorphic-to-smooth inclusion, a constant
logarithmic residue multiplies the normalized Betti meridian by 2πi. -/
theorem analyticNormalConstantForm_eq_scaledMeridian (U : Opens (E × ℂ)) (b : Form E 0)
    (hb : AnalyticOnNhd ℂ (logarithmicFormOfCoefficients (0 : E × ℂ → Form E 1) (fun _ => b))
      (normalOpen U)) :
    Holomorphic.DeRhamComplex.inclusion (E × ℂ) (normalOpen U) 1
      (analyticChartHolomorphicForm (normalOpen U) 1
        (logarithmicFormOfCoefficients (0 : E × ℂ → Form E 1) (fun _ => b)) hb) =
    (κ * residueValue b) • (Algebra.SmoothManifoldForm.pullback
      (normalCoordinateProjection U) (Holomorphic.contMDiff_real_of_complex (normalCoordinateProjection_smooth U))
      normalizedLogarithmicForm.val) := by
  have hκ : κ ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  rw [analyticChartHolomorphicForm_inclusion]
  apply Algebra.SmoothManifoldForm.ext
  intro z
  ext v
  rw [OpenEquivalence.smoothOpenManifoldEquiv_apply,Algebra.SmoothManifoldForm.smul_apply,
    Algebra.SmoothManifoldForm.pullback_apply,ContinuousAlternatingMap.compContinuousLinearMap_apply]
  change logarithmicFormOfCoefficients (0 : E × ℂ → Form E 1) (fun _ => b) z.val
    (fun i => OpenEquivalence.openTangentEquiv z (v i)) =
    (κ * residueValue b) * ((normalizedLogarithmicForm.val (normalCoordinateProjection U z)).compContinuousLinearMap
      (mfderiv 𝓘(ℝ,E × ℂ) 𝓘(ℝ,ℂ) (normalCoordinateProjection U) z) v)
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,normalizedLogarithmicForm_apply,
    normalCoordinateProjection_mfderiv,open_tangent_apply]
  change logarithmicFormOfCoefficients (0 : E × ℂ → Form E 1) (fun _ => b) z.val
    (fun i => OpenEquivalence.openTangentEquiv z (v i)) =
    (κ * residueValue b) * (κ⁻¹ * z.val.2⁻¹ * (v 0).2)
  rw [normalConstantForm_apply,open_tangent_apply]
  field_simp

#print axioms analyticNormalConstantForm_eq_scaledMeridian

end
end MumfordUpstream.LogarithmicMeridian
