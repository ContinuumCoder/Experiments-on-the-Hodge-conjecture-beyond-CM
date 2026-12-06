import MumfordUpstream.HolomorphicNormalChartPoincare
import OAI.Analysis.DifferentialForms.Manifold.LocalNormedFormEquivalence

/-! Ordinary holomorphic pullback on coordinate opens, evaluated on
the underlying complex alternating forms. -/

namespace MumfordUpstream.LogarithmicMeridian

open TopologicalSpace ContinuousAlternatingMap
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.Analysis.DifferentialForms.Manifold
open scoped ContDiff Manifold

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

attribute [local instance] ComplexCharts.complexManifold_isRealSmooth

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [IsScalarTower ℝ ℂ F]

def coordinateOpenMap (f : E →L[ℂ] F) (U : Opens E) (V : Opens F)
    (h : Set.MapsTo f U V) (x : U) : V := ⟨f x.val,h x.property⟩

omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] in
theorem coordinateOpenMap_contMDiff (f : E →L[ℂ] F) (U : Opens E) (V : Opens F)
    (h : Set.MapsTo f U V) : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ (coordinateOpenMap f U V h) := by
  rw [← ContMDiff.subtypeVal_comp_iff]
  exact f.contDiff.contMDiff.comp contMDiff_subtype_val

private theorem coordinateOpenMap_tangent (f : E →L[ℂ] F) (U : Opens E) (V : Opens F)
    (h : Set.MapsTo f U V) (x : U) :
    (OpenEquivalence.openTangentEquiv (coordinateOpenMap f U V h x)).toContinuousLinearMap.comp
      (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) (coordinateOpenMap f U V h) x) =
    (f.restrictScalars ℝ).comp (OpenEquivalence.openTangentEquiv x).toContinuousLinearMap := by
  rw [LocalNormedFormEquivalence.openTangentEquiv_eq_intrinsic,
    LocalNormedFormEquivalence.openTangentEquiv_eq_intrinsic]
  let q := coordinateOpenMap f U V h
  let f' := f.restrictScalars ℝ
  change (mfderiv 𝓘(ℝ,F) 𝓘(ℝ,F) (Subtype.val : V → F) (q x)).comp
      (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) q x) =
    f'.comp (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (Subtype.val : U → E) x)
  have hq : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,F) q x :=
    (Holomorphic.contMDiff_real_of_complex (coordinateOpenMap_contMDiff f U V h)).mdifferentiableAt (by simp)
  have hV : MDifferentiableAt 𝓘(ℝ,F) 𝓘(ℝ,F) (Subtype.val : V → F) (q x) :=
    contMDiff_subtype_val.mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)
  have hU : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,E) (Subtype.val : U → E) x :=
    contMDiff_subtype_val.mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)
  have hF : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,F) f' x.val := f'.differentiableAt.mdifferentiableAt
  have hf : mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) f' x.val = f' := by
    first
    | rw [mfderiv_eq_fderiv,f'.fderiv]
      done
    | rw [mfderiv_eq_fderiv,f'.fderiv]
      rfl
  rw [← mfderiv_comp x hV hq, ← hf, ← mfderiv_comp x hF hU]
  rfl

theorem coordinateOpenMap_tangent_apply (f : E →L[ℂ] F) (U : Opens E) (V : Opens F)
    (h : Set.MapsTo f U V) (x : U) (v : E) :
    mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) (coordinateOpenMap f U V h) x
        ((OpenEquivalence.openTangentEquiv x).symm v) =
      (OpenEquivalence.openTangentEquiv (coordinateOpenMap f U V h x)).symm (f v) := by
  let a := OpenEquivalence.openTangentEquiv x
  let b := OpenEquivalence.openTangentEquiv (coordinateOpenMap f U V h x)
  apply b.injective
  have he := congrArg (fun L => L (a.symm v)) (coordinateOpenMap_tangent f U V h x)
  change b (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) (coordinateOpenMap f U V h) x (a.symm v)) = f (a (a.symm v)) at he
  rw [a.apply_symm_apply] at he
  exact he.trans (b.apply_symm_apply (f v)).symm

/-- A continuous complex-linear coordinate map acts by the usual
multilinear pullback on the native holomorphic forms. -/
theorem analyticChartHolomorphicForm_pullback_linear (f : E →L[ℂ] F)
    (U : Opens E) (V : Opens F) (h : Set.MapsTo f U V) (q : ℕ)
    (a : F → F [⋀^Fin q]→L[ℂ] ℂ) (ha : AnalyticOnNhd ℂ a V) :
    let b := fun x => (a (f x)).compContinuousLinearMap f
    let hb : AnalyticOnNhd ℂ b U := fun x hx => by
      have h' : AnalyticAt ℂ (fun z => (a z).compContinuousLinearMap f) (f x) :=
        ((ContinuousAlternatingMap.compContinuousLinearMapCLM f).analyticAt (a (f x))).comp (ha (f x) (h hx))
      exact h'.comp (f.analyticAt x)
    Holomorphic.HolomorphicPullback.pullback (coordinateOpenMap f U V h) (coordinateOpenMap_contMDiff f U V h)
        q (analyticChartHolomorphicForm V q a ha) = analyticChartHolomorphicForm U q b hb := by
  intro b hb
  apply Holomorphic.HolomorphicPullback.inclusion_injective q
  rw [Holomorphic.HolomorphicPullback.pullback_inclusion,analyticChartHolomorphicForm_inclusion,
    analyticChartHolomorphicForm_inclusion]
  apply Algebra.SmoothManifoldForm.ext
  intro x
  rw [Algebra.SmoothManifoldForm.pullback_apply,OpenEquivalence.smoothOpenManifoldEquiv_apply,
    OpenEquivalence.smoothOpenManifoldEquiv_apply]
  ext v
  apply congrArg (a (f x))
  funext i
  exact congrArg (fun L => L (v i)) (coordinateOpenMap_tangent f U V h x)

#print axioms analyticChartHolomorphicForm_pullback_linear
#print axioms coordinateOpenMap_tangent_apply

end
end MumfordUpstream.LogarithmicMeridian
