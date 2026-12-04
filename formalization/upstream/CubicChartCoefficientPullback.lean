import MumfordUpstream.CubicChartTopCoefficient
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-! # The coefficient transformation for native holomorphic chart forms -/

namespace MumfordUpstream.CubicAmbientTopology

open TopologicalSpace
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.Analysis.DifferentialForms.Manifold
open scoped ContDiff Manifold

noncomputable section

attribute [local instance] OAI.Analysis.DifferentialForms.Manifold.ComplexCharts.complexManifold_isRealSmooth

abbrev holomorphicChartCoefficients (V : Opens AmbientModel) (p : ℕ)
    (form : Holomorphic.DeRhamComplex.forms AmbientModel V p) :=
  Holomorphic.CoefficientMem.formToHolomorphicCoefficients V p form

theorem holomorphicChartCoefficients_restrict {U V : Opens AmbientModel} (h : U ≤ V) (p : ℕ)
    (form : Holomorphic.DeRhamComplex.forms AmbientModel V p) (x : U) :
    (holomorphicChartCoefficients U p (holomorphicOpenRestriction h p form)).val x =
      (holomorphicChartCoefficients V p form).val (Opens.inclusion h x) :=
  congrArg (fun c : Holomorphic.CoefficientMem.holomorphicOpenCoefficients U p => c.val x)
    (Holomorphic.CoefficientRestriction.formToHolomorphicCoefficients_pullback h form)

theorem holomorphicChartCoefficients_function_smul (U : Opens AmbientModel) (p : ℕ)
    (f : C^∞⟮𝓘(ℂ, AmbientModel), U; 𝓘(ℂ), ℂ⟯) (form : Holomorphic.DeRhamComplex.forms AmbientModel U p) (x : U) :
    (holomorphicChartCoefficients U p (f • form)).val x = f x • (holomorphicChartCoefficients U p form).val x := by
  apply ContinuousAlternatingMap.ext
  intro v
  rfl

private theorem openTangent_mfderiv_comp {U V : Opens AmbientModel} (g : U → V)
    (hg : ContMDiff 𝓘(ℂ, AmbientModel) 𝓘(ℂ, AmbientModel) ∞ g)
    (f : AmbientModel → AmbientModel) (hfg : ∀ x : U, (g x).val = f x.val)
    (x : U) (hf : DifferentiableAt ℂ f x.val) :
    (OpenEquivalence.openTangentEquiv (g x)).toContinuousLinearMap.comp
      (mfderiv 𝓘(ℝ, AmbientModel) 𝓘(ℝ, AmbientModel) g x) =
      (fderiv ℝ f x.val).comp (OpenEquivalence.openTangentEquiv x).toContinuousLinearMap := by
  let I := 𝓘(ℝ, AmbientModel)
  let jU := (Subtype.val : U → AmbientModel)
  let jV := (Subtype.val : V → AmbientModel)
  have hU : ContMDiff I I ∞ jU := contMDiff_subtype_val
  have hV : ContMDiff I I ∞ jV := contMDiff_subtype_val
  have hgR : ContMDiff I I ∞ g :=
    OAI.Analysis.DifferentialForms.Manifold.Holomorphic.contMDiff_real_of_complex hg
  have h₁ := mfderiv_comp (I := I) (I' := I) (I'' := I) x
    (hV.mdifferentiable (by simp) (g x)) (hgR.mdifferentiable (by simp) x)
  have h₂ := mfderiv_comp (I := I) (I' := I) (I'' := I) x
    (g := f) (f := jU) (hf.restrictScalars ℝ).mdifferentiableAt (hU.mdifferentiable (by simp) x)
  have he : jV ∘ g = f ∘ jU := funext hfg
  rw [he, h₂, mfderiv_eq_fderiv] at h₁
  change (mfderiv I I jV (g x)).comp (mfderiv I I g x) = (fderiv ℝ f x.val).comp (mfderiv I I jU x)
  exact h₁.symm

/-- The coefficients use the ordinary derivative of the chart map. This
identifies native pullback with the coordinate transformation used in the volume calculation. -/
theorem holomorphicChartCoefficients_pullback {U V : Opens AmbientModel} (g : U → V)
    (hg : ContMDiff 𝓘(ℂ, AmbientModel) 𝓘(ℂ, AmbientModel) ∞ g)
    (f : AmbientModel → AmbientModel) (hfg : ∀ x : U, (g x).val = f x.val)
    (p : ℕ) (form : Holomorphic.DeRhamComplex.forms AmbientModel V p) (x : U)
    (hf : DifferentiableAt ℂ f x.val) (v : Fin p → AmbientModel) :
    (holomorphicChartCoefficients U p (Holomorphic.HolomorphicPullback.pullback g hg p form)).val x v =
      (holomorphicChartCoefficients V p form).val (g x) (fun i => fderiv ℝ f x.val (v i)) := by
  change (OpenEquivalence.smoothOpenManifoldEquiv U p).symm
      (Holomorphic.DeRhamComplex.inclusion AmbientModel U p
        (Holomorphic.HolomorphicPullback.pullback g hg p form)) x v = _
  rw [Holomorphic.HolomorphicPullback.pullback_inclusion, OpenEquivalence.smoothOpenManifoldEquiv_symm_apply,
    Algebra.SmoothManifoldForm.pullback_apply]
  let eU := OpenEquivalence.openTangentEquiv x
  let eV := OpenEquivalence.openTangentEquiv (g x)
  let D := mfderiv 𝓘(ℝ, AmbientModel) 𝓘(ℝ, AmbientModel) g x
  let yform := Holomorphic.DeRhamComplex.inclusion AmbientModel V p form (g x)
  change yform (fun i => D (eU.symm (v i))) = yform (fun i => eV.symm (fderiv ℝ f x.val (v i)))
  apply congrArg yform
  funext i
  apply eV.injective
  change (eV.toContinuousLinearMap.comp D) (eU.symm (v i)) = eV (eV.symm (fderiv ℝ f x.val (v i)))
  rw [show eV.toContinuousLinearMap.comp D = (fderiv ℝ f x.val).comp eU.toContinuousLinearMap from
    openTangent_mfderiv_comp g hg f hfg x hf]
  change fderiv ℝ f x.val (eU (eU.symm (v i))) = eV (eV.symm (fderiv ℝ f x.val (v i)))
  rw [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]

#print axioms holomorphicChartCoefficients_pullback

end

end MumfordUpstream.CubicAmbientTopology
