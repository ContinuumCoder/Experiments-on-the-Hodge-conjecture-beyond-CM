import MumfordUpstream.CubicAnalyticPoleVolumeCoefficients
import OAI.AlgebraicGeometry.Comparison.Betti.Pure.CovectorExteriorEquiv

/-! # Reconstruction in the local affine volume frame -/

namespace MumfordUpstream.CubicAmbientTopology

open TopologicalSpace
open OAI.Analysis.DifferentialForms.Manifold
open OAI.AlgebraicGeometry.Comparison.Betti
open CubicAnalyticPoleVolumeFrame

noncomputable section

set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

private abbrev FourForms (U : Opens AmbientModel) :=
  Holomorphic.DeRhamComplex.forms AmbientModel U 4

private abbrev coefficients (U : Opens AmbientModel) (a : FourForms U) :=
  Holomorphic.CoefficientMem.formToHolomorphicCoefficients U 4 a

private abbrev PureFour := Bidegree.pureBidegreeSubmodule AmbientModel 4 0

private def pureVolumeContractionLinear (e : Module.Basis (Fin 5) ℂ AmbientModel) :
    AmbientModel →ₗ[ℂ] PureFour := by
  let A := exteriorPower.alternatingMapLinearEquiv (R := ℂ) (n := 4) (M := AmbientModel) (N := ℂ)
  let P := Pure.CovectorExteriorEquiv.Holomorphic.pureCovectorExteriorDualEquiv AmbientModel 4
  exact (((volumeContraction e).trans A).trans P.symm).toLinearMap

private def pureVolumeContraction (e : Module.Basis (Fin 5) ℂ AmbientModel) :
    AmbientModel →L[ℂ] PureFour :=
  LinearMap.toContinuousLinearMap (𝕜 := ℂ) (E := AmbientModel) (F' := PureFour)
    (pureVolumeContractionLinear e)

private theorem pureVolumeContraction_eval (e : Module.Basis (Fin 5) ℂ AmbientModel)
    (v : AmbientModel) (t : Fin 4 → AmbientModel) :
    (pureVolumeContraction e v).val t = e.det (Fin.cons v t) := by
  let P := Pure.CovectorExteriorEquiv.Holomorphic.pureCovectorExteriorDualEquiv AmbientModel 4
  let A := exteriorPower.alternatingMapLinearEquiv (R := ℂ) (n := 4) (M := AmbientModel) (N := ℂ)
  have h₀ : P (pureVolumeContraction e v) = A (volumeContraction e v) := by
    change P (P.symm (A (volumeContraction e v))) = _
    exact P.apply_symm_apply (A (volumeContraction e v))
  have h := congrArg (fun g : Module.Dual ℂ (⋀[ℂ]^4 AmbientModel) => g (exteriorPower.ιMulti ℂ 4 t)) h₀
  change exteriorPower.alternatingMapLinearEquiv
      ((Pure.CovectorComplexEquiv.Holomorphic.pureCovectorComplexEquiv AmbientModel 4
        (pureVolumeContraction e v)).toAlternatingMap) (exteriorPower.ιMulti ℂ 4 t) =
    exteriorPower.alternatingMapLinearEquiv (volumeContraction e v) (exteriorPower.ιMulti ℂ 4 t) at h
  rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
    exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, volumeContraction_apply] at h
  exact h

/-- Reconstruction of an actual analytic numerator from a holomorphic
vector field in an affine volume frame. -/
def numeratorFromVolumeDual (e : Module.Basis (Fin 5) ℂ AmbientModel) (U : Opens AmbientModel)
    (v : Holomorphic.CoefficientMem.holomorphicSections U AmbientModel) : FourForms U :=
  Holomorphic.CoefficientMem.holomorphicCoefficientsEquivForms U 4
    ((Holomorphic.FunctionPure.holomorphicPureSectionEquiv U 4).symm
      (Holomorphic.CoefficientMem.holomorphicSectionMap U (pureVolumeContraction e) v))

theorem numeratorFromVolumeDual_evaluation (e : Module.Basis (Fin 5) ℂ AmbientModel) (U : Opens AmbientModel)
    (v : Holomorphic.CoefficientMem.holomorphicSections U AmbientModel) (x : U) (t : Fin 4 → AmbientModel) :
    (coefficients U (numeratorFromVolumeDual e U v)).val x t = e.det (Fin.cons (v.val x) t) := by
  let w := (Holomorphic.FunctionPure.holomorphicPureSectionEquiv U 4).symm
    (Holomorphic.CoefficientMem.holomorphicSectionMap U (pureVolumeContraction e) v)
  change ((Holomorphic.CoefficientMem.holomorphicCoefficientsEquivForms U 4).symm
    (Holomorphic.CoefficientMem.holomorphicCoefficientsEquivForms U 4 w)).val x t = _
  rw [LinearEquiv.symm_apply_apply]
  exact pureVolumeContraction_eval e (v.val x) t

theorem numeratorFromVolumeDual_roundtrip (e : Module.Basis (Fin 5) ℂ AmbientModel) (U : Opens AmbientModel)
    (z : FourForms U) :
    numeratorFromVolumeDual e U (volumeDualSection e U z) = z := by
  apply (Holomorphic.CoefficientMem.holomorphicCoefficientsEquivForms U 4).symm.injective
  apply Subtype.ext
  funext x
  apply ContinuousAlternatingMap.ext
  intro t
  exact (numeratorFromVolumeDual_evaluation e U (volumeDualSection e U z) x t).trans
    (volumeDualSection_evaluation e U z x t).symm

theorem volumeDualSection_roundtrip (e : Module.Basis (Fin 5) ℂ AmbientModel) (U : Opens AmbientModel)
    (v : Holomorphic.CoefficientMem.holomorphicSections U AmbientModel) :
    volumeDualSection e U (numeratorFromVolumeDual e U v) = v := by
  apply Subtype.ext
  funext x
  apply (volumeContraction e).injective
  apply AlternatingMap.ext
  intro t
  change e.det (Fin.cons ((volumeDualSection e U (numeratorFromVolumeDual e U v)).val x) t) =
    e.det (Fin.cons (v.val x) t)
  rw [← volumeDualSection_evaluation, numeratorFromVolumeDual_evaluation]

/-- Contraction with a fixed affine volume gives an additive
identification of genuine holomorphic sections. -/
def volumeDualSectionEquiv (e : Module.Basis (Fin 5) ℂ AmbientModel) (U : Opens AmbientModel) :
    FourForms U ≃+ Holomorphic.CoefficientMem.holomorphicSections U AmbientModel where
  toFun := volumeDualSection e U
  invFun := numeratorFromVolumeDual e U
  left_inv := numeratorFromVolumeDual_roundtrip e U
  right_inv := volumeDualSection_roundtrip e U
  map_add' f g := by
    apply Subtype.ext
    funext x
    apply (volumeContraction e).injective
    apply AlternatingMap.ext
    intro t
    change volumeContraction e ((volumeDualSection e U (f + g)).val x) t =
      volumeContraction e ((volumeDualSection e U f).val x + (volumeDualSection e U g).val x) t
    rw [(volumeContraction e).map_add]
    simp only [volumeContraction_apply, AlternatingMap.add_apply, ← volumeDualSection_evaluation]
    have h : coefficients U (f + g) = coefficients U f + coefficients U g :=
      ((Holomorphic.CoefficientMem.holomorphicCoefficientsEquivForms U 4).symm).map_add f g
    exact congrArg (fun w : Holomorphic.CoefficientMem.holomorphicOpenCoefficients U 4 =>
      w.val x t) h

#print axioms numeratorFromVolumeDual_roundtrip
#print axioms volumeDualSection_roundtrip
#print axioms volumeDualSectionEquiv

end

end MumfordUpstream.CubicAmbientTopology
