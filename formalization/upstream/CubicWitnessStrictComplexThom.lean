import MumfordUpstream.CubicWitnessStrictThom
import MumfordUpstream.CubicWitnessStrictHodgeModel
import MumfordUpstream.CubicWitnessComplexStrictLift
import OAI.AlgebraicGeometry.ComplexMultiplication.CohomologyBaseChange
import OAI.AlgebraicTopology.Kunneth.ProjectiveFinitenessLe

/-! The complex Thom comparison is obtained by extension of coefficients
from the native rational Thom isomorphism. The actual strict-support lift
therefore gives a linear lift in ordinary complex Betti cohomology. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open CubicAmbientTopology CubicProjectiveTopology CubicIntrinsicOddComplement
open RelativeBettiCoefficientExtension
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicTopology.Cohomology.Singular.Basic
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open OAI.AlgebraicGeometry.ComplexMultiplication.CohomologyBaseChange.CM
open OAI.AlgebraicTopology.Kunneth.ProjectiveFinitenessLe.Construction.ProjectiveFiniteness
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3300000
set_option maxRecDepth 12000

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)

private abbrev σ := witnessStrictStructure h₀ h₁ hA hdet D hD
private abbrev X := TopCat.of (schemeComplexPoints (witnessGlobalStrictTransformOver h₀ h₁ hA hdet D hD))
private abbrev Y := TopCat.of (schemeComplexPoints (witnessCompactModificationOver h₀ h₁ hA hdet D hD))
private abbrev B := witnessGlobalStrictComplement h₀ h₁ hA hdet D hD
private abbrev C (K : Type) [Field K] := singularCohomology (ModuleCat.of K K) (X h₀ h₁ hA hdet D hD) 4
private abbrev R (K : Type) [Field K] := relativeSingularCohomology (ModuleCat.of K K)
    (Y h₀ h₁ hA hdet D hD) (B h₀ h₁ hA hdet D hD) 6

private theorem strictRationalCohomology_finite (hS : Smooth (σ h₀ h₁ hA hdet D hD)) :
    Module.Finite ℚ (C h₀ h₁ hA hdet D hD ℚ) := by
  let V := witnessStrictIntegralProjective h₀ h₁ hA hdet D hD
    (Classical.choice CubicAmbientScroll.cubicAmbient_projectivePresentation) hS
  let E := witnessStrictCohomologyHodgeModelIso h₀ h₁ hA hdet D hD 4
  have : Module.Finite ℚ (singularCohomology (ModuleCat.of ℚ ℚ)
      (TopCat.of (schemeComplexPoints (Over.mk (σ h₀ h₁ hA hdet D hD)))) 4) :=
    integralProjective_cohomology_finite V 4
  exact Module.Finite.of_injective E.toLinearEquiv.toLinearMap E.toLinearEquiv.injective

private def absoluteCoefficientEquiv (hS : Smooth (σ h₀ h₁ hA hdet D hD)) :
    (ℂ ⊗[ℚ] C h₀ h₁ hA hdet D hD ℚ) ≃ₗ[ℂ] C h₀ h₁ hA hdet D hD ℂ := by
  let : Module.Finite ℚ (C h₀ h₁ hA hdet D hD ℚ) := strictRationalCohomology_finite h₀ h₁ hA hdet D hD hS
  exact singularCohomologyComplexificationEquiv (X h₀ h₁ hA hdet D hD) 4

private def supportedCoefficientEquiv (hS : Smooth (σ h₀ h₁ hA hdet D hD)) :
    (ℂ ⊗[ℚ] R h₀ h₁ hA hdet D hD ℚ) ≃ₗ[ℂ] R h₀ h₁ hA hdet D hD ℂ := by
  let : Module.Finite ℚ (C h₀ h₁ hA hdet D hD ℚ) := strictRationalCohomology_finite h₀ h₁ hA hdet D hD hS
  let e := (witnessStrictThomIso h₀ h₁ hA hdet D hD hS).toLinearEquiv
  let : Module.Finite ℚ (R h₀ h₁ hA hdet D hD ℚ) := Module.Finite.of_surjective e.toLinearMap e.surjective
  exact relativeCohomologyCoefficientEquiv ℂ (Y h₀ h₁ hA hdet D hD) (B h₀ h₁ hA hdet D hD) 6

/-- Extension of the native rational Thom map to the ordinary and supported
Betti groups with complex coefficients. -/
def witnessStrictComplexThomIso (hS : Smooth (σ h₀ h₁ hA hdet D hD)) :
    C h₀ h₁ hA hdet D hD ℂ ≃ₗ[ℂ] R h₀ h₁ hA hdet D hD ℂ :=
  let e := (witnessStrictThomIso h₀ h₁ hA hdet D hD hS).toLinearEquiv
  (absoluteCoefficientEquiv h₀ h₁ hA hdet D hD hS).symm.trans
    ((LinearEquiv.baseChange ℚ ℂ _ _ e).trans (supportedCoefficientEquiv h₀ h₁ hA hdet D hD hS))

theorem witnessStrictComplexThomIso_coefficient (hS : Smooth (σ h₀ h₁ hA hdet D hD))
    (u : ℂ ⊗[ℚ] C h₀ h₁ hA hdet D hD ℚ) :
    witnessStrictComplexThomIso h₀ h₁ hA hdet D hD hS
      (singularCohomologyComplexification (X h₀ h₁ hA hdet D hD) 4 u) =
    relativeCohomologyCoefficientMap ℂ (Y h₀ h₁ hA hdet D hD) (B h₀ h₁ hA hdet D hD) 6
      ((LinearEquiv.baseChange ℚ ℂ _ _ (witnessStrictThomIso h₀ h₁ hA hdet D hD hS).toLinearEquiv) u) := by
  let e := absoluteCoefficientEquiv h₀ h₁ hA hdet D hD hS
  let q := LinearEquiv.baseChange ℚ ℂ _ _ (witnessStrictThomIso h₀ h₁ hA hdet D hD hS).toLinearEquiv
  let z := supportedCoefficientEquiv h₀ h₁ hA hdet D hD hS
  change z (q (e.symm (e u))) = z (q u)
  rw [e.symm_apply_apply]

/-- The actual complex intersection classes lift linearly to ordinary Betti
cohomology of the same integral smooth projective strict divisor. -/
theorem exists_witnessStrictComplexOrdinaryLift (hS : Smooth (σ h₀ h₁ hA hdet D hD)) :
    let W := Y h₀ h₁ hA hdet D hD
    let O := (ambientComplement : Set ambientTop)
    let r := witnessCompactModificationAnalyticProjection h₀ h₁ hA hdet D hD
    let a := relativeSingularCohomologyMap (ModuleCat.of ℂ ℂ) (𝟙 W) (A := r ⁻¹' O) (B := B h₀ h₁ hA hdet D hD)
      (fun _ hy => compactProjection_complement h₀ h₁ hA hdet D hD hy) 6
    let b := relativeSingularCohomologyMap (ModuleCat.of ℂ ℂ) r (A := r ⁻¹' O) (B := O) (fun _ hy => hy) 6
    ∃ L : ComplexWitnessIH4 →ₗ[ℂ] C h₀ h₁ hA hdet D hD ℂ,
      a.hom.comp ((witnessStrictComplexThomIso h₀ h₁ hA hdet D hD hS).toLinearMap.comp L) =
        b.hom.comp compactIntrinsicComplexIH4ToRelative := by
  obtain ⟨L,hL⟩ := exists_witnessComplexStrictLinearLift h₀ h₁ hA hdet D hD
  let e := witnessStrictComplexThomIso h₀ h₁ hA hdet D hD hS
  refine ⟨e.symm.toLinearMap.comp L,?_⟩
  apply LinearMap.ext
  intro x
  have he : (witnessStrictComplexThomIso h₀ h₁ hA hdet D hD hS).toLinearMap
      (e.symm.toLinearMap (L x)) = L x := e.apply_symm_apply _
  simp only [LinearMap.comp_apply, he]
  exact LinearMap.congr_fun hL x

/-- The same lift, expressed in the exact Betti space of the filtered
algebraic de Rham comparison. -/
theorem exists_witnessStrictComplexHodgeModelLift (hS : Smooth (σ h₀ h₁ hA hdet D hD)) :
    let W := Y h₀ h₁ hA hdet D hD
    let O := (ambientComplement : Set ambientTop)
    let r := witnessCompactModificationAnalyticProjection h₀ h₁ hA hdet D hD
    let a := relativeSingularCohomologyMap (ModuleCat.of ℂ ℂ) (𝟙 W) (A := r ⁻¹' O) (B := B h₀ h₁ hA hdet D hD)
      (fun _ hy => compactProjection_complement h₀ h₁ hA hdet D hD hy) 6
    let b := relativeSingularCohomologyMap (ModuleCat.of ℂ ℂ) r (A := r ⁻¹' O) (B := O) (fun _ hy => hy) 6
    let e := witnessStrictComplexHodgeBettiEquiv h₀ h₁ hA hdet D hD 4
    ∃ L : ComplexWitnessIH4 →ₗ[ℂ] OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.Sheaves.betti
      (Over.mk (σ h₀ h₁ hA hdet D hD)) 4,
      a.hom.comp ((witnessStrictComplexThomIso h₀ h₁ hA hdet D hD hS).toLinearMap.comp
        (e.symm.toLinearMap.comp L)) = b.hom.comp compactIntrinsicComplexIH4ToRelative := by
  obtain ⟨L,hL⟩ := exists_witnessStrictComplexOrdinaryLift h₀ h₁ hA hdet D hD hS
  let e := witnessStrictComplexHodgeBettiEquiv h₀ h₁ hA hdet D hD 4
  refine ⟨e.toLinearMap.comp L, ?_⟩
  apply LinearMap.ext
  intro x
  have he : (witnessStrictComplexHodgeBettiEquiv h₀ h₁ hA hdet D hD 4).symm.toLinearMap
      (e.toLinearMap (L x)) = L x := e.symm_apply_apply _
  simp only [LinearMap.comp_apply, he]
  have hh := LinearMap.congr_fun hL x
  exact hh

#print axioms witnessStrictComplexThomIso_coefficient
#print axioms exists_witnessStrictComplexOrdinaryLift
#print axioms exists_witnessStrictComplexHodgeModelLift

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
