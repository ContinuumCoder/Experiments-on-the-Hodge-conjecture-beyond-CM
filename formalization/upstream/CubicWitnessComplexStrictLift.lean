import MumfordUpstream.CubicWitnessGlobalStrictLift
import MumfordUpstream.CubicIntrinsicOddComplement

/-! The actual strict-support lift extends from rational cohomology
to the native complex intersection cohomology classes. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open CategoryTheory
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open CubicAmbientTopology CubicProjectiveTopology
open CubicIntrinsicIHRelativeDeck CubicIntrinsicOddComplement
open RelativeBettiCoefficientExtension
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)

private abbrev Y := TopCat.of (schemeComplexPoints (witnessCompactModificationOver h₀ h₁ hA hdet D hD))
private abbrev B := witnessGlobalStrictComplement h₀ h₁ hA hdet D hD
private abbrev ρ := witnessCompactModificationAnalyticProjection h₀ h₁ hA hdet D hD
private abbrev O := (ambientComplement : Set ambientTop)
private abbrev A := ρ h₀ h₁ hA hdet D hD ⁻¹' O
private abbrev R (K : Type) [Field K] :=
  relativeSingularCohomology (ModuleCat.of K K) (Y h₀ h₁ hA hdet D hD)
    (B h₀ h₁ hA hdet D hD : Set (Y h₀ h₁ hA hdet D hD)) 6

private abbrev restrictStrict (K : Type) [Field K] :=
  relativeSingularCohomologyMap (ModuleCat.of K K) (𝟙 (Y h₀ h₁ hA hdet D hD))
    (A := A h₀ h₁ hA hdet D hD) (B := B h₀ h₁ hA hdet D hD)
    (fun _ hy => compactProjection_complement h₀ h₁ hA hdet D hD hy) 6

private abbrev pullAmbient (K : Type) [Field K] :=
  relativeSingularCohomologyMap (ModuleCat.of K K) (ρ h₀ h₁ hA hdet D hD)
    (A := A h₀ h₁ hA hdet D hD) (B := O) (fun _ hy => hy) 6

private abbrev iRat := compactWitnessIH4ToRelative compactIntrinsicIH4RelativeGermKernelEquiv

private theorem exists_rationalStrictLinearLift :
    ∃ L : compactWitnessIH4 →ₗ[ℚ] R h₀ h₁ hA hdet D hD ℚ,
      (restrictStrict h₀ h₁ hA hdet D hD ℚ).hom.comp L =
        (pullAmbient h₀ h₁ hA hdet D hD ℚ).hom.comp iRat := by
  classical
  let b := Module.Basis.ofVectorSpace ℚ compactWitnessIH4
  choose z hz using fun j => witnessGlobalAlgebraicStrict_relative_lift h₀ h₁ hA hdet D hD (b j)
  let L := b.constr ℚ z
  refine ⟨L,b.ext fun j => ?_⟩
  change restrictStrict h₀ h₁ hA hdet D hD ℚ (L (b j)) = _
  rw [show L (b j) = z j from b.constr_basis ℚ z j]
  exact hz j

/-- A complex-linear lift takes the normalized intrinsic intersection
cohomology into the actual relative group supported on the strict divisor. -/
theorem exists_witnessComplexStrictLinearLift :
    ∃ L : ComplexWitnessIH4 →ₗ[ℂ] R h₀ h₁ hA hdet D hD ℂ,
      (restrictStrict h₀ h₁ hA hdet D hD ℂ).hom.comp L =
        (pullAmbient h₀ h₁ hA hdet D hD ℂ).hom.comp compactIntrinsicComplexIH4ToRelative := by
  obtain ⟨L,hL⟩ := exists_rationalStrictLinearLift h₀ h₁ hA hdet D hD
  let C := relativeCohomologyCoefficientMap ℂ (Y h₀ h₁ hA hdet D hD) (B h₀ h₁ hA hdet D hD) 6
  refine ⟨C.comp (L.baseChange ℂ),LinearMap.ext fun x => ?_⟩
  change restrictStrict h₀ h₁ hA hdet D hD ℂ (C (L.baseChange ℂ x)) =
    pullAmbient h₀ h₁ hA hdet D hD ℂ (relativeCohomologyCoefficientMap ℂ ambientTop O 6 (iRat.baseChange ℂ x))
  rw [relativeCohomologyCoefficientMap_naturality, relativeCohomologyCoefficientMap_naturality]
  apply congrArg (relativeCohomologyCoefficientMap ℂ (Y h₀ h₁ hA hdet D hD) (A h₀ h₁ hA hdet D hD) 6)
  simp only [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hL]

#print axioms exists_witnessComplexStrictLinearLift

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
