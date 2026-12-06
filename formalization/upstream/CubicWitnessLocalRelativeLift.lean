import MumfordUpstream.CubicWitnessLocalModification
import MumfordUpstream.CubicResolutionPunctureLift

/-! The intrinsic intersection class has a relative lift on the complex
points of the actual affine part of the compact modification. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open CubicAmbientTopology CubicProjectiveTopology CubicResolutionPunctureLift
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeOpenSupport
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)

abbrev witnessModificationLocalPoints :=
  TopCat.of (schemeComplexPoints (witnessModificationLocalOver h₀ h₁ hA hdet D hD))

/-- On this affine part the projection on complex points lands in the
finite analytic patch of the compact ambient space. -/
def witnessModificationLocalAnalyticProjection :
    witnessModificationLocalPoints h₀ h₁ hA hdet D hD ⟶ ambientTop :=
  TopCat.ofHom ⟨fun x => (witnessFiniteAmbientAnalyticPatch
    (schemeComplexPoints.map (witnessModificationLocalProjection h₀ h₁ hA hdet D hD) x)).val,
    (continuous_subtype_val.comp witnessFiniteAmbientAnalyticPatch.continuous).comp
      (schemeComplexPoints.continuous_map _)⟩

private abbrev ρ := witnessModificationLocalAnalyticProjection h₀ h₁ hA hdet D hD

/-- Ordinary-topological closure of the inverse image of the cubic
away from its two singular points. -/
def witnessFiniteTopologicalStrictTransform :
    Set (witnessModificationLocalPoints h₀ h₁ hA hdet D hD) :=
  closure {x | ρ h₀ h₁ hA hdet D hD x ∉ ambientComplement ∧
    ρ h₀ h₁ hA hdet D hD x ∉ Set.range compactWitnessAmbientSingularPoint}

def witnessFiniteStrictTransformComplement :
    Opens (witnessModificationLocalPoints h₀ h₁ hA hdet D hD) :=
  ⟨(witnessFiniteTopologicalStrictTransform h₀ h₁ hA hdet D hD)ᶜ, isClosed_closure.isOpen_compl⟩

private abbrev Y := witnessModificationLocalPoints h₀ h₁ hA hdet D hD
private abbrev B := witnessFiniteStrictTransformComplement h₀ h₁ hA hdet D hD
private abbrev Q := ModuleCat.of ℚ ℚ

theorem witnessModificationLocal_complement_subset :
    ρ h₀ h₁ hA hdet D hD ⁻¹' (ambientComplement : Set ambientTop) ⊆
      (B h₀ h₁ hA hdet D hD : Set (Y h₀ h₁ hA hdet D hD)) := by
  intro x hx
  change x ∉ witnessFiniteTopologicalStrictTransform h₀ h₁ hA hdet D hD
  have hClosed : IsClosed (ρ h₀ h₁ hA hdet D hD ⁻¹' (ambientComplement : Set ambientTop))ᶜ :=
    (ambientComplement.isOpen.preimage (ρ h₀ h₁ hA hdet D hD).hom.continuous).isClosed_compl
  have hSub : witnessFiniteTopologicalStrictTransform h₀ h₁ hA hdet D hD ⊆
      (ρ h₀ h₁ hA hdet D hD ⁻¹' (ambientComplement : Set ambientTop))ᶜ :=
    closure_minimal (fun _ hy => hy.1) hClosed
  exact fun hx' => hSub hx' hx

theorem witnessModificationLocal_exceptional
    (x : Y h₀ h₁ hA hdet D hD) (hx : x ∈ B h₀ h₁ hA hdet D hD)
    (hZ : ρ h₀ h₁ hA hdet D hD x ∉ ambientComplement) :
    ∃ i, ρ h₀ h₁ hA hdet D hD x = compactWitnessAmbientSingularPoint i := by
  by_contra h
  change x ∉ witnessFiniteTopologicalStrictTransform h₀ h₁ hA hdet D hD at hx
  apply hx
  exact subset_closure ⟨hZ, fun ⟨i, hi⟩ => h ⟨i, hi.symm⟩⟩

/-- Apply the intrinsic rational relative lift to the finite part of the
proper witness modification, with support in its topological strict transform. -/
theorem witnessModificationLocal_relative_lift (x : compactWitnessIH4) :
    let ρ₀ := ρ h₀ h₁ hA hdet D hD
    let Y₀ := Y h₀ h₁ hA hdet D hD
    let B₀ := B h₀ h₁ hA hdet D hD
    ∃ y : relativeSingularCohomology Q Y₀ B₀ 6,
      relativeSingularCohomologyMap Q (𝟙 Y₀)
        (A := ρ₀ ⁻¹' (ambientComplement : Set ambientTop)) (B := B₀)
        (fun _ hy => witnessModificationLocal_complement_subset h₀ h₁ hA hdet D hD hy) 6 y =
      relativeSingularCohomologyMap Q ρ₀
        (A := ρ₀ ⁻¹' (ambientComplement : Set ambientTop)) (B := ambientComplement)
        (fun _ hy => hy) 6
        (CubicIntrinsicIHRelativeDeck.compactIntrinsicIH4RelativeGermKernelEquiv x).val :=
  compactIntrinsicIH4_relative_lift_to_modification
    (ρ h₀ h₁ hA hdet D hD) (B h₀ h₁ hA hdet D hD)
    (witnessModificationLocal_complement_subset h₀ h₁ hA hdet D hD)
    (witnessModificationLocal_exceptional h₀ h₁ hA hdet D hD) x

#print axioms witnessModificationLocalProjection_isPullback
#print axioms witnessModificationLocal_relative_lift

end

end MumfordUpstream.CubicWitnessFiniteAffineAmbient
