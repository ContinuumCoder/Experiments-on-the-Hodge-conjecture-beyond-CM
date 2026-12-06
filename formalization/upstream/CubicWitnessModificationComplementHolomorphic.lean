import MumfordUpstream.CubicWitnessModificationComplementScheme
import MumfordUpstream.CubicWitnessModificationSmooth
import MumfordUpstream.CubicWitnessModifiedAmbientVariety
import MumfordUpstream.CubicWitnessComplementHolomorphic

/-! The pullback to the common complement uses the native holomorphic
maps on actual smooth schemes. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory TopologicalSpace
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open CubicAlgebraicAmbient CubicAlgebraicFormsModel CubicAmbientTopology
open OAI.AlgebraicGeometry.Comparison.Betti.RegularSmoothness
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Cycles.Functoriality.ImageOpen.Construction
open scoped ContDiff Manifold

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3800000

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)

private abbrev Y := witnessCompactModificationOver h₀ h₁ hA hdet D hD
private abbrev T := witnessModificationComplementOver h₀ h₁ hA hdet D hD
private abbrev W := witnessModificationComplementOpen h₀ h₁ hA hdet D hD
private abbrev i := witnessModificationComplementInclusion h₀ h₁ hA hdet D hD
private abbrev p := witnessModificationComplementProjection h₀ h₁ hA hdet D hD

instance witnessCompactModificationOver_integral : IsIntegral (Y h₀ h₁ hA hdet D hD).left :=
  witnessModification_isIntegral h₀ h₁ hA hdet D hD

instance witnessCompactModificationOver_smooth : Smooth (Y h₀ h₁ hA hdet D hD).hom := by
  let m := (witnessCompactModification h₀ h₁ hA hdet D hD).toBase
  change Smooth (m ≫ compactAmbientSchemeOver.hom)
  have h : cubicAmbientToComplex = compactAmbientSchemeOver.hom := cubicAmbient_structure_eq
  exact (congrArg (fun f : cubicAmbientScheme ⟶ Spec (.of ℂ) => Smooth (m ≫ f)) h).mp
    (witnessModificationStructure_smooth h₀ h₁ hA hdet D hD)

instance witnessModificationComplementOver_integral : IsIntegral (T h₀ h₁ hA hdet D hD).left := by
  let f := (p h₀ h₁ hA hdet D hD).left
  let : IsIso f := inferInstanceAs (IsIso ((Over.forget _).map (p h₀ h₁ hA hdet D hD)))
  let : Nonempty (T h₀ h₁ hA hdet D hD).left :=
    Nonempty.map (inv f) (inferInstanceAs (Nonempty witnessOriginalAlgebraicComplement))
  exact isIntegral_of_isOpenImmersion f

instance witnessModificationComplementOver_smooth : Smooth (T h₀ h₁ hA hdet D hD).hom :=
  inferInstanceAs (Smooth ((W h₀ h₁ hA hdet D hD).ι ≫ (Y h₀ h₁ hA hdet D hD).hom))

theorem witnessModificationComplementProjection_contMDiff :
    ContMDiff 𝓘(ℂ,NativeModel (T h₀ h₁ hA hdet D hD)) 𝓘(ℂ,NativeModel witnessOriginalComplementOver) ω
      (schemeComplexPoints.map (p h₀ h₁ hA hdet D hD)) := by
  let f := p h₀ h₁ hA hdet D hD
  let : IsIso f.left := inferInstanceAs (IsIso ((Over.forget _).map f))
  intro x
  exact (isLocalDiffeomorph_nativeScheme_openImmersion f x).contMDiffAt

#print axioms witnessModificationComplementProjection_contMDiff

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
