import MumfordUpstream.CubicWitnessRegularLogBoundary
import MumfordUpstream.CubicWitnessStrictRegularProjection
import MumfordUpstream.CartierResidueOpenAlgebraSquare

/-! The original regular cubic and its ambient are the same open
pair inside the compact strict transform and its compact modification. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory TopologicalSpace
open CubicAlgebraicAmbient CubicAlgebraicFormsModel CubicAlgebraicDivisorGlobal
open CubicAlgebraicAnalyticEquations (witnessCoefficients)
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3900000
set_option maxRecDepth 13000

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)

private abbrev M := witnessCompactModification h₀ h₁ hA hdet D hD
private abbrev j := witnessGlobalAlgebraicStrictInclusion h₀ h₁ hA hdet D hD
private abbrev u := (witnessOriginalRegularInStrict h₀ h₁ hA hdet D hD).left
private abbrev i := witnessRegularDivisorInclusion.left
private abbrev k := (witnessRegularAmbientToModification h₀ h₁ hA hdet D hD).left
private abbrev c := cubicDivisorToAmbient witnessCoefficients

theorem witnessOriginalRegularDivisorSquare :
    i ≫ k h₀ h₁ hA hdet D hD = u h₀ h₁ hA hdet D hD ≫ j h₀ h₁ hA hdet D hD := by
  let m := M h₀ h₁ hA hdet D hD
  let f := u h₀ h₁ hA hdet D hD
  let z := j h₀ h₁ hA hdet D hD
  let k₀ := m.outsideInclusion
  let : IsOpenImmersion k₀ := inferInstanceAs (IsOpenImmersion (k h₀ h₁ hA hdet D hD))
  have hr : Set.range (f ≫ z) ⊆ Set.range k₀ := by
    rw [← Scheme.Hom.coe_opensRange k₀,← m.outsideInclusion_preimage,m.outside.opensRange_ι]
    rintro _ ⟨x,rfl⟩
    change m.toBase (z (f x)) ∈ witnessModelOutside
    have hx : f x ∈ f.opensRange := ⟨x,rfl⟩
    rwa [witnessOriginalRegularInStrict_opensRange] at hx
  let v := IsOpenImmersion.lift k₀ (f ≫ z) hr
  have hv : v ≫ k₀ = f ≫ z := IsOpenImmersion.lift_fac _ _ _
  have hp : f ≫ witnessStrictSchemeProjectionScheme h₀ h₁ hA hdet D hD = witnessOriginalRegularInclusion.left :=
    congrArg (fun w => (Over.forget _).map w) (witnessOriginalRegularInStrict_toOriginal h₀ h₁ hA hdet D hD)
  have hi : i ≫ m.outside.ι = witnessOriginalRegularInclusion.left ≫ c :=
    congrArg (fun w => (Over.forget _).map w) witnessRegularDivisorInclusion_square
  have hm : k₀ ≫ m.toBase = m.outside.ι := m.modelInclusion_toBase true
  let : Mono (k₀ ≫ m.toBase) := hm.symm ▸ inferInstanceAs (Mono m.outside.ι)
  have he : i = v := (cancel_mono (k₀ ≫ m.toBase)).mp (by
    have hv' : v ≫ k₀ ≫ m.toBase = witnessOriginalRegularInclusion.left ≫ c := by
      rw [← Category.assoc v k₀,hv,Category.assoc f,
        ← witnessStrictSchemeProjectionScheme_toAmbient,← Category.assoc,hp]
    exact (congrArg (i ≫ ·) hm).trans (hi.trans hv'.symm))
  change i ≫ k₀ = f ≫ z
  exact (congrArg (· ≫ k₀) he).trans hv

#print axioms witnessOriginalRegularDivisorSquare

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
