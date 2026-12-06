import MumfordUpstream.CubicWitnessOrdinaryToExceptionalLog
import MumfordUpstream.CubicWitnessLogDenseRestriction
import MumfordUpstream.CartierRegularOffDivisor
import MumfordUpstream.ExteriorPushforwardOpenIso
import MumfordUpstream.CubicWitnessAmbientExteriorHartogs
import MumfordUpstream.CubicWitnessModificationOutsideIso

/-! Ordinary exterior forms on the compact witness ambient compute
the underived direct image of logarithmic forms on its modification. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory Limits Opposite
open CubicAlgebraicAmbient CubicAlgebraicFormsModel AlgebraicExteriorModuleSheaf
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
set_option maxRecDepth 8000

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)

private abbrev M := witnessCompactModification h₀ h₁ hA hdet D hD

private theorem witnessExceptional_offOutside :
    ∀ x : (compactCubicExceptionalIdeal h₀ h₁ hA hdet D hD).subscheme,
      (compactCubicExceptionalIdeal h₀ h₁ hA hdet D hD).subschemeι x ∉
        (((M h₀ h₁ hA hdet D hD).toBase ⁻¹ᵁ witnessModelOutside).ι).opensRange := by
  let m := M h₀ h₁ hA hdet D hD
  let I := compactCubicExceptionalIdeal h₀ h₁ hA hdet D hD
  intro x hx
  rw [Scheme.Opens.opensRange_ι] at hx
  have hMem : I.subschemeι x ∈ I.support := by
    change I.subschemeι x ∈ (I.support : Set m.globalModel)
    rw [← Scheme.IdealSheafData.range_subschemeι]
    exact ⟨x, rfl⟩
  change I.subschemeι x ∈ ((compactCubicCenterIdeal h₀ h₁ hA hdet D).comap m.toBase).radical.support at hMem
  rw [Scheme.IdealSheafData.support_radical, Scheme.IdealSheafData.support_comap] at hMem
  change m.toBase (I.subschemeι x) ∈
    ((compactCubicCenterIdeal h₀ h₁ hA hdet D).support : Set cubicAmbientScheme) at hMem
  rw [compactCubicCenterIdeal_support h₀ h₁ hA hdet D hD] at hMem
  exact hx hMem

/-- Off the two centers, the defining compact comparison is the
composition of two invertible maps of actual exterior module sheaves. -/
theorem witnessCompactOrdinaryLog_restrict_isIso (q : ℕ) :
    IsIso ((Scheme.Modules.restrictFunctor witnessModelOutside.ι).map
      (witnessCompactOrdinaryToExceptionalLogPushforward h₀ h₁ hA hdet D hD q)) := by
  let m := M h₀ h₁ hA hdet D hD
  let Z : Over complexBase := Over.mk (m.toBase ≫ cubicAmbientToComplex)
  let f : Z ⟶ cubicAmbientOverComplex := Over.homMk m.toBase rfl
  let V := f.left ⁻¹ᵁ witnessModelOutside
  let : Smooth Z.hom := witnessModificationStructure_smooth h₀ h₁ hA hdet D hD
  let : Smooth cubicAmbientOverComplex.hom := cubicAmbientToComplex_smooth
  let : IsProper f.left := witnessCompactModification_proper h₀ h₁ hA hdet D hD
  let : IsIso (f.left ∣_ witnessModelOutside) :=
    witnessCompactModification_isIso_outside h₀ h₁ hA hdet D hD
  let t := exteriorModuleSheafToPushforward f q
  let c := (compactCubicExceptionalIdeal h₀ h₁ hA hdet D hD).subschemeι
  let i := regularToCartierLogModule Z c q (witnessCompactExceptionalIdeal_isInvertible h₀ h₁ hA hdet D hD)
  let P := Scheme.Modules.pushforward f.left
  let R := Scheme.Modules.restrictFunctor witnessModelOutside.ι
  let : IsIso (R.map t) := exteriorModuleSheafToPushforward_restrict_isIso f witnessModelOutside q
  have hI : IsIso ((Scheme.Modules.restrictFunctor (f.left ⁻¹ᵁ witnessModelOutside).ι).map i) :=
    regularToCartierLogModule_restrict_isIso Z c V.ι q
      (witnessCompactExceptionalIdeal_isInvertible h₀ h₁ hA hdet D hD)
      (witnessExceptional_offOutside h₀ h₁ hA hdet D hD)
  let : IsIso (R.map (P.map i)) := @modulePushforwardMap_restrict_isIso _ _ f.left witnessModelOutside _ _ i hI
  change IsIso (R.map (t ≫ P.map i))
  rw [Functor.map_comp]
  infer_instance

/-- The actual ordinary exterior pullback identifies each exterior
module on the compact ambient with the underived direct image of
Cartier logarithmic forms on its pointed modification. -/
theorem witnessCompactOrdinaryToExceptionalLogPushforward_isIso (q : ℕ) :
    IsIso (witnessCompactOrdinaryToExceptionalLogPushforward h₀ h₁ hA hdet D hD q) := by
  let m := M h₀ h₁ hA hdet D hD
  let F := witnessCompactExceptionalLogForms h₀ h₁ hA hdet D hD q
  let N := (Scheme.Modules.pushforward m.toBase).obj F
  let t := witnessCompactOrdinaryToExceptionalLogPushforward h₀ h₁ hA hdet D hD q
  let : IsIso ((Scheme.Modules.restrictFunctor witnessModelOutside.ι).map t) :=
    witnessCompactOrdinaryLog_restrict_isIso h₀ h₁ hA hdet D hD q
  let : IsIso ((Scheme.Modules.restrictAdjunction witnessModelOutside.ι).unit.app
      (exteriorModuleSheaf cubicAmbientOverComplex q)) := witnessAmbientExterior_restrictUnit_isIso q
  let : Mono ((Scheme.Modules.restrictAdjunction witnessModelOutside.ι).unit.app N) := by
    apply moduleRestrict_unit_mono_of_sections
    intro U
    exact witnessCompactExceptionalLogForms_restrict_injective h₀ h₁ hA hdet D hD q (m.toBase ⁻¹ᵁ U)
  exact moduleMap_isIso_of_restrict_isIso_of_hartogs witnessModelOutside t

#print axioms witnessCompactOrdinaryLog_restrict_isIso
#print axioms witnessCompactOrdinaryToExceptionalLogPushforward_isIso

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
