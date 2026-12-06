import MumfordUpstream.CubicWitnessRegularToRelaxedOpen
import MumfordUpstream.ExteriorStructureTransport
import MumfordUpstream.ExteriorComplementTopSections

/-! Normalize the relaxed exterior coefficient to the actual structure
map of the modification complement. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open CubicAlgebraicAmbient CubicAlgebraicFormsModel AlgebraicExteriorModuleSheaf
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)
  (hForm : WitnessResidueNormalEquations h₀ h₁ hA hdet D)

private abbrev Y := Over.mk (witnessModificationStructure h₀ h₁ hA hdet D hD)
private abbrev Y' := witnessCompactModificationOver h₀ h₁ hA hdet D hD
private abbrev W := witnessModificationComplementOpen h₀ h₁ hA hdet D hD
private abbrev U := witnessModificationComplementOver h₀ h₁ hA hdet D hD
private abbrev M := witnessRelaxedDoublePoleModule h₀ h₁ hA hdet D hD
private abbrev oldComplement := Over.mk ((W h₀ h₁ hA hdet D hD).ι ≫ (Y h₀ h₁ hA hdet D hD).hom)

theorem witnessModificationStructure_eq_native :
    (Y h₀ h₁ hA hdet D hD).hom = (Y' h₀ h₁ hA hdet D hD).hom :=
  congrArg (fun q => (witnessCompactModification h₀ h₁ hA hdet D hD).toBase ≫ q) cubicAmbient_structure_eq

private abbrev hY := witnessModificationStructure_eq_native h₀ h₁ hA hdet D hD
private abbrev hU := congrArg ((W h₀ h₁ hA hdet D hD).ι ≫ ·) (hY h₀ h₁ hA hdet D hD)

/-- The relaxed algebraic coefficient with the canonical structural map
on the common complement. -/
def witnessRelaxedFiveNativeAlgebraic : M h₀ h₁ hA hdet D hD ⟶
    (Scheme.Modules.pushforward (W h₀ h₁ hA hdet D hD).ι).obj
      (exteriorModuleSheaf (U h₀ h₁ hA hdet D hD) 5) :=
  modulePushforwardComposite (W h₀ h₁ hA hdet D hD).ι
    (witnessRelaxedFiveComplementMap h₀ h₁ hA hdet D hD hForm)
    (exteriorStructureChange (hU h₀ h₁ hA hdet D hD) 5)

set_option linter.defProp false in
/-- The actual native coefficient on top sections, read before forgetting
the two maps of modules that define it. -/
def witnessRelaxedFiveNativeAlgebraic_app_top (u : Γ(M h₀ h₁ hA hdet D hD,⊤)) :=
  @modulePushforwardComposite_app_top_of_eq (W h₀ h₁ hA hdet D hD).toScheme
    (witnessCompactModification h₀ h₁ hA hdet D hD).globalModel (W h₀ h₁ hA hdet D hD).ι
    (M h₀ h₁ hA hdet D hD)
    (exteriorModuleSheaf (oldComplement h₀ h₁ hA hdet D hD) 5)
    (exteriorModuleSheaf (U h₀ h₁ hA hdet D hD) 5)
    (witnessRelaxedFiveComplementMap h₀ h₁ hA hdet D hD hForm)
    (exteriorStructureChange (hU h₀ h₁ hA hdet D hD) 5)
    (witnessRelaxedFiveNativeAlgebraic h₀ h₁ hA hdet D hD hForm)
    (witnessRelaxedFiveNativeAlgebraic.eq_def h₀ h₁ hA hdet D hD hForm) u

#print axioms witnessRelaxedFiveNativeAlgebraic
#print axioms witnessRelaxedFiveNativeAlgebraic_app_top

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
