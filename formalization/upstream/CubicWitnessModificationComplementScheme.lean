import MumfordUpstream.CubicWitnessRegularComplementScheme
import MumfordUpstream.CubicWitnessModificationAnalytic
import MumfordUpstream.CubicWitnessModificationOutsideIso
import MumfordUpstream.ExteriorPushforwardOpenIso

/-! The common complement is the same actual smooth scheme before
and after the modification. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory TopologicalSpace
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open CubicAlgebraicAmbient CubicAmbientTopology CubicProjectiveTopology
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open MumfordUpstream.AlgebraicExteriorModuleSheaf

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)

private abbrev Y := witnessCompactModificationOver h₀ h₁ hA hdet D hD
private abbrev π := witnessCompactModificationProjection h₀ h₁ hA hdet D hD
private abbrev V := witnessOriginalAlgebraicComplement

abbrev witnessModificationComplementOpen : (Y h₀ h₁ hA hdet D hD).left.Opens :=
  (π h₀ h₁ hA hdet D hD).left ⁻¹ᵁ V

private abbrev W := witnessModificationComplementOpen h₀ h₁ hA hdet D hD

def witnessModificationComplementOver : Over (Spec (.of ℂ)) :=
  Over.mk ((W h₀ h₁ hA hdet D hD).ι ≫ (Y h₀ h₁ hA hdet D hD).hom)

private abbrev T := witnessModificationComplementOver h₀ h₁ hA hdet D hD

def witnessModificationComplementInclusion : T h₀ h₁ hA hdet D hD ⟶ Y h₀ h₁ hA hdet D hD :=
  Over.homMk (W h₀ h₁ hA hdet D hD).ι rfl

instance witnessModificationComplementInclusion_open :
    IsOpenImmersion (witnessModificationComplementInclusion h₀ h₁ hA hdet D hD).left :=
  inferInstanceAs (IsOpenImmersion (W h₀ h₁ hA hdet D hD).ι)

def witnessModificationComplementProjection : T h₀ h₁ hA hdet D hD ⟶ witnessOriginalComplementOver :=
  Over.homMk ((π h₀ h₁ hA hdet D hD).left ∣_ V) (by
    let f := (π h₀ h₁ hA hdet D hD).left
    let k := compactAmbientSchemeOver.hom
    change (f ∣_ V) ≫ V.ι ≫ k = (f ⁻¹ᵁ V).ι ≫ f ≫ k
    exact morphismRestrict_ι_assoc f V k)

theorem witnessModificationComplementProjection_comm :
    witnessModificationComplementProjection h₀ h₁ hA hdet D hD ≫ witnessOriginalComplementInclusion =
      witnessModificationComplementInclusion h₀ h₁ hA hdet D hD ≫ π h₀ h₁ hA hdet D hD := by
  apply Over.OverMorphism.ext
  exact morphismRestrict_ι _ _

instance witnessModificationComplementProjection_isIso :
    IsIso (witnessModificationComplementProjection h₀ h₁ hA hdet D hD) := by
  let f := (π h₀ h₁ hA hdet D hD).left
  let : IsIso (f ∣_ witnessModelOutside) := witnessCompactModification_isIso_outside h₀ h₁ hA hdet D hD
  let : IsIso (f ∣_ V) := morphismRestrict_isIso_of_le f witnessAlgebraicComplement_le_regularAmbient
  let F := Over.forget (Spec (.of ℂ))
  let : IsIso (F.map (witnessModificationComplementProjection h₀ h₁ hA hdet D hD)) :=
    inferInstanceAs (IsIso (f ∣_ V))
  exact isIso_of_reflects_iso _ F

theorem witnessModificationComplementInclusion_ranges :
    Set.range (schemeComplexPoints.map (witnessModificationComplementInclusion h₀ h₁ hA hdet D hD)) =
      (witnessCompactModificationAnalyticProjection h₀ h₁ hA hdet D hD) ⁻¹'
        (ambientComplement : Set ambientTop) := by
  let j := witnessModificationComplementInclusion h₀ h₁ hA hdet D hD
  let p := witnessModificationComplementProjection h₀ h₁ hA hdet D hD
  let f := π h₀ h₁ hA hdet D hD
  let ρ := witnessCompactModificationAnalyticProjection h₀ h₁ hA hdet D hD
  ext x
  change (∃ y, schemeComplexPoints.map j y = x) ↔ ρ x ∈ ambientComplement
  constructor
  · rintro ⟨y,rfl⟩
    let z := witnessOriginalComplementHomeomorph.symm (schemeComplexPoints.map p y)
    have hz := witnessOriginalComplementHomeomorph_inclusion z
    have hp : witnessOriginalComplementHomeomorph z = schemeComplexPoints.map p y :=
      witnessOriginalComplementHomeomorph.apply_symm_apply _
    rw [hp,← schemeComplexPoints.map_comp,witnessModificationComplementProjection_comm,
      schemeComplexPoints.map_comp] at hz
    have h : ρ (schemeComplexPoints.map j y) = z.val :=
      (congrArg compactAmbientPointHomeomorph.symm hz).trans (compactAmbientPointHomeomorph.symm_apply_apply _)
    exact h.symm ▸ z.property
  · intro hx
    have hz := witnessOriginalComplementHomeomorph_inclusion (⟨ρ x,hx⟩ : ambientComplement)
    change schemeComplexPoints.map witnessOriginalComplementInclusion
      (witnessOriginalComplementHomeomorph ⟨ρ x,hx⟩) = compactAmbientPointHomeomorph (ρ x) at hz
    rw [show compactAmbientPointHomeomorph (ρ x) = schemeComplexPoints.map f x from
      compactAmbientPointHomeomorph.apply_symm_apply _] at hz
    have h := congrArg schemeComplexPoints.underlying hz
    rw [schemeComplexPoints.underlying_map,schemeComplexPoints.underlying_map] at h
    have hV : f.left (schemeComplexPoints.underlying x) ∈ V := h ▸
      (show V.ι (schemeComplexPoints.underlying (witnessOriginalComplementHomeomorph ⟨ρ x,hx⟩)) ∈ V from
        (schemeComplexPoints.underlying (witnessOriginalComplementHomeomorph ⟨ρ x,hx⟩)).property)
    have hW : schemeComplexPoints.underlying x ∈ Set.range j.left := by
      change schemeComplexPoints.underlying x ∈ Set.range (W h₀ h₁ hA hdet D hD).ι
      rw [← Scheme.Hom.coe_opensRange, Scheme.Opens.opensRange_ι]
      exact hV
    let e := schemeComplexPoints.openImmersionPointHomeomorph j
    exact ⟨e.symm ⟨x,hW⟩,congrArg Subtype.val (e.apply_symm_apply ⟨x,hW⟩)⟩

#print axioms witnessModificationComplementProjection_comm
#print axioms witnessModificationComplementInclusion_ranges

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
