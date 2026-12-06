import MumfordUpstream.CubicWitnessModificationComplementHolomorphic
import OAI.AlgebraicGeometry.ComplexPoints.Analytic.OpenImmersion

/-! Identification of the native scheme complement with the
topological complement in the residue comparison. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory TopologicalSpace
open CubicAlgebraicAmbient CubicAmbientTopology
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2900000

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)

private abbrev r := witnessCompactModificationAnalyticProjection h₀ h₁ hA hdet D hD
private abbrev j := witnessModificationComplementInclusion h₀ h₁ hA hdet D hD
private abbrev p := witnessModificationComplementProjection h₀ h₁ hA hdet D hD
private abbrev W := witnessModificationComplementOver h₀ h₁ hA hdet D hD

def witnessModificationComplementPointHomeomorph :
    (r h₀ h₁ hA hdet D hD ⁻¹' (ambientComplement : Set ambientTop)) ≃ₜ
      schemeComplexPoints (W h₀ h₁ hA hdet D hD) :=
  ((schemeComplexPoints.isOpenEmbedding_map_of_isOpenImmersion (j h₀ h₁ hA hdet D hD)).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (witnessModificationComplementInclusion_ranges h₀ h₁ hA hdet D hD))).symm

theorem witnessModificationComplementPointHomeomorph_inclusion
    (x : r h₀ h₁ hA hdet D hD ⁻¹' (ambientComplement : Set ambientTop)) :
    schemeComplexPoints.map (j h₀ h₁ hA hdet D hD)
      (witnessModificationComplementPointHomeomorph h₀ h₁ hA hdet D hD x) = x.val := by
  let e := witnessModificationComplementPointHomeomorph h₀ h₁ hA hdet D hD
  exact congrArg Subtype.val (e.symm_apply_apply x)

theorem witnessModificationComplementPointHomeomorph_projection
    (x : r h₀ h₁ hA hdet D hD ⁻¹' (ambientComplement : Set ambientTop)) :
    schemeComplexPoints.map (p h₀ h₁ hA hdet D hD)
      (witnessModificationComplementPointHomeomorph h₀ h₁ hA hdet D hD x) =
    witnessOriginalComplementHomeomorph ⟨r h₀ h₁ hA hdet D hD x.val,x.property⟩ := by
  apply (schemeComplexPoints.isOpenEmbedding_map_of_isOpenImmersion witnessOriginalComplementInclusion).injective
  rw [witnessOriginalComplementHomeomorph_inclusion]
  rw [← schemeComplexPoints.map_comp,witnessModificationComplementProjection_comm,
    schemeComplexPoints.map_comp,witnessModificationComplementPointHomeomorph_inclusion]
  exact (compactAmbientPointHomeomorph.apply_symm_apply _).symm

#print axioms witnessModificationComplementPointHomeomorph_projection

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
