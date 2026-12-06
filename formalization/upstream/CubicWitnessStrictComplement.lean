import MumfordUpstream.CubicWitnessAlgebraicStrictTransform
import MumfordUpstream.CubicWitnessCompactAnalyticDivisor
import MumfordUpstream.CubicWitnessModificationAnalytic
import MumfordUpstream.CubicAlgebraicProper

/-! The analytic complement of the strict divisor and its projection to the original ambient. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open Mumford.Cubic Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open CubicAlgebraicAmbient CubicAlgebraicDivisorGlobal
open CubicAlgebraicAnalyticEquations (witnessCoefficients)
open CubicAmbientTopology CubicProjectiveTopology
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)

private abbrev M := witnessCompactModification h₀ h₁ hA hdet D hD
private abbrev d := cubicDivisorToAmbient witnessCoefficients
private abbrev strictParam := witnessGlobalStrictParameter h₀ h₁ hA hdet D hD
private abbrev strictInc := witnessGlobalAlgebraicStrictInclusion h₀ h₁ hA hdet D hD

private abbrev Y := witnessCompactModificationOver h₀ h₁ hA hdet D hD

private abbrev π := witnessCompactModificationProjection h₀ h₁ hA hdet D hD

def witnessStrictComplementSourceOver : Over (Spec (.of ℂ)) :=
  Over.mk (strictInc h₀ h₁ hA hdet D hD ≫ (Y h₀ h₁ hA hdet D hD).hom)

def witnessStrictComplementInclusion :
    witnessStrictComplementSourceOver h₀ h₁ hA hdet D hD ⟶ Y h₀ h₁ hA hdet D hD :=
  Over.homMk (strictInc h₀ h₁ hA hdet D hD) rfl

private instance : IsClosedImmersion (witnessStrictComplementInclusion h₀ h₁ hA hdet D hD).left :=
  inferInstanceAs (IsClosedImmersion (strictParam h₀ h₁ hA hdet D hD).imageι)

private abbrev X := TopCat.of (schemeComplexPoints (Y h₀ h₁ hA hdet D hD))
private abbrev k := witnessStrictComplementInclusion h₀ h₁ hA hdet D hD

private abbrev ρ := witnessCompactModificationAnalyticProjection h₀ h₁ hA hdet D hD

def witnessStrictAnalyticComplement : Opens (X h₀ h₁ hA hdet D hD) :=
  ⟨(Set.range (schemeComplexPoints.map (k h₀ h₁ hA hdet D hD)))ᶜ,
    (schemeComplexPoints.isClosedEmbedding_map_of_isClosedImmersion _).isClosed_range.isOpen_compl⟩

private abbrev B := witnessStrictAnalyticComplement h₀ h₁ hA hdet D hD

private theorem underlying_mem_witness (x : X h₀ h₁ hA hdet D hD) :
    (M h₀ h₁ hA hdet D hD).toBase (schemeComplexPoints.underlying x) ∈ Set.range d ↔
      ρ h₀ h₁ hA hdet D hD x ∈ Set.range witnessInclusion := by
  have h := compactAmbientPointHomeomorph_mem_witness (ρ h₀ h₁ hA hdet D hD x)
  rw [schemeComplexPoints_range_closedImmersion] at h
  change schemeComplexPoints.underlying (compactAmbientPointHomeomorph (compactAmbientPointHomeomorph.symm
    (schemeComplexPoints.map (π h₀ h₁ hA hdet D hD) x))) ∈ Set.range d ↔ _ at h
  rw [Homeomorph.apply_symm_apply] at h
  exact h

private theorem strictRange_subset :
    Set.range (strictInc h₀ h₁ hA hdet D hD) ⊆
      (M h₀ h₁ hA hdet D hD).toBase ⁻¹' Set.range d := by
  let f := strictParam h₀ h₁ hA hdet D hD
  let m := (M h₀ h₁ hA hdet D hD).toBase
  let g := pullback.fst m d
  let : IsClosedImmersion g := inferInstanceAs (IsClosedImmersion (pullback.fst m d))
  let e := asIso g.toImage
  let h := (witnessGlobalRegularPullback h₀ h₁ hA hdet D hD).ι.le_ker_comp g
  let l := Scheme.IdealSheafData.inclusion h ≫ e.inv
  have he : l ≫ g = f.imageι := by
    have hm : e.inv ≫ g = g.imageι :=
      (congrArg (e.inv ≫ ·) g.toImage_imageι.symm).trans (e.inv_hom_id_assoc _)
    change (Scheme.IdealSheafData.inclusion h ≫ e.inv) ≫ g = _
    rw [Category.assoc, hm, Scheme.IdealSheafData.inclusion_subschemeι]
  change Set.range f.imageι ⊆ _
  rw [← he, ← Scheme.Pullback.range_fst]
  rintro _ ⟨x, rfl⟩
  exact ⟨l x, rfl⟩

theorem witnessProjection_mem_strictComplement
    {x : X h₀ h₁ hA hdet D hD} (hx : ρ h₀ h₁ hA hdet D hD x ∈ ambientComplement) :
    x ∈ B h₀ h₁ hA hdet D hD := by
  change x ∉ Set.range (schemeComplexPoints.map (k h₀ h₁ hA hdet D hD))
  rw [schemeComplexPoints_range_closedImmersion]
  intro h
  exact hx ((underlying_mem_witness h₀ h₁ hA hdet D hD x).mp
    (strictRange_subset h₀ h₁ hA hdet D hD h))

#print axioms witnessProjection_mem_strictComplement

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
