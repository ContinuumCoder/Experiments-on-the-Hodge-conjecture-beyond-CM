import MumfordUpstream.CubicWitnessAlgebraicStrictLift
import MumfordUpstream.CubicWitnessCompactAnalyticDivisor
import MumfordUpstream.CubicWitnessModificationAnalytic
import MumfordUpstream.CubicAlgebraicProper

/-! Relative rational cohomology on the actual compact modification,
with support on its algebraic strict transform. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open Mumford.Cubic Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open CubicAlgebraicAmbient CubicAlgebraicDivisorGlobal
open CubicAlgebraicAnalyticEquations (witnessCoefficients)
open CubicAmbientTopology CubicProjectiveTopology CubicResolutionPunctureLift
open CubicAmbientSeparation CubicIntrinsicIHRelativeDeck
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeOpenSupport
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence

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

instance witnessCompactModificationOver_proper :
    IsProper (witnessCompactModificationOver h₀ h₁ hA hdet D hD).hom := by
  change IsProper ((M h₀ h₁ hA hdet D hD).toBase ≫ CubicAlgebraicBaseProjection.cubicAmbientProjection ≫
    OAI.PiExponent.ProjectiveLine.structureMap ℂ)
  infer_instance

private abbrev Y := witnessCompactModificationOver h₀ h₁ hA hdet D hD

private abbrev π := witnessCompactModificationProjection h₀ h₁ hA hdet D hD

def witnessGlobalStrictTransformOver : Over (Spec (.of ℂ)) :=
  Over.mk (strictInc h₀ h₁ hA hdet D hD ≫ (Y h₀ h₁ hA hdet D hD).hom)

def witnessGlobalStrictInclusion :
    witnessGlobalStrictTransformOver h₀ h₁ hA hdet D hD ⟶ Y h₀ h₁ hA hdet D hD :=
  Over.homMk (strictInc h₀ h₁ hA hdet D hD) rfl

private instance : IsClosedImmersion (witnessGlobalStrictInclusion h₀ h₁ hA hdet D hD).left :=
  inferInstanceAs (IsClosedImmersion (strictParam h₀ h₁ hA hdet D hD).imageι)

private abbrev X := TopCat.of (schemeComplexPoints (Y h₀ h₁ hA hdet D hD))
private abbrev k := witnessGlobalStrictInclusion h₀ h₁ hA hdet D hD

private abbrev ρ := witnessCompactModificationAnalyticProjection h₀ h₁ hA hdet D hD

def witnessGlobalStrictComplement : Opens (X h₀ h₁ hA hdet D hD) :=
  ⟨(Set.range (schemeComplexPoints.map (k h₀ h₁ hA hdet D hD)))ᶜ,
    (schemeComplexPoints.isClosedEmbedding_map_of_isClosedImmersion _).isClosed_range.isOpen_compl⟩

private abbrev B := witnessGlobalStrictComplement h₀ h₁ hA hdet D hD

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

private theorem strictRange_contains_off_centers
    (x : (M h₀ h₁ hA hdet D hD).globalModel)
    (hx : (M h₀ h₁ hA hdet D hD).toBase x ∈ Set.range d)
    (hN : (M h₀ h₁ hA hdet D hD).toBase x ∈ witnessModelOutside) :
    x ∈ Set.range (strictInc h₀ h₁ hA hdet D hD) := by
  let m := (M h₀ h₁ hA hdet D hD).toBase
  let f := strictParam h₀ h₁ hA hdet D hD
  obtain ⟨q, hq⟩ : x ∈ Set.range (pullback.fst m d) := (Scheme.Pullback.range_fst m d).symm ▸ hx
  let V := witnessGlobalRegularPullback h₀ h₁ hA hdet D hD
  have hV : q ∈ V := by
    change m ((pullback.fst m d) q) ∈ witnessModelOutside
    rw [hq]
    exact hN
  have hp : f (⟨q, hV⟩ : V.toScheme) = x := hq
  exact ⟨f.toImage (⟨q, hV⟩ : V.toScheme),
    (congrArg (fun n => n (⟨q, hV⟩ : V.toScheme)) f.toImage_imageι).trans hp⟩

theorem compactProjection_complement
    {x : X h₀ h₁ hA hdet D hD} (hx : ρ h₀ h₁ hA hdet D hD x ∈ ambientComplement) :
    x ∈ B h₀ h₁ hA hdet D hD := by
  change x ∉ Set.range (schemeComplexPoints.map (k h₀ h₁ hA hdet D hD))
  rw [schemeComplexPoints_range_closedImmersion]
  intro h
  exact hx ((underlying_mem_witness h₀ h₁ hA hdet D hD x).mp
    (strictRange_subset h₀ h₁ hA hdet D hD h))

theorem compactProjection_exceptional
    (x : X h₀ h₁ hA hdet D hD) (hx : x ∈ B h₀ h₁ hA hdet D hD)
    (hZ : ρ h₀ h₁ hA hdet D hD x ∉ ambientComplement) :
    ∃ j, ρ h₀ h₁ hA hdet D hD x = compactWitnessAmbientSingularPoint j := by
  by_contra hn
  apply hx
  change x ∈ Set.range (schemeComplexPoints.map (k h₀ h₁ hA hdet D hD))
  rw [schemeComplexPoints_range_closedImmersion]
  apply strictRange_contains_off_centers h₀ h₁ hA hdet D hD
  · exact (underlying_mem_witness h₀ h₁ hA hdet D hD x).mpr (Classical.not_not.mp hZ)
  · rintro ⟨j, hj⟩
    apply hn
    exact ⟨j, (underlying_eq_center (schemeComplexPoints.map (π h₀ h₁ hA hdet D hD) x) j).mp hj.symm⟩

private abbrev Q := ModuleCat.of ℚ ℚ

/-- On the actual proper compact modification, the native rational fourth
intersection class lifts to degree six with support on its algebraic strict
transform. The supported class restricts to the specified pullback. -/
theorem witnessGlobalAlgebraicStrict_relative_lift (x : compactWitnessIH4) :
    let ρ₀ := ρ h₀ h₁ hA hdet D hD
    let X₀ := X h₀ h₁ hA hdet D hD
    let B₀ := B h₀ h₁ hA hdet D hD
    ∃ y : relativeSingularCohomology Q X₀ B₀ 6,
      relativeSingularCohomologyMap Q (𝟙 X₀)
        (A := ρ₀ ⁻¹' (ambientComplement : Set ambientTop)) (B := B₀)
        (fun _ hy => compactProjection_complement h₀ h₁ hA hdet D hD hy) 6 y =
      relativeSingularCohomologyMap Q ρ₀
        (A := ρ₀ ⁻¹' (ambientComplement : Set ambientTop)) (B := ambientComplement)
        (fun _ hy => hy) 6 (compactIntrinsicIH4RelativeGermKernelEquiv x).val :=
  compactIntrinsicIH4_relative_lift_to_modification _ _
    (fun _ hy => compactProjection_complement h₀ h₁ hA hdet D hD hy)
    (compactProjection_exceptional h₀ h₁ hA hdet D hD) x

#print axioms witnessGlobalAlgebraicStrict_relative_lift

end

end MumfordUpstream.CubicWitnessFiniteAffineAmbient
