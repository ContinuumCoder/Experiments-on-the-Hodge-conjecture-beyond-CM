import MumfordUpstream.CubicWitnessStrictCenterSmooth
import MumfordUpstream.CubicWitnessStrictOutside
import MumfordUpstream.CubicWitnessOutsideRegularPoint
import MumfordUpstream.CubicCompactPivotRegularLocus
import MumfordUpstream.CubicAlgebraicProper

/-! The actual compact strict divisor is smooth over the complex
numbers for the two certified Newton corrections. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory Limits
open CubicAlgebraicFormsModel CubicAlgebraicBaseProjection CubicAlgebraicDivisorGlobal
open CubicAlgebraicAnalyticEquations (witnessCoefficients)
open CubicCompactPivotChart
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open OAI.PiExponent.ProjectiveLine (structureMap)

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000
set_option maxRecDepth 10000

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)

private abbrev M := witnessCompactModification h₀ h₁ hA hdet D hD
private abbrev X := witnessGlobalAlgebraicStrictTransform h₀ h₁ hA hdet D hD
private abbrev J := witnessGlobalAlgebraicStrictInclusion h₀ h₁ hA hdet D hD
private abbrev cubic := cubicDivisorToAmbient witnessCoefficients
private abbrev orig := cubicDivisorProjection witnessCoefficients ≫ structureMap ℂ

theorem witnessStrictSmoothLocus_off_centers
    (w : Spec (.of ℂ) ⟶ X h₀ h₁ hA hdet D hD)
    (hw : w ≫ witnessStrictStructure h₀ h₁ hA hdet D hD = 𝟙 _)
    (hc : ((w ≫ J h₀ h₁ hA hdet D hD) ≫ (M h₀ h₁ hA hdet D hD).toBase) (IsLocalRing.closedPoint ℂ) ∉
      witnessCompactPoints) :
    w (IsLocalRing.closedPoint ℂ) ∈ (witnessStrictStructure h₀ h₁ hA hdet D hD).smoothLocus := by
  let m := M h₀ h₁ hA hdet D hD
  let i := J h₀ h₁ hA hdet D hD
  let s := witnessStrictStructure h₀ h₁ hA hdet D hD
  obtain ⟨f, w', H, hf, hW, hCmp⟩ := witnessStrictOutside_liftPoint h₀ h₁ hA hdet D hD w hc
  let q := pullback.snd m.outside.ι cubic
  let r := w' ≫ q
  let : IsOpenImmersion f := hf
  have hr : (r ≫ cubic) ≫ cubicAmbientToComplex = 𝟙 _ := by
    change ((w' ≫ q) ≫ cubic) ≫ cubicAmbientToComplex = _
    rw [hCmp, Category.assoc, Category.assoc]
    exact hw
  have hrc : (r ≫ cubic) (IsLocalRing.closedPoint ℂ) ∉ witnessCompactPoints := by
    change ((w' ≫ q) ≫ cubic) (IsLocalRing.closedPoint ℂ) ∉ witnessCompactPoints
    rw [hCmp]
    exact hc
  obtain ⟨z, hz, hreg, hj⟩ := witnessOriginalPoint_analytic_regular r hr hrc
  have hy := mem_smoothLocus_of_analytic_regular witnessCoefficients r hz hreg hj
  rw [Subsingleton.elim (default : Spec (.of ℂ)) (IsLocalRing.closedPoint ℂ)] at hy
  have hBase : q ≫ orig = f ≫ s := by
    have hq : q ≫ cubic = pullback.fst m.outside.ι cubic ≫ m.outside.ι := (pullback.condition).symm
    have hF : f ≫ i = pullback.fst m.outside.ι cubic ≫ m.outsideInclusion := H.w
    change q ≫ (cubic ≫ cubicAmbientProjection) ≫ structureMap ℂ =
      f ≫ i ≫ m.toBase ≫ cubicAmbientToComplex
    simp only [Category.assoc]
    rw [← cubicAmbient_structure_eq, ← Category.assoc q, hq, ← Category.assoc f, hF,
      Category.assoc (pullback.fst m.outside.ι cubic) m.outsideInclusion, m.modelInclusion_toBase_assoc true]
    exact Category.assoc _ _ _
  let t := w' (IsLocalRing.closedPoint ℂ)
  let : LocallyOfFinitePresentation orig := by
    have he : orig = cubic ≫ cubicAmbientToComplex := by
      rw [cubicAmbient_structure_eq]
      exact Category.assoc _ _ _
    rw [he]
    infer_instance
  have hT : t ∈ q ⁻¹ᵁ orig.smoothLocus := hy
  rw [Scheme.Hom.preimage_smoothLocus_eq] at hT
  have ht' : t ∈ f ⁻¹ᵁ s.smoothLocus := by
    rw [Scheme.Hom.preimage_smoothLocus_eq]
    simpa only [hBase] using hT
  change (w' ≫ f) (IsLocalRing.closedPoint ℂ) ∈ s.smoothLocus at ht'
  rwa [hW] at ht'

omit h₀ h₁ hA hdet D hD in
/-- A single actual strict divisor is smooth everywhere, including both
fibres over the centers of the compact cubic. -/
theorem exists_witnessStrictSmooth :
    ∃ (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
      (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
      (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
      (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2),
      Smooth (witnessStrictStructure h₀ h₁ hA hdet D hD) := by
  obtain ⟨h₀,h₁,hA,hdet,D,hD,hCenter⟩ := exists_witnessStrictSmooth_over_centers
  refine ⟨h₀,h₁,hA,hdet,D,hD,?_⟩
  apply smooth_of_closedPoint_smoothLocus
  intro w hw
  by_cases hc : ((w ≫ J h₀ h₁ hA hdet D hD) ≫ (M h₀ h₁ hA hdet D hD).toBase) (IsLocalRing.closedPoint ℂ) ∈
      witnessCompactPoints
  · exact hCenter w hw hc
  · exact witnessStrictSmoothLocus_off_centers h₀ h₁ hA hdet D hD w hw hc

theorem witnessStrictStructure_proper :
    IsProper (witnessStrictStructure h₀ h₁ hA hdet D hD) := by
  let : IsClosedImmersion (J h₀ h₁ hA hdet D hD) :=
    inferInstanceAs (IsClosedImmersion (witnessGlobalStrictParameter h₀ h₁ hA hdet D hD).imageι)
  change IsProper (J h₀ h₁ hA hdet D hD ≫ (M h₀ h₁ hA hdet D hD).toBase ≫ cubicAmbientToComplex)
  rw [cubicAmbient_structure_eq]
  infer_instance

#print axioms witnessStrictSmoothLocus_off_centers
#print axioms exists_witnessStrictSmooth
#print axioms witnessStrictStructure_proper

end

end MumfordUpstream.CubicWitnessFiniteAffineAmbient
