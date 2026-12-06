import MumfordUpstream.CubicWitnessStrictCodimension
import MumfordUpstream.CubicWitnessStrictFilteredOpen
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-! The actual projective strict transform has complex dimension four. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory Limits
open CubicAlgebraicAmbient CubicAlgebraicFormsModel CubicAlgebraicBaseProjection
open CubicAlgebraicDivisorGlobal CubicAlgebraicDivisorCharts CubicCompactPivotChart
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open OAI.AlgebraicGeometry.Foundations.Scheme
open OAI.AlgebraicGeometry.CycleClass.Thom.Affine.DimensionBridge.Constructions
open OAI.PiExponent.ProjectiveLine (structureMap)

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000

private theorem ambientFinitePivot_trdeg : Algebra.trdeg ℂ (PivotRing 4) = 5 := by
  let ι := Option {j : Fin 5 // j ≠ (4 : Fin 5)}
  let e : MvPolynomial ι ℂ ≃ₐ[ℂ] PivotRing 4 := MvPolynomial.optionEquivRight ℂ _
  rw [← e.trdeg_eq, MvPolynomial.trdeg_of_isDomain, Cardinal.mk_fintype, Cardinal.lift_natCast]
  exact congrArg (fun n : ℕ => (n : Cardinal)) (show Fintype.card ι = 5 by decide)

private theorem cubicAmbient_transcendenceDimension :
    letI := cubicAmbientScheme_isIntegral
    TranscendenceDimension.schemeTranscendenceDimension cubicAmbientToComplex = 5 := by
  let : IsIntegral cubicAmbientScheme := cubicAmbientScheme_isIntegral
  let a := ambientPivotChart true 4
  have h := OpenFunctionField.schemeTranscendenceDimension_openImmersion a cubicAmbientToComplex
  have ha : a ≫ cubicAmbientToComplex = Spec.map (CommRingCat.ofHom
      (algebraMap ℂ (PivotRing 4))) := by
    rw [cubicAmbient_structure_eq, ambientPivotChart_over]
  rw [ha, schemeTranscendenceDimension_spec_algebra, ambientFinitePivot_trdeg] at h
  exact h.symm.trans (by norm_num)

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)

private theorem modification_transcendenceDimension :
    letI := witnessModification_isIntegral h₀ h₁ hA hdet D hD
    TranscendenceDimension.schemeTranscendenceDimension
      (witnessModificationStructure h₀ h₁ hA hdet D hD) = 5 := by
  let m := witnessCompactModification h₀ h₁ hA hdet D hD
  let st := witnessModificationStructure h₀ h₁ hA hdet D hD
  let : IsIntegral cubicAmbientScheme := cubicAmbientScheme_isIntegral
  let : IsIntegral m.globalModel := witnessModification_isIntegral h₀ h₁ hA hdet D hD
  let d := cubicDivisorToAmbient CubicAlgebraicAnalyticEquations.witnessCoefficients
  let : Nonempty (↥(pullback (C := Scheme) m.outside.ι d)) := nonempty_witnessCubicOutside
  let : Nonempty m.outside.toScheme := Nonempty.map (pullback.fst m.outside.ι d) inferInstance
  let : IsIntegral m.outside.toScheme := isIntegral_of_isOpenImmersion m.outside.ι
  have h := OpenFunctionField.schemeTranscendenceDimension_openImmersion m.outsideInclusion st
  have he : m.outsideInclusion ≫ st = m.outside.ι ≫ cubicAmbientToComplex := by
    rw [← Category.assoc,m.modelInclusion_toBase true]
    rfl
  rw [he, OpenFunctionField.schemeTranscendenceDimension_openImmersion] at h
  exact h.symm.trans cubicAmbient_transcendenceDimension

theorem witnessStrictProjectiveVariety_complexDimension
    (hS : Smooth (witnessStrictStructure h₀ h₁ hA hdet D hD)) :
    (witnessStrictProjectiveVariety h₀ h₁ hA hdet D hD hS).complexDimension = 4 := by
  let : IsIntegral (witnessCompactModification h₀ h₁ hA hdet D hD).globalModel :=
    witnessModification_isIntegral h₀ h₁ hA hdet D hD
  let : IsIntegral (witnessGlobalAlgebraicStrictTransform h₀ h₁ hA hdet D hD) :=
    witnessStrict_isIntegral h₀ h₁ hA hdet D hD
  let n := TranscendenceDimension.schemeTranscendenceDimension
    (witnessStrictStructure h₀ h₁ hA hdet D hD)
  have h := witnessStrictStructure_codimension h₀ h₁ hA hdet D hD
  change TranscendenceDimension.schemeTranscendenceDimension
    (witnessModificationStructure h₀ h₁ hA hdet D hD) - n = 1 at h
  rw [modification_transcendenceDimension h₀ h₁ hA hdet D hD] at h
  change 5 - n = 1 at h
  rw [IntegralProjective.IntegralProjectiveVariety.complexDimension_eq_transcendenceDimension]
  change n = 4
  omega

#print axioms witnessStrictProjectiveVariety_complexDimension

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
