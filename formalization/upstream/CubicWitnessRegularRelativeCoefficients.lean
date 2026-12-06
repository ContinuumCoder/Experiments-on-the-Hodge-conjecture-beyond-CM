import MumfordUpstream.CubicIntrinsicOddComplement
import MumfordUpstream.CubicWitnessInteriorThomComplex

/-! Compatibility of the two regular relative readouts with scalar extension. -/

namespace MumfordUpstream.CubicIntrinsicOddComplement

open CategoryTheory TopologicalSpace
open CubicAmbientTopology CubicProjectiveTopology CubicRegularAmbient
open CubicIntrinsicIHRelativeDeck CubicRelativePointSigns CubicWitnessFiniteAffineAmbient
open RelativeBettiCoefficientExtension
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev C := ModuleCat.of ℂ ℂ
private abbrev X := ambientTop
private abbrev Y := ambientRegularTop
private abbrev O := (ambientComplement : Set X)
private abbrev j : Y ⟶ X := ambientRegularOpen.inclusion'
private abbrev U := j ⁻¹' O
private abbrev restriction (K : Type) [Field K] :=
  relativeSingularCohomologyMap (ModuleCat.of K K) j (A := U) (B := O) (fun _ hx => hx) 6

/-- The map to the original regular ambient pair uses actual relative
singular cohomology with its ordinary coefficient extension. -/
theorem compactIntrinsicComplexIH4_restrict_regular (x : ComplexWitnessIH4) :
    restriction ℂ (compactIntrinsicComplexIH4ToRelative x) =
      relativeCohomologyCoefficientMap ℂ Y U 6
        (((restriction ℚ).hom.comp (compactWitnessIH4ToRelative
          compactIntrinsicIH4RelativeGermKernelEquiv)).baseChange ℂ x) := by
  have h := relativeCohomologyCoefficientMap_naturality ℂ j (U := U) (W := O)
    (fun _ hx => hx) 6
    ((compactWitnessIH4ToRelative compactIntrinsicIH4RelativeGermKernelEquiv).baseChange ℂ x)
  simpa only [compactIntrinsicComplexIH4ToRelative,compactWitnessComplexIH4ToRelative,
    LinearMap.baseChange_comp,LinearMap.comp_apply] using h

/-- The same coefficient compatibility holds for the compactly supported
readout through the ordinary regular Thom isomorphism. -/
theorem compactWitnessComplexIH4ToRelativeViaRegularThom_restrict (x : ComplexWitnessIH4) :
    restriction ℂ (compactWitnessComplexIH4ToRelativeViaRegularThom x) =
      relativeCohomologyCoefficientMap ℂ Y U 6
        (((restriction ℚ).hom.comp compactWitnessIH4ToRelativeViaRegularThom.hom).baseChange ℂ x) := by
  have h := relativeCohomologyCoefficientMap_naturality ℂ j (U := U) (W := O)
    (fun _ hx => hx) 6 (compactWitnessIH4ToRelativeViaRegularThom.hom.baseChange ℂ x)
  simpa only [compactWitnessComplexIH4ToRelativeViaRegularThom,LinearMap.baseChange_comp,
    LinearMap.comp_apply] using h

#print axioms compactIntrinsicComplexIH4_restrict_regular
#print axioms compactWitnessComplexIH4ToRelativeViaRegularThom_restrict

end
end MumfordUpstream.CubicIntrinsicOddComplement
