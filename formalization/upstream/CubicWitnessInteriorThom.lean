import MumfordUpstream.CubicWitnessInteriorCohomology
import MumfordUpstream.CubicWitnessRegularTopologicalThom

/-! The original cubic admits an intrinsic intersection-cohomology
map through the ordinary Thom comparison on its smooth locus. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open CategoryTheory TopologicalSpace
open CubicAmbientTopology CubicProjectiveTopology CubicRegularAmbient
open CubicRelativePointSigns
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open OAI.AlgebraicTopology.Duality.Poincare.CompactSupportCohomology

noncomputable section

set_option backward.isDefEq.respectTransparency false

private abbrev Q := ModuleCat.of ℚ ℚ

/-- The degree-four intersection class first restricts to the actual
regular cubic, then maps by the ordinary complex Thom comparison. -/
def compactWitnessIH4ToRelativeViaRegularThom : compactWitnessIH4 ⟶
    relativeSingularCohomology Q ambientTop (ambientComplement : Set ambientTop) 6 :=
  compactWitnessIH4ToRegularBetti ≫ witnessRegularCubicCompactRelativeThomIso.hom

theorem compactWitnessIH4ToRelativeViaRegularThom_injective :
    Function.Injective compactWitnessIH4ToRelativeViaRegularThom.hom :=
  (ConcreteCategory.bijective_of_isIso witnessRegularCubicCompactRelativeThomIso.hom).injective.comp
    compactWitnessIH4ToRegularBetti_injective

/-- The image is the ordinary Thom transport of interior cohomology
on the regular cubic, expressed by the actual compact-support map. -/
theorem compactWitnessIH4ToRelativeViaRegularThom_range :
    compactWitnessIH4ToRelativeViaRegularThom.hom.range =
      (compactSupportedCohomologyForget Q cubicRegularTop 4).hom.range.map
        witnessRegularCubicCompactRelativeThomIso.hom.hom := by
  rw [compactWitnessIH4ToRelativeViaRegularThom, ModuleCat.hom_comp, LinearMap.range_comp,
    compactWitnessIH4ToRegularBetti_range_eq_compactSupport]

/-- An actual intersection cohomology class produces a compact ambient
relative class with both singular germs zero by the regular Thom map. -/
theorem compactWitnessIH4ToRelativeViaRegularThom_zero_germs (x : compactWitnessIH4) :
    globalRelativeClass 6 (compactWitnessIH4ToRelativeViaRegularThom x) = 0 := by
  have h : compactWitnessIH4ToRegularBetti x ∈
      (compactSupportedCohomologyForget Q cubicRegularTop 4).hom.range := by
    rw [← compactWitnessIH4ToRegularBetti_range_eq_compactSupport]
    exact ⟨x, rfl⟩
  obtain ⟨c,hc⟩ := h
  change compactSupportedCohomologyForget Q cubicRegularTop 4 c =
    compactWitnessIH4ToRegularBetti x at hc
  change globalRelativeClass 6 (witnessRegularCubicCompactRelativeThomIso.hom
    (compactWitnessIH4ToRegularBetti x)) = 0
  rw [← hc]
  exact witnessRegularCubicCompactRelativeThomIso_zero_germs c

#print axioms compactWitnessIH4ToRelativeViaRegularThom_injective
#print axioms compactWitnessIH4ToRelativeViaRegularThom_range
#print axioms compactWitnessIH4ToRelativeViaRegularThom_zero_germs

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
