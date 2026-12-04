import Mumford.DeligneIntersectionBoundary
import MumfordUpstream.CubicWitnessSingularPoints

/-! # The two intrinsic point restrictions on the compact cubic -/

namespace MumfordUpstream.CubicProjectiveTopology

open CategoryTheory TopologicalSpace Mumford.DeligneIntersectionComplex

noncomputable section

theorem compactWitness_regular_or_singular (x : compactWitnessTop) :
    x ∈ Set.range compactWitnessRegularInclusion ∨ x ∈ Set.range compactWitnessSingularPoint := by
  by_cases h : x ∈ compactWitnessRegularOpen
  · exact Or.inl ⟨⟨x, h⟩, rfl⟩
  · right
    change x ∉ compactWitnessPointsᶜ at h
    have hx : x ∈ compactWitnessPoints := by simpa using h
    rcases (show x = compactWitnessPoint0 ∨ x = compactWitnessPoint1 from by
      simpa [compactWitnessPoints] using hx) with rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

abbrev compactWitnessDirectImageH4 := directImageCohomology compactWitnessRegularInclusion 4

abbrev compactWitnessIntrinsicPointH4 (i : Fin 2) :=
  deligneBoundaryPoint compactWitnessRegularInclusion 4 (compactWitnessSingularPoint i)

/-- The actual restrictions to the two singular points of the native rational boundary. -/
def compactWitnessIntrinsicPointRestrictions : compactWitnessDirectImageH4 →ₗ[ℚ]
    ((i : Fin 2) → compactWitnessIntrinsicPointH4 i) :=
  directImageToBoundaryPoints compactWitnessRegularInclusion 4 compactWitnessSingularPoint

def compactWitnessIH4ToDirectImage : compactWitnessIH4 →ₗ[ℚ] compactWitnessDirectImageH4 :=
  (intersectionToDirectImage compactWitnessRegularInclusion compactWitnessRegularInclusion_isOpenEmbedding 4 4).hom

theorem compactWitnessIH4ToDirectImage_injective : Function.Injective compactWitnessIH4ToDirectImage :=
  intersectionToDirectImage_injective compactWitnessRegularInclusion compactWitnessRegularInclusion_isOpenEmbedding 4 4
    (by norm_num)

theorem compactWitnessIH4ToDirectImage_exact :
    compactWitnessIH4ToDirectImage.range = compactWitnessIntrinsicPointRestrictions.ker :=
  intersectionToDirectImage_exact_pointRestrictions compactWitnessRegularInclusion
    compactWitnessRegularInclusion_isOpenEmbedding 4 (by norm_num) compactWitnessSingularPoint
    compactWitness_regular_or_singular

/-- Intersection cohomology of the compact cubic is the joint kernel of the
two intrinsic rational point restrictions. -/
def compactWitnessIH4PointKernelEquiv : compactWitnessIH4 ≃ₗ[ℚ] compactWitnessIntrinsicPointRestrictions.ker :=
  intersectionCohomologyPointKernelEquiv compactWitnessRegularInclusion compactWitnessRegularInclusion_isOpenEmbedding
    4 (by norm_num) compactWitnessSingularPoint compactWitness_regular_or_singular

end

end MumfordUpstream.CubicProjectiveTopology
