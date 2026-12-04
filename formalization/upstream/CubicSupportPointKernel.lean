import Mumford.AmbientSupportTruncation
import MumfordUpstream.CubicNativeSupportPurity
import MumfordUpstream.CubicWitnessSingularPoints

/-! # The actual global support-to-point kernel for the compact cubic -/

namespace MumfordUpstream.CubicAmbientTopology

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Mumford.DeligneIntersectionComplex Mumford.DerivedOpenSupport
open MumfordUpstream.CubicProjectiveTopology MumfordUpstream.CubicNativeSupportPurity

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- In degree six the actual support sheaf has zero stalk at every other point of the ambient space. -/
theorem compactAmbientH5Point_isZero_off_singularPoints (x : ambientTop)
    (hx : x ∉ Set.range compactWitnessAmbientSingularPoint) :
    IsZero (ambientComplementPoint ambientComplementInclusion 6 x) := by
  by_cases hz : x ∈ Set.range witnessInclusion
  · obtain ⟨a, rfl⟩ := hz
    rcases compactWitness_regular_or_singular a with ⟨u, rfl⟩ | ⟨i, rfl⟩
    · have h := compactWitnessNativeSupportStalk_isZero u.val u.property 6 (by decide)
      change IsZero (ambientComplementPoint ambientComplementInclusion 6 (witnessInclusion u.val))
      exact h.of_iso (compactWitnessComplementPointSupportIso u.val 6 (by decide))
    · exact False.elim (hx ⟨i, rfl⟩)
  · let u : ambientComplement := ⟨x, hz⟩
    exact ambientComplementPoint_isZero_over_open ambientComplementInclusion
      ambientComplementInclusion_isOpenEmbedding 6 (by decide) u

/-- The specific global support-to-point map of the compact cubic has the
lower-support-truncation image as its kernel. -/
def compactWitnessSupportTruncationPointKernelEquiv :
    (rationalHypercohomology ambientTop 6).obj (rationalSupportTruncation ambientComplementInclusion 6) ≃ₗ[ℚ]
      compactWitnessSupportToAmbientPoints.ker :=
  supportTruncationPointKernelEquiv ambientComplementInclusion ambientComplementInclusion_isOpenEmbedding 6 (by decide)
    compactWitnessAmbientSingularPoint compactAmbientH5Point_isZero_off_singularPoints

#print axioms compactWitnessSupportTruncationPointKernelEquiv

end

end MumfordUpstream.CubicAmbientTopology
