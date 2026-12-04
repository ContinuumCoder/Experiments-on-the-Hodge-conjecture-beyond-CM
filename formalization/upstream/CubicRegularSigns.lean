import MumfordUpstream.CubicSupportPointKernel
import MumfordUpstream.CubicRegularAmbient

/-! # The deck sign on the regular ambient and cubic loci -/

namespace MumfordUpstream.CubicRegularSigns

open CategoryTheory TopologicalSpace Set
open MumfordUpstream.CubicAmbientTopology MumfordUpstream.CubicProjectiveTopology
open MumfordUpstream.CubicRegularAmbient

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-- Each of the actual two ambient singular points is fixed by the deck sign. -/
theorem ambientSign_fix_singularPoint (i : Fin 2) :
    ambientSignHomeomorphism (compactWitnessAmbientSingularPoint i) = compactWitnessAmbientSingularPoint i := by
  change ambientSignHomeomorphism (witnessInclusion (compactWitnessSingularPoint i)) =
    witnessInclusion (compactWitnessSingularPoint i)
  rw [← witnessInclusion_equivariant]
  apply congrArg witnessInclusion
  fin_cases i
  · exact compactWitnessInvolution_point0
  · exact compactWitnessInvolution_point1

private theorem ambientSign_mem_regular_iff (x : ambientTop) :
    x ∈ ambientRegularOpen ↔ ambientSignHomeomorphism x ∈ ambientRegularOpen := by
  change x ∉ witnessInclusion '' compactWitnessPoints ↔ ambientSignHomeomorphism x ∉ witnessInclusion '' compactWitnessPoints
  have hfix (y : CompactWitness) (hy : y ∈ compactWitnessPoints) :
      ambientSignHomeomorphism (witnessInclusion y) = witnessInclusion y := by
    change y ∈ insert compactWitnessPoint0 {compactWitnessPoint1} at hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl
    · exact ambientSign_fix_singularPoint 0
    · exact ambientSign_fix_singularPoint 1
  apply not_congr
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, hy, (hfix y hy).symm⟩
  · rintro ⟨y, hy, h⟩
    exact ⟨y, hy, ambientSignHomeomorphism.injective ((hfix y hy).trans h)⟩

/-- The actual deck homeomorphism preserves the ambient open obtained by removing the two points. -/
def ambientRegularSignHomeomorphism : ambientRegularOpen ≃ₜ ambientRegularOpen :=
  ambientSignHomeomorphism.subtype ambientSign_mem_regular_iff

/-- The deck homeomorphisms commute with the punctured-ambient inclusion. -/
theorem ambientRegularInclusion_equivariant :
    ambientRegularOpen.inclusion' ≫ (TopCat.isoOfHomeo (X := ambientTop) (Y := ambientTop) ambientSignHomeomorphism).hom =
      (TopCat.isoOfHomeo (X := ambientRegularTop) (Y := ambientRegularTop) ambientRegularSignHomeomorphism).hom ≫
        ambientRegularOpen.inclusion' := rfl

/-- The deck homeomorphisms commute with the actual regular cubic embedding. -/
theorem regularCubicInclusion_equivariant :
    regularCubicInclusion ≫
      (TopCat.isoOfHomeo (X := ambientRegularTop) (Y := ambientRegularTop) ambientRegularSignHomeomorphism).hom =
    (TopCat.isoOfHomeo (X := cubicRegularTop) (Y := cubicRegularTop) compactWitnessRegularInvolution).hom ≫ regularCubicInclusion := by
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  exact (witnessInclusion_equivariant x.val).symm

#print axioms ambientSign_fix_singularPoint
#print axioms regularCubicInclusion_equivariant

end

end MumfordUpstream.CubicRegularSigns
