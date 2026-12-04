import MumfordUpstream.CubicAmbientSeparation

/-! # The regular cubic as a closed subspace of the punctured ambient space -/

namespace MumfordUpstream.CubicRegularAmbient

open CategoryTheory TopologicalSpace Topology Set
open MumfordUpstream.CubicAmbientTopology MumfordUpstream.CubicProjectiveTopology

noncomputable section

/-- The two singular points of the cubic, as points of the ambient space. -/
def ambientCubicSingularPoints : Set ambientTop := witnessInclusion '' compactWitnessPoints

theorem ambientCubicSingularPoints_finite : ambientCubicSingularPoints.Finite :=
  ((finite_singleton compactWitnessPoint1).insert compactWitnessPoint0).image _

/-- The complement in the ambient space of the cubic's two singular points. -/
def ambientRegularOpen : Opens ambientTop :=
  ⟨ambientCubicSingularPointsᶜ, (witnessInclusion_isClosedMap _
    (isClosed_compactWitness_of_finite ((finite_singleton compactWitnessPoint1).insert compactWitnessPoint0))).isOpen_compl⟩

abbrev ambientRegularTop := (Opens.toTopCat ambientTop).obj ambientRegularOpen
abbrev cubicRegularTop := (Opens.toTopCat compactWitnessTop).obj compactWitnessRegularOpen

theorem mem_ambientRegularOpen_iff (x : CompactWitness) :
    witnessInclusion x ∈ ambientRegularOpen ↔ x ∈ compactWitnessRegularOpen := by
  change witnessInclusion x ∉ witnessInclusion '' compactWitnessPoints ↔ x ∉ compactWitnessPoints
  apply not_congr
  constructor
  · rintro ⟨a, ha, hx⟩
    exact witnessInclusion_isClosedEmbedding.injective hx ▸ ha
  · exact fun h => ⟨x, h, rfl⟩

/-- The cubic on the actual open ambient space after removing the two singular points. -/
def regularCubicInclusion : cubicRegularTop ⟶ ambientRegularTop :=
  TopCat.ofHom ⟨fun x => ⟨witnessInclusion x.val, (mem_ambientRegularOpen_iff x.val).mpr x.property⟩,
    (witnessInclusion_isClosedEmbedding.continuous.comp continuous_subtype_val).subtype_mk _⟩

theorem regularCubicInclusion_range :
    range regularCubicInclusion = Subtype.val ⁻¹' range witnessInclusion := by
  ext x
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a.val, rfl⟩
  · rintro ⟨a, ha⟩
    have ha' : a ∈ compactWitnessRegularOpen :=
      (mem_ambientRegularOpen_iff a).mp (ha.symm ▸ x.property)
    exact ⟨⟨a, ha'⟩, Subtype.ext ha⟩

/-- Removing the singular points makes the inclusion of the regular cubic a closed embedding. -/
theorem regularCubicInclusion_isClosedEmbedding : IsClosedEmbedding regularCubicInclusion := by
  refine ⟨IsEmbedding.of_comp regularCubicInclusion.hom.continuous continuous_subtype_val ?_, ?_⟩
  · exact witnessInclusion_isClosedEmbedding.isEmbedding.comp IsEmbedding.subtypeVal
  · rw [regularCubicInclusion_range]
    exact witnessInclusion_isClosedEmbedding.isClosed_range.preimage continuous_subtype_val

theorem ambientComplement_le_regularOpen : ambientComplement ≤ ambientRegularOpen := by
  intro x hx hS
  obtain ⟨a, _, rfl⟩ := hS
  exact hx ⟨a, rfl⟩

/-- The two ambient inclusions and the two intrinsic inclusions form a commuting square. -/
theorem regularCubicInclusion_square :
    regularCubicInclusion ≫ ambientRegularOpen.inclusion' =
      compactWitnessRegularInclusion ≫ (TopCat.ofHom ⟨witnessInclusion, witnessInclusion_isClosedEmbedding.continuous⟩) := rfl

#print axioms regularCubicInclusion_isClosedEmbedding
#print axioms regularCubicInclusion_square

end

end MumfordUpstream.CubicRegularAmbient
