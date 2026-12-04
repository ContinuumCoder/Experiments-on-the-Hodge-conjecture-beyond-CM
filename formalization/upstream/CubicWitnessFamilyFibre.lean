import MumfordUpstream.CubicFamilyDeligne
import MumfordUpstream.CubicWitnessSingularPoints
import MumfordUpstream.CubicWitnessNeighborhood
import MumfordUpstream.CubicProjectiveTwoSections

/-! Identification of the reference member of the moving cubic with the
compact witness, as an embedded space with its two marked points and deck
involution. -/

namespace MumfordUpstream.CubicAmbientTopology

open CategoryTheory Set TopologicalSpace MvPolynomial
open Mumford.Cubic Mumford.CubicPlaneConfiguration Mumford.DeligneIntersectionComplex
open MumfordUpstream.CubicProjectiveTopology MumfordUpstream.CubicRelativePurity
open MumfordUpstream.CubicAnalyticJets MumfordUpstream.CubicAlgebraicAnalyticEquations

noncomputable section

set_option backward.isDefEq.respectTransparency false

theorem cubicWitnessAnalyticLocus_eq_range :
    cubicAnalyticLocus (coefficients cubicWitnessPlaneParameter.rows cubicWitnessPlaneParameter.2) =
      Set.range witnessInclusion := by
  have hc : coefficients cubicWitnessPlaneParameter.rows cubicWitnessPlaneParameter.2 =
      witnessCoefficients := coefficients_at_witness
  rw [hc]
  ext z
  obtain ⟨a, ha⟩ := ambientAnalyticCharts_cover z
  rw [ambientAnalyticChart_source] at ha
  obtain ⟨x, rfl⟩ := ha
  rw [cubicAnalyticLocus_chart, ← ambientDefiningFunction_zero_iff]
  unfold cubicAnalyticEquation ambientDefiningFunction
  rw [witness_chartPolynomial_eq, map_mul, eval_C, mul_eq_zero, or_iff_right]
  norm_num

theorem movingSectionAmbientPoint_at_witness (j : Fin 2) :
    movingSectionAmbientPoint cubicWitnessPlaneParameter.rows cubicWitnessPlaneParameter.2 j =
      witnessInclusion (if j = 0 then compactWitnessPoint0 else compactWitnessPoint1) := by
  have hc : actualFramedCenter cubicWitnessPlaneParameter.rows cubicWitnessPlaneParameter.2 j =
      if j = 0 then witnessPoint0Coordinates else witnessPoint1Coordinates := witnessCenter_eq j
  rw [movingSectionAmbientPoint, movingSectionChart, add_zero, hc]
  fin_cases j
  · exact witnessAffine_chart_matches_embedding witnessAffinePoint0
  · exact witnessAffine_chart_matches_embedding witnessAffinePoint1

theorem movingSections_at_witness :
    Set.range (movingSectionAmbientPoint cubicWitnessPlaneParameter.rows cubicWitnessPlaneParameter.2) =
      witnessInclusion '' compactWitnessPoints := by
  ext z
  constructor
  · rintro ⟨j, rfl⟩
    rw [movingSectionAmbientPoint_at_witness]
    fin_cases j <;> simp [compactWitnessPoints]
  · rintro ⟨w, hw, rfl⟩
    rw [compactWitnessPoints, mem_insert_iff, mem_singleton_iff] at hw
    rcases hw with rfl | rfl
    · exact ⟨0, by simpa using movingSectionAmbientPoint_at_witness 0⟩
    · exact ⟨1, by simpa using movingSectionAmbientPoint_at_witness 1⟩

/-- The homeomorphism identifies the actual points through their common
embedding in the compact projective bundle. -/
def cubicWitnessFamilyHomeomorph : CompactWitness ≃ₜ CubicFamilyFibre cubicWitnessPlaneParameter :=
  witnessInclusion_isClosedEmbedding.isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr cubicWitnessAnalyticLocus_eq_range.symm)

@[simp] theorem cubicWitnessFamilyHomeomorph_apply_val (x : CompactWitness) :
    (cubicWitnessFamilyHomeomorph x).val = witnessInclusion x := rfl

theorem cubicWitnessFamilyHomeomorph_deck (x : CompactWitness) :
    cubicWitnessFamilyHomeomorph (compactWitnessInvolution x) =
      cubicFamilyFibreInvolution cubicWitnessPlaneParameter (cubicWitnessFamilyHomeomorph x) := by
  apply Subtype.ext
  exact witnessInclusion_equivariant x

theorem cubicWitnessFamilyHomeomorph_regular (x : CompactWitness) :
    x ∈ compactWitnessRegularOpen ↔ cubicWitnessFamilyHomeomorph x ∈ cubicFamilyOpen cubicWitnessPlaneParameter := by
  change x ∉ compactWitnessPoints ↔
    (cubicWitnessFamilyHomeomorph x).val ∉
      Set.range (movingSectionAmbientPoint cubicWitnessPlaneParameter.rows cubicWitnessPlaneParameter.2)
  rw [cubicWitnessFamilyHomeomorph_apply_val, movingSections_at_witness]
  exact (not_congr witnessInclusion_isClosedEmbedding.injective.mem_set_image).symm

def cubicWitnessFamilyRegularHomeomorph :
    compactWitnessRegularOpen ≃ₜ cubicFamilyOpen cubicWitnessPlaneParameter :=
  cubicWitnessFamilyHomeomorph.subtype cubicWitnessFamilyHomeomorph_regular

theorem cubicWitnessFamilyRegularHomeomorph_deck (x : compactWitnessRegularOpen) :
    cubicWitnessFamilyRegularHomeomorph (compactWitnessRegularInvolution x) =
      cubicFamilyOpenInvolution cubicWitnessPlaneParameter (cubicWitnessFamilyRegularHomeomorph x) :=
  Subtype.ext (cubicWitnessFamilyHomeomorph_deck x.val)

/-- The fixed and moving Deligne constructions use the same reference fibre
and the same regular open. -/
def cubicWitnessFamilyIHEquiv (n : ℤ) :
    compactWitnessIntersectionCohomology n ≃ₗ[ℚ]
      cubicFamilyIntersectionCohomology cubicWitnessPlaneParameter n :=
  rationalIntersectionCohomologyHomeomorphism compactWitnessRegularInclusion
    (cubicFamilyOpenInclusion cubicWitnessPlaneParameter)
    compactWitnessRegularInclusion_isOpenEmbedding
    (cubicFamilyOpenInclusion_isOpenEmbedding cubicWitnessPlaneParameter)
    (TopCat.isoOfHomeo cubicWitnessFamilyRegularHomeomorph)
    (TopCat.isoOfHomeo cubicWitnessFamilyHomeomorph)
    (by ext x; rfl) 4 n

#print axioms cubicWitnessFamilyHomeomorph_deck
#print axioms cubicWitnessFamilyRegularHomeomorph_deck
#print axioms cubicWitnessFamilyIHEquiv

end

end MumfordUpstream.CubicAmbientTopology

