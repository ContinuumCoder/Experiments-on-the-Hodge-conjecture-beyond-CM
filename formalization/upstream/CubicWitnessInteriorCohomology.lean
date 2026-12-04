import MumfordUpstream.CubicWitnessRegularManifold
import MumfordUpstream.CubicIntersectionBoundary
import MumfordUpstream.CubicAmbientSeparation
import MumfordUpstream.LerayFiberRestriction

/-! The intrinsic middle intersection cohomology of the compact witness
is the interior Betti cohomology of its actual smooth open. -/

namespace MumfordUpstream.CubicProjectiveTopology

open CategoryTheory TopologicalSpace Topology
open Mumford.DeligneIntersectionComplex Mumford.LerayFiberRestriction
open CubicAmbientTopology CubicAmbientSeparation CubicWitnessFiniteAffineAmbient
open CompactPunctureGerms
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.ChartLocalContractible
open OAI.AlgebraicTopology.Duality.Poincare.CompactSupportCohomology

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

private abbrev U := (Opens.toTopCat compactWitnessTop).obj compactWitnessRegularOpen
private abbrev j := compactWitnessRegularInclusion
private abbrev Q := ModuleCat.of ℚ ℚ

local instance : CompactSpace compactWitnessTop := compactWitness_compactSpace

local instance : T2Space CompactWitness := by
  let : T2Space CompactAmbient := compactAmbient_t2Space
  exact witnessInclusion_isClosedEmbedding.isEmbedding.t2Space

local instance : MetrizableSpace U := by
  let : MetrizableSpace CompactAmbient := compactAmbient_metrizableSpace
  let : MetrizableSpace CompactWitness := witnessInclusion_isClosedEmbedding.isEmbedding.metrizableSpace
  change MetrizableSpace compactWitnessRegularOpen
  infer_instance

local instance : ChartedSpace (RegularSmoothness.NativeModel witnessOriginalRegularOver) U :=
  witnessOriginalRegularPointHomeomorph.symm.chartedSpace

local instance : LocallyPathConnectedSpace U :=
  locallyPathConnectedSpace_of_chartedSpace (RegularSmoothness.NativeModel witnessOriginalRegularOver) U

local instance : StronglyLocallyContractibleSpace U :=
  stronglyLocallyContractibleSpace_of_chartedSpace (RegularSmoothness.NativeModel witnessOriginalRegularOver) U

private def I : InjectiveResolution (constantRationalSheaf U) :=
  injectiveResolution (constantRationalSheaf U)

/-- Restriction from the compact Deligne intersection complex to ordinary
singular cohomology of the actual regular open in degree four. -/
def compactWitnessIH4ToRegularBetti : compactWitnessIH4 ⟶ Basic.singularCohomology Q U 4 :=
  firstStepToBetti j I 4 compactWitnessPoint0

theorem compactWitnessIH4ToRegularBetti_injective :
    Function.Injective compactWitnessIH4ToRegularBetti.hom :=
  firstStepToBetti_injective j I 4 compactWitnessPoint0

/-- A middle intersection class on the compact cubic gives exactly an
ordinary class on the regular locus that is representable with compact support. -/
theorem compactWitnessIH4ToRegularBetti_range_eq_compactSupport :
    compactWitnessIH4ToRegularBetti.hom.range = (compactSupportedCohomologyForget Q U 4).hom.range := by
  have hComplement (s : compactWitnessTop) : s ∉ compactWitnessRegularOpen ↔
      s = compactWitnessPoint0 ∨ s = compactWitnessPoint1 := by
    change s ∉ compactWitnessPointsᶜ ↔ _
    simp only [Set.mem_compl_iff, not_not, compactWitnessPoints, Set.mem_insert_iff,
      Set.mem_singleton_iff]
  rw [compactSupport_range_eq_two_germ_kernel compactWitnessRegularOpen
    compactWitnessPoint0 compactWitnessPoint1 compactWitnessPoints_ne hComplement 4]
  apply Submodule.ext
  intro x
  change x ∈ (firstStepToBetti j I 4 compactWitnessPoint0).hom.range ↔
    x ∈ (bettiNeighborhoodGerm j 4 compactWitnessPoint0).hom.ker ⊓
      (bettiNeighborhoodGerm j 4 compactWitnessPoint1).hom.ker
  rw [firstStepToBetti_range_iff_all_germs_zero]
  constructor
  · intro h
    exact ⟨h compactWitnessPoint0,h compactWitnessPoint1⟩
  · intro h s
    rcases compactWitness_regular_or_singular s with ⟨u,rfl⟩ | ⟨i,rfl⟩
    · exact bettiNeighborhoodGerm_of_open_image j compactWitnessRegularInclusion_isOpenEmbedding I 4
        (by decide) u x
    · fin_cases i
      · exact h.1
      · exact h.2

/-- The canonical restriction identifies intersection cohomology with the
image of compact supports on the regular open. -/
def compactWitnessIH4InteriorEquiv :
    compactWitnessIH4 ≃ₗ[ℚ] (compactSupportedCohomologyForget Q U 4).hom.range :=
  LinearEquiv.ofInjective compactWitnessIH4ToRegularBetti.hom compactWitnessIH4ToRegularBetti_injective ≪≫ₗ
    LinearEquiv.ofEq _ _ compactWitnessIH4ToRegularBetti_range_eq_compactSupport

#print axioms compactWitnessIH4InteriorEquiv
#print axioms compactWitnessIH4ToRegularBetti_range_eq_compactSupport

end
end MumfordUpstream.CubicProjectiveTopology
