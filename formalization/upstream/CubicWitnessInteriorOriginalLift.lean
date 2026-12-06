import MumfordUpstream.CubicWitnessInteriorCohomology
import OAI.AlgebraicTopology.Duality.Poincare.CompactSupportExcision

/-! Compact support gives ordinary lifts of middle intersection classes
to the original compact cubic. -/

namespace MumfordUpstream

open CategoryTheory TopologicalSpace Topology
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open OAI.AlgebraicTopology.Duality.Poincare.CompactSupportCohomology
open OAI.AlgebraicTopology.Duality.Poincare.CompactSupportColimit
open OAI.AlgebraicTopology.Duality.Poincare.CompactSupportExcision

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1750000

private abbrev Q := ModuleCat.of ℚ ℚ

/-- Extending a compact support to the containing space, forgetting it, and
restricting the class back to the open equals forgetting its support there. -/
theorem compactSupportOpenExtension_forget_restrict {T : TopCat.{0}} [T2Space T]
    (U : Opens T) (n : ℕ) :
    compactSupportOpenExtension U n ≫ compactSupportedCohomologyForget Q T n ≫
      Functor.singularCohomologyPullback Q U.inclusion' n =
      compactSupportedCohomologyForget Q (TopCat.of U) n := by
  apply compactSupportedCohomology_hom_ext Q (TopCat.of U) n
  intro K
  let e := compactSupportOpenStageIso U K n
  rw [compactSupportCohomologyι_openExtension_assoc, compactSupportCohomologyι_forget_assoc,
    compactSupportCohomologyι_forget]
  have h := congrArg (fun f => HomologicalComplex.homologyMap f n)
    (compactSupportOpenStageRestriction_inclusion U K)
  simp only [HomologicalComplex.homologyMap_comp] at h
  change e.hom ≫ relativeCohomologyInclusion Q (TopCat.of U) (K : Set U)ᶜ n =
    relativeCohomologyInclusion Q T (openSupportImage U K : Set T)ᶜ n ≫
      Functor.singularCohomologyPullback Q U.inclusion' n at h
  rw [← h, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

namespace CubicProjectiveTopology

open CubicAmbientTopology CubicAmbientSeparation

local instance : T2Space CompactWitness := by
  let : T2Space CompactAmbient := compactAmbient_t2Space
  exact witnessInclusion_isClosedEmbedding.isEmbedding.t2Space

/-- The ordinary compact class obtained by excision from an interior class
restricts to the same Betti class on the actual geometric regular open. -/
theorem compactWitnessIH4_has_compactBettiLift (x : compactWitnessIH4) :
    ∃ y : Basic.singularCohomology Q compactWitnessTop 4,
      Functor.singularCohomologyPullback Q compactWitnessRegularInclusion 4 y =
        compactWitnessIH4ToRegularBetti x := by
  obtain ⟨a,ha⟩ := (show compactWitnessIH4ToRegularBetti x ∈
    (compactSupportedCohomologyForget Q (TopCat.of compactWitnessRegularOpen) 4).hom.range from
      compactWitnessIH4ToRegularBetti_range_eq_compactSupport ▸
        LinearMap.mem_range_self _ x)
  refine ⟨compactSupportedCohomologyForget Q compactWitnessTop 4
    (compactSupportOpenExtension compactWitnessRegularOpen 4 a),?_⟩
  exact (ConcreteCategory.congr_hom
    (compactSupportOpenExtension_forget_restrict compactWitnessRegularOpen 4) a).trans ha

end CubicProjectiveTopology

#print axioms compactSupportOpenExtension_forget_restrict
#print axioms CubicProjectiveTopology.compactWitnessIH4_has_compactBettiLift

end
end MumfordUpstream
