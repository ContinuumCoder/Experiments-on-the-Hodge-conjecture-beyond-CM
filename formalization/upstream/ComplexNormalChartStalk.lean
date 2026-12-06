import MumfordUpstream.ComplexNormalChartCohomology
import OAI.AlgebraicTopology.Cohomology.Singular.RelativeStalk

/-! Cofinal normal neighborhoods compute the actual relative complex
singular cohomology stalk of a smooth divisor. -/

namespace MumfordUpstream.ComplexNormalChartCohomology

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Set
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.NormalPairRecenter
open OAI.AlgebraicGeometry.CycleClass.Geometric.LocalHomology.Cycles
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeOpenSupport
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open OAI.AlgebraicTopology.Cohomology.Singular.StalkRestrictionIso
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeStalk
open OAI.AlgebraicTopology.Cohomology.Singular.SheafQuasiIso

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

private abbrev C := ModuleCat.of ℂ ℂ

variable {M N E : Type} [TopologicalSpace N] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : M → N} {x : M} (P : ImmersionNormalPair E ℂ f x)

private abbrev presheaf (n : ℕ) := relativeCohomologyPresheaf C (TopCat.of N) (range f)ᶜ n

theorem normalChartComplexRelativeRestriction_isIso (Q : ImmersionNormalPair E ℂ f x)
    (hQP : Q.neighborhood ⊆ P.neighborhood) (hChart : Q.ambientChart = P.ambientChart) (n : ℕ) :
    IsIso ((presheaf (f := f) n).map (homOfLE (show Q.openNeighborhood ≤ P.openNeighborhood from hQP)).op) := by
  let j := subspaceMap (𝟙 (TopCat.of N)) hQP
  let hj : MapsTo j Q.relativeComplement P.relativeComplement := fun _ h => h
  let r := relativeSingularCohomologyMap C j hj n
  change IsIso r
  have h : P.normalCohomologyMap C n ≫ r = Q.normalCohomologyMap C n := by
    change relativeSingularCohomologyMap C P.normalCoordinate P.normalCoordinate_mapsTo n ≫
      relativeSingularCohomologyMap C j hj n = _
    rw [relativeSingularCohomologyMap_comp]
    unfold ImmersionNormalPair.normalCohomologyMap
    congr 1
    exact P.normalCoordinate_comp_neighborhoodInclusion Q hQP hChart
  let : IsIso (P.normalCohomologyMap C n) := normalChartComplexRelativePullback_isIso P n
  let : IsIso (P.normalCohomologyMap C n ≫ r) := h.symm ▸ normalChartComplexRelativePullback_isIso Q n
  exact IsIso.of_isIso_comp_left (P.normalCohomologyMap C n) r

/-- The actual germ from the relative cohomology of the normal
neighborhood is an isomorphism with complex coefficients. -/
theorem normalChartComplexRelativeGerm_isIso (n : ℕ) :
    IsIso ((presheaf (f := f) n).germ P.openNeighborhood (f x) P.point_mem_neighborhood) := by
  apply germ_isIso_of_cofinal_restrictions
  intro U hxU
  obtain ⟨r,hr,hle,hsub⟩ := P.exists_restrictRadius_subset U (U.isOpen.mem_nhds hxU)
  let Q := P.restrictRadius r hr hle
  have hQP := P.restrictRadius_neighborhood_subset r hr hle
  exact ⟨Q.openNeighborhood,Q.point_mem_neighborhood,hQP,hsub,
    normalChartComplexRelativeRestriction_isIso P Q hQP rfl n⟩

/-- Normal-coordinate comparison with the cohomology of the literal
sheafified relative singular cochains at the center. -/
def normalChartComplexRelativeCochainStalkIso (n : ℕ) :
    relativeSingularCohomology C (TopCat.of ℂ) ({0}ᶜ : Set ℂ) n ≅
      (sheafStalkCochainComplex
        (sheafifiedCochainComplex
          (relativePresheafComplex C (TopCat.of N) (range f)ᶜ)) (f x)).homology n :=
  (@asIso _ _ _ _ (P.normalCohomologyMap C n) (normalChartComplexRelativePullback_isIso P n)) ≪≫
    (@asIso _ _ _ _ ((presheaf (f := f) n).germ P.openNeighborhood (f x) P.point_mem_neighborhood)
      (normalChartComplexRelativeGerm_isIso P n)) ≪≫
    (relativeSheafStalkCohomologyIso C (TopCat.of N) (range f)ᶜ (f x) n).symm

#print axioms normalChartComplexRelativeCochainStalkIso

end
end MumfordUpstream.ComplexNormalChartCohomology
