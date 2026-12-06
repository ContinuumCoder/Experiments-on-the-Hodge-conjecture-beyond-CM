import MumfordUpstream.ComplexNormalChartStalk
import MumfordUpstream.LogarithmicAlgebraicRealization

/-! The meridian generator reaches the ordinary relative cohomology
stalk with the explicit complex orientation normalization. -/

namespace MumfordUpstream.ComplexNormalChartCohomology

open CategoryTheory Set
open MumfordUpstream.LogarithmicMeridian
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.NormalPairRecenter
open OAI.AlgebraicGeometry.CycleClass.Geometric.LocalHomology.Cycles
open OAI.AlgebraicGeometry.HodgeConjecture.DegreeTwo
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeOpenSupport
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeStalk

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1900000

private abbrev C := ModuleCat.of ℂ ℂ
private abbrev P₀ := TopCat.of ℂ
private abbrev U₀ : Set P₀ := {0}ᶜ
private abbrev θ := rationalToComplexRelativeCohomology P₀ U₀ 2
  ((-WindingResidue.Constructions.ExponentialCocycle.windingNormalCoefficient) •
    WindingResidue.Constructions.ExponentialCocycle.planeNormalClass)

theorem normalizedMeridianBettiClass_relativeBoundary_complex :
    relativeCohomologyConnecting C P₀ U₀ 1 normalizedMeridianBettiClass = θ := by
  obtain ⟨a,ha,hb,_⟩ := normalizedMeridianBettiClass_has_Thom_boundary
  exact (congrArg (relativeCohomologyConnecting C P₀ U₀ 1) ha.symm).trans
    ((rationalToComplexRelativeCohomology_connecting P₀ U₀ 1 a).symm.trans
      (congrArg (rationalToComplexRelativeCohomology P₀ U₀ 2) hb))

variable {M N E : Type} [TopologicalSpace N] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : M → N} {x : M} (P : ImmersionNormalPair E ℂ f x)

theorem normalChartComplexMeridian_relativeBoundary (a : ℂ) :
    relativeCohomologyConnecting C (TopCat.of P.neighborhood) P.relativeComplement 1
      (normalChartComplexMeridianIso P a) = P.normalCohomologyMap C 2 (a • θ) := by
  rw [normalChartComplexMeridianIso_apply,map_smul,map_smul]
  have h := ConcreteCategory.congr_hom
    (relativeCohomologyConnecting_naturality C P.normalCoordinate P.normalCoordinate_mapsTo 1)
    normalizedMeridianBettiClass
  exact congrArg (a • ·) (h.symm.trans
    (congrArg (P.normalCohomologyMap C 2) normalizedMeridianBettiClass_relativeBoundary_complex))

theorem normalChartComplexMeridian_relativeStalkBoundary (a : ℂ) :
    (relativeSheafStalkCohomologyIso C (TopCat.of N) (range f)ᶜ (f x) 2).hom
      ((normalChartComplexRelativeCochainStalkIso P 2).hom (a • θ)) =
      (relativeCohomologyPresheaf C (TopCat.of N) (range f)ᶜ 2).germ
        P.openNeighborhood (f x) P.point_mem_neighborhood
        (relativeCohomologyConnecting C (TopCat.of P.neighborhood) P.relativeComplement 1
          (normalChartComplexMeridianIso P a)) := by
  rw [normalChartComplexMeridian_relativeBoundary]
  let e := relativeSheafStalkCohomologyIso C (TopCat.of N) (range f)ᶜ (f x) 2
  let g := (relativeCohomologyPresheaf C (TopCat.of N) (range f)ᶜ 2).germ P.openNeighborhood (f x) P.point_mem_neighborhood
  change e.hom (e.inv (g (P.normalCohomologyMap C 2 (a • θ)))) = _
  exact ConcreteCategory.congr_hom e.inv_hom_id _

#print axioms normalChartComplexMeridian_relativeStalkBoundary

end
end MumfordUpstream.ComplexNormalChartCohomology
