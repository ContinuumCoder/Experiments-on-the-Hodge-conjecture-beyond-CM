import MumfordUpstream.ComplexOpenDerivedBettiStalk
import MumfordUpstream.NormalChartHolomorphicMeridianReadout
import MumfordUpstream.LogarithmicMeridianThom

/-! The holomorphic logarithmic generator stays nonzero in the
ordinary degree-one derived complement stalk of a normal chart. -/

namespace MumfordUpstream.ComplexNormalChartCohomology

open CategoryTheory TopologicalSpace Opposite TopCat.Presheaf
open MumfordUpstream.ComplexOpenBettiCohomologySheaf
open MumfordUpstream.HolomorphicBettiIntegration
open OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.NormalPairRecenter
open OAI.AlgebraicGeometry.CycleClass.Geometric.LocalHomology.Cycles
open OAI.AlgebraicTopology.Cohomology.Singular
open scoped Manifold ContDiff

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

private abbrev C := ModuleCat.of ℂ ℂ
private abbrev κ : ℂ := 2 * (Real.pi : ℂ) * Complex.I

variable {M N E F : Type} [TopologicalSpace N] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  {f : M → N} {x : M} (P : ImmersionNormalPair E ℂ f x) (U : Opens (TopCat.of N))
  (hU : (U : Set N) = (Set.range f)ᶜ)

private abbrev W := P.relativeComplement
private abbrev v : W P → MumfordUpstream.LogarithmicMeridian.puncturedPlane :=
  subspaceMap P.normalCoordinate P.normalCoordinate_mapsTo

variable [ChartedSpace F (W P)] [IsManifold 𝓘(ℂ,F) ∞ (W P)]
  (hv : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,ℂ) ∞ (v P))
  [MetrizableSpace (U : Type)] [StronglyLocallyContractibleSpace (U : Type)]

/-- Transport the literal holomorphic meridian to the open inverse
image, take its Betti germ, and apply the derived open comparison. -/
theorem ordinaryOpenBettiStalk_holomorphicMeridian_ne_zero (b : ℂ) (hb : b ≠ 0) :
    let B := openBettiCohomologyPresheaf U.inclusion' 1
    let a := holomorphicCohomologyToBetti F (W P) 1
      (Representatives.cochainClass _ 1 (normalChartHolomorphicMeridianCocycle P hv b))
    let d := Functor.singularCohomologyPullback C (normalChartComplementPreimageIso P U hU).hom 1
    (ordinaryOpenBettiStalkIso (TopCat.of N) U 1 (f x)).hom
      (B.germ P.openNeighborhood (f x) P.point_mem_neighborhood (d a)) ≠ 0 := by
  intro B a d
  apply ordinaryOpenBettiStalk_normalChart_ne_zero P U hU
  let e := (Functor.singularCohomologyFunctor C 1).mapIso (normalChartComplementPreimageIso P U hU).op
  have hd : d = e.hom := rfl
  have ha : a ≠ 0 := by
    change holomorphicCohomologyToBetti F (W P) 1
      (Representatives.cochainClass _ 1 (normalChartHolomorphicMeridianCocycle P hv b)) ≠ 0
    rw [normalChartHolomorphicMeridianCocycle_betti]
    have hκ : κ ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))
      Complex.I_ne_zero
    exact fun h => mul_ne_zero hκ hb ((normalChartComplexMeridianIso P).injective
      (h.trans (map_zero (normalChartComplexMeridianIso P)).symm))
  rw [hd]
  intro hz
  apply ha
  exact (ConcreteCategory.bijective_of_isIso e.hom).1 (hz.trans e.hom.hom.map_zero.symm)

#print axioms ordinaryOpenBettiStalk_holomorphicMeridian_ne_zero

end
end MumfordUpstream.ComplexNormalChartCohomology
