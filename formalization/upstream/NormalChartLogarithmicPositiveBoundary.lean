import MumfordUpstream.NormalChartMeridianStalkBoundary
import MumfordUpstream.CubicMovingMeridianOrientation

/-! The literal logarithmic residue fixes a nonzero normalization
of the positive normal-line boundary in ordinary complex Betti cohomology. -/

namespace MumfordUpstream.ComplexNormalChartCohomology

open CategoryTheory Set
open MumfordUpstream.LogarithmicMeridian
open MumfordUpstream.CubicAmbientTopology
open MumfordUpstream.CubicDivisorLocalOrientation
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.NormalPairRecenter
open OAI.AlgebraicGeometry.CycleClass.Geometric.LocalHomology.Cycles
open OAI.AlgebraicGeometry.HodgeConjecture.DegreeTwo
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeOpenSupport

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

private abbrev C := ModuleCat.of ℂ ℂ
private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev P₀ := TopCat.of ℂ
private abbrev U₀ : Set P₀ := {0}ᶜ
private abbrev c := WindingResidue.Constructions.ExponentialCocycle.windingNormalCoefficient
private abbrev κ : ℂ := 2 * (Real.pi : ℂ) * Complex.I

/-- The positive normal class uses the rational normal basis of the
ordinary relative group. Its multiplier includes the period of dz/z. -/
def logarithmicPositiveOrientationFactor : ℂ := κ * (-(c : ℂ))

theorem logarithmicPositiveOrientationFactor_ne_zero :
    logarithmicPositiveOrientationFactor ≠ 0 := by
  unfold logarithmicPositiveOrientationFactor
  exact mul_ne_zero
    (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero)
    (neg_ne_zero.mpr (by exact_mod_cast WindingResidue.Constructions.ExponentialCocycle.windingNormalCoefficient_ne_zero))

variable {M N E : Type} [TopologicalSpace N] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : M → N} {x : M} (P : ImmersionNormalPair E ℂ f x)

/-- In the actual regular normal chart, the Betti class of a logarithmic
form of constant residue b has ordinary boundary equal to b times the
fixed nonzero normalization of the positive complex normal class. -/
theorem normalChartLogarithmicResidue_positiveBoundary (b : ℂ) :
    relativeCohomologyConnecting C (TopCat.of P.neighborhood) P.relativeComplement 1
      (normalChartComplexMeridianIso P (κ * b)) =
    (logarithmicPositiveOrientationFactor * b) •
      P.normalCohomologyMap C 2 (rationalToComplexRelativeCohomology P₀ U₀ 2 normalLineOrientation) := by
  rw [normalChartComplexMeridian_relativeBoundary, map_smul]
  rw [cubicNormalLineOrientation_eq_meridianNormalClass]
  let v := WindingResidue.Constructions.ExponentialCocycle.planeNormalClass
  let f := rationalToComplexRelativeCohomology P₀ U₀ 2
  change (κ * b) • P.normalCohomologyMap C 2 (f ((-c) • v)) =
    (logarithmicPositiveOrientationFactor * b) • P.normalCohomologyMap C 2 (f v)
  rw [map_smul]
  rw [← Rat.cast_smul_eq_qsmul ℂ, Rat.cast_neg, map_smul, smul_smul]
  congr 1
  unfold logarithmicPositiveOrientationFactor
  ring

/-- The positive residue normalization is unchanged on the actual
relative cohomology presheaf stalk. -/
theorem normalChartLogarithmicResidue_positiveBoundary_germ (b : ℂ) :
    let L := relativeCohomologyPresheaf C (TopCat.of N) (Set.range f)ᶜ 2
    let g := L.germ P.openNeighborhood (f x) P.point_mem_neighborhood
    g (relativeCohomologyConnecting C (TopCat.of P.neighborhood) P.relativeComplement 1
      (normalChartComplexMeridianIso P (κ * b))) =
    (logarithmicPositiveOrientationFactor * b) •
      g (P.normalCohomologyMap C 2 (rationalToComplexRelativeCohomology P₀ U₀ 2 normalLineOrientation)) := by
  intro L g
  have h := congrArg g (normalChartLogarithmicResidue_positiveBoundary P b)
  exact h.trans (g.hom.map_smul _ _)

#print axioms logarithmicPositiveOrientationFactor_ne_zero
#print axioms normalChartLogarithmicResidue_positiveBoundary
#print axioms normalChartLogarithmicResidue_positiveBoundary_germ

end
end MumfordUpstream.ComplexNormalChartCohomology

