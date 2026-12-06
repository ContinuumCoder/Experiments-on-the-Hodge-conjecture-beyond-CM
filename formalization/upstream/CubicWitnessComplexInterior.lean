import MumfordUpstream.CubicWitnessInteriorLift
import MumfordUpstream.RationalBettiComplexification
import OAI.AlgebraicGeometry.ComplexMultiplication.CohomologyBaseChange

/-! Scalar extension of the actual interior intersection class and its
ordinary lift to the compact strict transform. -/

namespace MumfordUpstream

open CategoryTheory TopologicalSpace
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicGeometry.ComplexMultiplication.CohomologyBaseChange.CM
open Mumford.DualCoefficientExtension
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2100000

private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev C := ModuleCat.of ℂ ℂ

namespace CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CubicProjectiveTopology
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

private abbrev U := TopCat.of compactWitnessRegularOpen

/-- The actual intrinsic ordinary interior class with complex coefficients. -/
def compactWitnessComplexIH4ToRegularBetti :
    ℂ ⊗[ℚ] compactWitnessIH4 →ₗ[ℂ] Basic.singularCohomology C U 4 :=
  (singularCohomologyComplexification U 4).comp (compactWitnessIH4ToRegularBetti.hom.baseChange ℂ)

theorem compactWitnessComplexIH4ToRegularBetti_injective :
    Function.Injective compactWitnessComplexIH4ToRegularBetti := by
  let f := compactWitnessIH4ToRegularBetti.hom
  obtain ⟨g,hg⟩ := f.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr compactWitnessIH4ToRegularBetti_injective)
  have h : (g.baseChange ℂ).comp (f.baseChange ℂ) = LinearMap.id := by
    rw [← LinearMap.baseChange_comp,hg,LinearMap.baseChange_id]
  exact (singularCohomologyComplexification_injective_of_dualEvaluation U 4).comp
    (Function.LeftInverse.injective (fun x => LinearMap.congr_fun h x))

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)

private abbrev Y := TopCat.of (schemeComplexPoints (Over.mk (witnessStrictStructure h₀ h₁ hA hdet D hD)))

/-- The ordinary lift of each rational middle class gives an ordinary lift
with complex coefficients on the same actual projective strict transform. -/
theorem witnessComplexIH4_has_interiorStrictBettiLift (x : ℂ ⊗[ℚ] compactWitnessIH4) :
    ∃ y : Basic.singularCohomology C (Y h₀ h₁ hA hdet D hD) 4,
      Functor.singularCohomologyPullback C (witnessStrictRegularBettiInclusion h₀ h₁ hA hdet D hD) 4 y =
        compactWitnessComplexIH4ToRegularBetti x := by
  let Y₀ := Y h₀ h₁ hA hdet D hD
  let j := witnessStrictRegularBettiInclusion h₀ h₁ hA hdet D hD
  induction x using TensorProduct.inductionOn with
  | add a b ha hb =>
    obtain ⟨y,hy⟩ := ha
    obtain ⟨z,hz⟩ := hb
    exact ⟨y + z, by rw [map_add, map_add, hy, hz]⟩
  | tmul a x =>
    obtain ⟨y,hy⟩ := witnessIH4_has_interiorStrictBettiLift h₀ h₁ hA hdet D hD x
    refine ⟨singularCohomologyComplexification Y₀ 4 (a ⊗ₜ[ℚ] y), ?_⟩
    rw [singularCohomologyComplexification_naturality j 4]
    change singularCohomologyComplexification U 4
      ((Functor.singularCohomologyPullback Q j 4).hom.baseChange ℂ (a ⊗ₜ[ℚ] y)) =
      singularCohomologyComplexification U 4 (compactWitnessIH4ToRegularBetti.hom.baseChange ℂ (a ⊗ₜ[ℚ] x))
    rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul]
    exact congrArg (fun v => singularCohomologyComplexification U 4 (a ⊗ₜ[ℚ] v)) hy

#print axioms compactWitnessComplexIH4ToRegularBetti_injective
#print axioms witnessComplexIH4_has_interiorStrictBettiLift

end CubicWitnessFiniteAffineAmbient
end
end MumfordUpstream
