import MumfordUpstream.CubicCompactInteriorFilteredLift
import MumfordUpstream.ProjectiveAlgebraicFilteredClasses
import MumfordUpstream.RationalBettiComplexification

/-! The ordinary truncated algebraic classes give a prescribed
complexified intrinsic class on the regular open. -/

namespace MumfordUpstream.CubicAmbientTopology

open AlgebraicGeometry CategoryTheory Set
open Mumford.Betti Mumford.CubicPlaneConfiguration
open MumfordUpstream.ProjectiveBettiPure MumfordUpstream.HodgeFiltrationVariation
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.FiltrationExtension
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.ComplexMultiplication.CohomologyBaseChange.CM
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.LinearAlgebra.Foundations.HodgeStructureOf.HodgeStructure
open scoped TensorProduct

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000

private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev C := ModuleCat.of ℂ ℂ

theorem cubicInterior_exists_projectiveAlgebraicTruncation
    (q : CubicPlaneParameter)
    (hJ : cubicProjectiveJacobianLocus (coefficients q.rows q.2) = range (movingSectionAmbientPoint q.rows q.2))
    (W : Variety) (u : movingCubicRegularOver q hJ ⟶ W.toOver)
    {G : Pure (cubicFamilyIntersectionCohomology q 4) 4} (hG : CubicInteriorHodgeRealization q hJ W u G)
    (k : ℤ) (x : ℂ ⊗[ℚ] cubicFamilyIntersectionCohomology q 4) (hx : x ∈ pureFiltration G k) :
    ∃ a : algebraicTruncatedCohomology W.toOver 4 k,
      schemeBettiMap C 4 u (projectiveTruncationBettiClass W 4 k a) =
      singularCohomologyComplexification (schemePointSpace (movingCubicRegularOver q hJ)) 4
        ((cubicIH4ToAlgebraicRegularBetti q hJ).hom.baseChange ℂ x) := by
  let b := (cubicIH4ToAlgebraicRegularBetti q hJ).hom.baseChange ℂ x
  let r := (schemeBettiMap Q 4 u).hom.baseChange ℂ
  obtain ⟨y,hy,he⟩ := cubicInteriorFiltration_le_projectiveRestriction q hJ W u hG k ⟨x,hx,rfl⟩
  have hy' := projectiveFiltration_le_algebraicTruncationRange W 4 (by decide) k ⟨y,hy,rfl⟩
  obtain ⟨a,ha⟩ := hy'
  refine ⟨a,?_⟩
  rw [ha]
  change Functor.singularCohomologyPullback C (schemeComplexPointsFunctor.map u) 4
      (singularCohomologyComplexification (schemePointSpace W.toOver) 4 y) =
    singularCohomologyComplexification (schemePointSpace (movingCubicRegularOver q hJ)) 4 b
  rw [singularCohomologyComplexification_naturality]
  exact congrArg (singularCohomologyComplexification (schemePointSpace (movingCubicRegularOver q hJ)) 4) he

#print axioms cubicInterior_exists_projectiveAlgebraicTruncation

end
end MumfordUpstream.CubicAmbientTopology
