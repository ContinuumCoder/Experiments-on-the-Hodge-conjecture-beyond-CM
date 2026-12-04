import MumfordUpstream.CubicWitnessFiniteAmbientPoints
import MumfordUpstream.CubicWitnessProperModification
import MumfordUpstream.CubicWitnessSingularPoints

/-! Under the finite-chart analytification, the two reduced algebraic centers
are the two analytic cubic singularities. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory MvPolynomial
open CubicAmbientTopology CubicProjectiveTopology CubicRelativePurity
open Mumford.Cubic Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

/-- The unique underlying scheme point of the complex base. -/
def witnessComplexBasePoint : Spec (.of ℂ) := ⟨⊥, inferInstance⟩

private abbrev U := schemeComplexPoints (affineSchemeOver ℂ NewtonAmbientRing)
private abbrev v (j : Fin 2) := actualFramedCenter (witnessRows ℂ) 8 j

private theorem witnessCenterEvaluation_point (j : Fin 2) :
    (witnessFiniteAmbientEvaluation (v j)).left witnessComplexBasePoint = witnessFinitePoint j := by
  change PrimeSpectrum.comap (MvPolynomial.eval (v j)) witnessComplexBasePoint = _
  rfl

private theorem witnessCenterPoint_eq_evaluation (x : U) (j : Fin 2)
    (hx : x.left witnessComplexBasePoint = witnessFinitePoint j) :
    x = witnessFiniteAmbientEvaluation (v j) := by
  let e := affineSchemePointHomeomorph NewtonAmbientRing
  let χ := e.symm x
  have hχ : e χ = x := e.apply_symm_apply x
  have hk : RingHom.ker χ.toRingHom = RingHom.ker (MvPolynomial.eval (v j)) := by
    rw [← hχ] at hx
    change PrimeSpectrum.comap χ.toRingHom witnessComplexBasePoint = witnessFinitePoint j at hx
    exact congrArg PrimeSpectrum.asIdeal hx
  have hEval : χ = MvPolynomial.aeval (v j) := by
    apply MvPolynomial.algHom_ext
    intro i
    have hp : MvPolynomial.X i - MvPolynomial.C (v j i) ∈ RingHom.ker χ.toRingHom := by
      rw [hk]
      simp [RingHom.mem_ker]
    have hC : χ (MvPolynomial.C (v j i)) = v j i := χ.commutes _
    simpa only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, map_sub, aeval_X,
      hC, sub_eq_zero] using hp
  exact hχ.symm.trans (congrArg e hEval)

private theorem witnessCenterEvaluation_analytic (j : Fin 2) :
    (witnessFiniteAmbientAnalyticPatch (witnessFiniteAmbientEvaluation (v j))).val =
      compactWitnessAmbientSingularPoint j := by
  rw [witnessFiniteAmbientAnalyticPatch_eval,
    show v j = if j = 0 then witnessPoint0Coordinates else witnessPoint1Coordinates from witnessCenter_eq j]
  have h (a : WitnessAffine) : projectivePatchMap false 0 (witnessToFinitePatch a.val) =
      witnessInclusion (finiteChartInclusion (affineWitnessToFiniteChart a)) := by
    have he : ambientChartParametrization finiteEChart (witnessAffineToAmbientModel a.val) =
        projectivePatchMap false 0 (witnessToFinitePatch a.val) := by
      change projectivePatchMap false 0 ((modelToPatch 0) ((modelToPatch 0).symm (witnessToFinitePatch a.val))) = _
      rw [ContinuousLinearEquiv.apply_symm_apply]
    exact he.symm.trans (witnessAffine_chart_matches_embedding a)
  fin_cases j
  · exact h witnessAffinePoint0
  · exact h witnessAffinePoint1

/-- A complex point over an algebraic center maps to the indicated
singularity, and each singularity has precisely this center. -/
theorem witnessFiniteAmbientAnalyticPatch_center_iff (x : U) (j : Fin 2) :
    x.left witnessComplexBasePoint = witnessFinitePoint j ↔
      (witnessFiniteAmbientAnalyticPatch x).val = compactWitnessAmbientSingularPoint j := by
  constructor
  · intro hx
    rw [witnessCenterPoint_eq_evaluation x j hx, witnessCenterEvaluation_analytic]
  · intro hx
    have he : x = witnessFiniteAmbientEvaluation (v j) := by
      apply witnessFiniteAmbientAnalyticPatch.injective
      apply Subtype.ext
      exact hx.trans (witnessCenterEvaluation_analytic j).symm
    rw [he, witnessCenterEvaluation_point]

/-- The preimage of the open where the proper modification is the identity
is the finite analytic patch with its two singular points removed. -/
theorem witnessFiniteAmbientAnalyticPatch_outside_iff (x : U) :
    witnessFiniteAffineEmbedding (x.left witnessComplexBasePoint) ∈ witnessModelOutside ↔
      (witnessFiniteAmbientAnalyticPatch x).val ∉ Set.range compactWitnessAmbientSingularPoint := by
  change (¬ ∃ j, witnessFiniteAffineEmbedding (witnessFinitePoint j) =
      witnessFiniteAffineEmbedding (x.left witnessComplexBasePoint)) ↔
    (¬ ∃ j, compactWitnessAmbientSingularPoint j = (witnessFiniteAmbientAnalyticPatch x).val)
  apply not_congr
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨j, ((witnessFiniteAmbientAnalyticPatch_center_iff x j).mp
      (witnessFiniteAffineEmbedding.isOpenEmbedding.injective hj.symm)).symm⟩
  · rintro ⟨j, hj⟩
    exact ⟨j, congrArg witnessFiniteAffineEmbedding
      (((witnessFiniteAmbientAnalyticPatch_center_iff x j).mpr hj.symm).symm)⟩

#print axioms witnessFiniteAmbientAnalyticPatch_center_iff
#print axioms witnessFiniteAmbientAnalyticPatch_outside_iff

end

end MumfordUpstream.CubicWitnessFiniteAffineAmbient
