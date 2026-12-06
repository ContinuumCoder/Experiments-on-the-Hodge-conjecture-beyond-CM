import MumfordUpstream.CubicAmbientPivotAnalyticEquation
import MumfordUpstream.CubicWitnessFinitePoleScaling
import MumfordUpstream.CubicWitnessFiniteDoublePoleEvaluation

/-! The two centre evaluations lie in the same affine pivot chart
used for the ordinary analytic top-pole coefficient. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory MvPolynomial
open CubicAlgebraicAmbient CubicAmbientTopology CubicCompactPivotChart
open Mumford.Cubic Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

theorem witnessFiniteAffineEmbedding_eq_pivot : witnessFiniteAffineEmbedding =
    Spec.map witnessAffinePolynomialEquiv.toRingEquiv.toCommRingCatIso.inv ≫ ambientPivotChart false 0 := rfl

theorem witnessOriginalFiniteOpen_eq_pivot :
    witnessOriginalFiniteOpen = (ambientPivotAffineOpen false 0).1 := by
  change witnessFiniteAffineEmbedding.opensRange = ambientPivotChart false 0 ''ᵁ ⊤
  rw [Scheme.Hom.image_top_eq_opensRange]
  calc
    _ = (Spec.map witnessAffinePolynomialEquiv.toRingEquiv.toCommRingCatIso.inv ≫ ambientPivotChart false 0).opensRange := by
      apply SetLike.coe_injective
      simp only [Scheme.Hom.coe_opensRange,witnessFiniteAffineEmbedding_eq_pivot]
    _ = _ := Scheme.Hom.opensRange_comp_of_isIso _ _

theorem witnessAmbientCentre_native (j : Fin 2) :
    (compactAmbientPointHomeomorph (compactWitnessAmbientSingularPoint j)).left = witnessOriginalCentrePoint j := by
  let x := witnessFiniteAmbientEvaluation (actualFramedCenter (witnessRows ℂ) 8 j)
  have h := compactAmbientPointHomeomorph_witnessAffine x
  have hP : (witnessFiniteAmbientAnalyticPatch x).val = compactWitnessAmbientSingularPoint j := by
    rw [show x = _ from rfl,witnessFiniteAmbientAnalyticPatch_eval,← witnessAnalyticChart_exactCentre]
    change _ = CubicRelativePurity.projectivePatchMap false 0
      (modelToPatch 0 ((modelToPatch 0).symm _))
    rw [ContinuousLinearEquiv.apply_symm_apply]
    rfl
  rw [hP] at h
  have H := congrArg (fun p => p.left) h
  change _ = x.left ≫ witnessFiniteAmbientOpenOver.left at H
  have hE : witnessFiniteAmbientOpenOver.left = witnessFiniteAffineEmbedding :=
    witnessFiniteAmbientAffineIso_embedding
  rw [hE] at H
  exact H

#print axioms witnessOriginalFiniteOpen_eq_pivot
#print axioms witnessAmbientCentre_native

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
