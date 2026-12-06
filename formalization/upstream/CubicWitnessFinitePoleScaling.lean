import MumfordUpstream.CubicWitnessFiniteAlgebraicDoublePole
import MumfordUpstream.CubicWitnessFiniteAnalyticDoublePole

/-! The ordinary algebraic equation and the actual analytic defining
function give the same double-pole fraction on the common complement. -/

namespace MumfordUpstream.CubicAmbientTopology

open CubicWitnessFiniteAffineAmbient
open CubicAlgebraicAnalyticEquations (witnessCoefficients scaledFiniteWitness)
open Mumford.Cubic MvPolynomial

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

theorem witnessFiniteAmbientDefiningFunction_eq_algebraic (x : AmbientModel) :
    ambientDefiningFunction finiteEChart x = (150 : ℂ) *
      eval (witnessAffineToAmbientModel.symm x) (witnessFiniteAffineEquation witnessCoefficients) := by
  let a := witnessAffineToAmbientModel.symm x
  calc
    _ = ambientDefiningFunction finiteEChart (witnessAffineToAmbientModel a) :=
      congrArg (ambientDefiningFunction finiteEChart) (witnessAffineToAmbientModel.apply_symm_apply x).symm
    _ = witnessAffineEquation a := ambientDefiningFunction_on_witnessAffine a
    _ = _ := by
      rw [witnessFiniteEquation_eval]
      exact scaledFiniteWitness (a 0) 1 (a 1) (a 2) (a 3) (a 4)

/-- The normalized analytic scalar represents the literal algebraic
double-pole fraction in the transported volume frame. -/
theorem witnessFiniteAnalyticScalar_fraction (P : MvPolynomial (Fin 5) ℂ)
    (x : affineComplement finiteEChart) :
    witnessFinitePoleAnalyticScalar P x.val / (ambientDefiningFunction finiteEChart x.val)^2 =
      ((LinearMap.det witnessAffineToAmbientModel.symm.toLinearEquiv.toLinearMap) *
        eval (witnessAffineToAmbientModel.symm x.val) P) /
      (eval (witnessAffineToAmbientModel.symm x.val) (witnessFiniteAffineEquation witnessCoefficients))^2 := by
  let t := eval (witnessAffineToAmbientModel.symm x.val) (witnessFiniteAffineEquation witnessCoefficients)
  have ha : ambientDefiningFunction finiteEChart x.val ≠ 0 := x.property
  have h := witnessFiniteAmbientDefiningFunction_eq_algebraic x.val
  have ht : t ≠ 0 := by
    intro hz
    apply ha
    change ambientDefiningFunction finiteEChart x.val = (150 : ℂ) * t at h
    rw [h,hz,mul_zero]
  rw [witnessFinitePoleAnalyticScalar,h,mul_pow]
  change ((150 : ℂ)^2 * _ * _) / ((150 : ℂ)^2 * t^2) = _ / t^2
  field_simp [ht]

#print axioms witnessFiniteAnalyticScalar_fraction

end
end MumfordUpstream.CubicAmbientTopology
