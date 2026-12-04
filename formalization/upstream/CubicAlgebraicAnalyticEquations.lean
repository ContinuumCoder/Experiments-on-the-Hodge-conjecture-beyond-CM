import Mumford.CubicJacobian
import MumfordUpstream.CubicAlgebraicEquations

/-! # The algebraic witness equations evaluate to the analytic chart equations -/

namespace MumfordUpstream.CubicAlgebraicAnalyticEquations

open Mumford.CubicDivisorTransition Mumford.Cubic
open CubicAlgebraicEquations CubicAlgebraicAmbient MvPolynomial

noncomputable section

def witnessCoefficients : CubicCoefficients ℂ where
  lambda := 8
  a5 := 1
  a5Base := 1 / 5
  u := ⟨0, 1 / 6, 2 / 3, 2 / 3, 1 / 2, -1 / 5⟩
  v := ⟨0, 0, 0, 1, 1, 0⟩
  a6 := ⟨0, 2 / 3, 5 / 3, -10 / 3, 0, 0⟩
  j7 := ⟨0, 5 / 2, 6, -10, -5 / 2, -1⟩
  j8 := ⟨0, 6, 14, -21, -7, -16 / 5⟩

theorem scaledFiniteWitness (h e b f x z : ℂ) :
    scaledCubicEquation h e b f x z = 150 * finiteEquation witnessCoefficients h e b f x z := by
  unfold scaledCubicEquation finiteEquation finiteLinear witnessCoefficients
  ring

theorem scaledInfinityWitness (k e b f x z : ℂ) :
    scaledCubicInfinity k e b f x z = 150 * infinityEquation witnessCoefficients k e b f x z := by
  unfold scaledCubicInfinity infinityEquation infinityLinear witnessCoefficients
  ring

private def evaluateOnModel (h : ℂ) (v : Fin 5 → ℂ) : MvPolynomial (Fin 5) chartBase →+* ℂ :=
  MvPolynomial.eval₂Hom (Polynomial.evalRingHom h) v

abbrev evaluateAmbientModel := evaluateOnModel

private theorem evaluateCoefficients (h : ℂ) (v : Fin 5 → ℂ) :
    (witnessCoefficients.map (C.comp Polynomial.C)).map (evaluateOnModel h v) = witnessCoefficients := by
  unfold witnessCoefficients CubicCoefficients.map LinearCoefficients.map
  simp [evaluateOnModel]

private theorem evaluateFiniteEquation (h : ℂ) (v : Fin 5 → ℂ) :
    evaluateOnModel h v (finiteHomogeneousCubic witnessCoefficients) =
      finiteEquation witnessCoefficients h (v 0) (v 1) (v 2) (v 3) (v 4) := by
  change evaluateOnModel h v (finiteEquation _ _ _ _ _ _ _) = _
  rw [map_finiteEquation, evaluateCoefficients]
  simp [evaluateOnModel]

private theorem evaluateInfinityEquation (k : ℂ) (v : Fin 5 → ℂ) :
    evaluateOnModel k v (infinityHomogeneousCubic witnessCoefficients) =
      infinityEquation witnessCoefficients k (v 0) (v 1) (v 2) (v 3) (v 4) := by
  change evaluateOnModel k v (infinityEquation _ _ _ _ _ _ _) = _
  rw [map_infinityEquation, evaluateCoefficients]
  simp [evaluateOnModel]

theorem finiteWitnessEvaluation (h : ℂ) (v : Fin 5 → ℂ) :
    scaledCubicEquation h (v 0) (v 1) (v 2) (v 3) (v 4) =
      150 * evaluateOnModel h v (finiteHomogeneousCubic witnessCoefficients) :=
  (scaledFiniteWitness h (v 0) (v 1) (v 2) (v 3) (v 4)).trans (congrArg (150 * ·) (evaluateFiniteEquation h v).symm)

theorem infinityWitnessEvaluation (k : ℂ) (v : Fin 5 → ℂ) :
    scaledCubicInfinity k (v 0) (v 1) (v 2) (v 3) (v 4) =
      150 * evaluateOnModel k v (infinityHomogeneousCubic witnessCoefficients) :=
  (scaledInfinityWitness k (v 0) (v 1) (v 2) (v 3) (v 4)).trans (congrArg (150 * ·) (evaluateInfinityEquation k v).symm)

#print axioms finiteWitnessEvaluation
#print axioms infinityWitnessEvaluation

end

end MumfordUpstream.CubicAlgebraicAnalyticEquations
