import Mumford.QuaternionCoefficientTransport
import MumfordUpstream.CubicFactorSemilinearity

/-! The matrices of the three split quaternion factors act on the same
word coordinates as the cohomological split standard. -/

namespace Mumford.HodgeCircle

open Module Matrix Mumford.PowerTensorCoordinates Mumford.AbelianPowerHodge
open Mumford.QuaternionTriple
open OAI.AlgebraicGeometry.ComplexMultiplication WeightOne.CM ScalarDescent.CM

noncomputable section

variable {U : Type*} [AddCommGroup U] [Module ℚ U]

/-- The cohomological action is multiplication by the manuscript's pure
tensor matrix in the labelled word coordinates. -/
theorem factorwise_tensorMatrix_coordinates
    (b : Basis FactorWord ℂ (Complexification U)) (M : QuaternionTriple.Factors ℂ)
    (v : Complexification U) :
    b.equivFun (factorwiseAction (singleWordBasis b) M v) =
      (QuaternionTriple.tensorMatrix M).mulVec (b.equivFun v) := by
  funext w
  exact factorwiseAction_repr (singleWordBasis b) M v PUnit.unit w

/-- An explicit semilinear coordinate calculation for the quaternion tensor
action transports the individual factors of the actual split H¹ comparison.
The input `hCoord` identifies the arithmetic model with coefficient conjugation
on the original rational first cohomology. -/
theorem individual_factor_transport_of_tensorMatrix_coordinates
    (b : Basis FactorWord ℂ (Complexification U)) (σ : ℂ ≃ₐ[ℚ] ℂ)
    (π : Equiv.Perm (Fin 3))
    (φ : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ ≃+* Matrix (Fin 2) (Fin 2) ℂ)
    (T : (FactorWord → ℂ) → (FactorWord → ℂ))
    (hCoord : ∀ v, b.equivFun (scalarConjugate ℚ ℂ U σ v) = T (b.equivFun v))
    (hTensor : ∀ i (M : Matrix (Fin 2) (Fin 2) ℂ) v,
      T ((QuaternionTriple.tensorMatrix (oneFactorMatrix i M)).mulVec v) =
        (QuaternionTriple.tensorMatrix (oneFactorMatrix (π i) (φ (π i) M))).mulVec (T v))
    (i : Fin 3) (M : Matrix (Fin 2) (Fin 2) ℂ) (v : Complexification U) :
    scalarConjugate ℚ ℂ U σ (factorwiseAction (singleWordBasis b) (oneFactorMatrix i M) v) =
      factorwiseAction (singleWordBasis b) (oneFactorMatrix (π i) (φ (π i) M))
        (scalarConjugate ℚ ℂ U σ v) := by
  apply b.equivFun.injective
  rw [hCoord, factorwise_tensorMatrix_coordinates, factorwise_tensorMatrix_coordinates, hCoord]
  exact hTensor i M (b.equivFun v)

#print axioms factorwise_tensorMatrix_coordinates
#print axioms individual_factor_transport_of_tensorMatrix_coordinates

/-- The actual coefficient and label operation in the arithmetic split
module yields the three Betti factor equalities. A common normalization
scalar for the quadratic coset commutes with the split actions. -/
theorem individual_factor_transport_of_quaternion_gauge
    (b : Basis FactorWord ℂ (Complexification U)) (σ : ℂ ≃ₐ[ℚ] ℂ)
    (π : Equiv.Perm (Fin 3)) (g : Fin 3 → (Matrix (Fin 2) (Fin 2) ℂ)ˣ) (c : ℂ)
    (hCoord : ∀ v, b.equivFun (scalarConjugate ℚ ℂ U σ v) =
      c • coordinateCoefficientTransport σ.toRingEquiv π g (b.equivFun v))
    (i : Fin 3) (M : Matrix (Fin 2) (Fin 2) ℂ) (v : Complexification U) :
    scalarConjugate ℚ ℂ U σ (factorwiseAction (singleWordBasis b) (oneFactorMatrix i M) v) =
      factorwiseAction (singleWordBasis b)
        (oneFactorMatrix (π i) (factorCoefficientTransport σ.toRingEquiv (g (π i)) M))
        (scalarConjugate ℚ ℂ U σ v) := by
  apply b.equivFun.injective
  rw [hCoord, factorwise_tensorMatrix_coordinates, factorwise_tensorMatrix_coordinates, hCoord,
    coordinateCoefficientTransport_mulVec, Matrix.mulVec_smul]
  have hMatrix : (fun j => factorCoefficientTransport σ.toRingEquiv (g j) (oneFactorMatrix i M (π.symm j))) =
      oneFactorMatrix (π i) (factorCoefficientTransport σ.toRingEquiv (g (π i)) M) := by
    funext j
    obtain ⟨l, rfl⟩ := π.surjective j
    by_cases h : i = l
    · subst l
      simp [oneFactorMatrix]
    · simp [oneFactorMatrix, h]
  rw [hMatrix]

#print axioms individual_factor_transport_of_quaternion_gauge

end

end Mumford.HodgeCircle
