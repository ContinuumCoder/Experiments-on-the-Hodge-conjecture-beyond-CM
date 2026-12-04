import Mumford.QuaternionRationalWordBasis
import Mumford.QuaternionNormComparison

/-! # The norm-normalized quaternion descent at the original period -/

namespace Mumford.QuaternionTensor

open Module Mumford.CorestrictionNorm Mumford.QuadraticSemilinearDescent
open Mumford.QuaternionMatrixDescent Mumford.QuaternionSector

noncomputable section

variable {F K E : Type*} [Field F] [Field K] [Field E]
  [Algebra ℚ F] [Algebra ℚ K] [Algebra ℚ E] [Algebra K E] [Algebra F E]
  [FiniteDimensional ℚ F]

/-- The descent operator of the tensor of the three conjugate standards,
normalized by a quadratic norm witness. -/
def normalizedPeriodConjugation (g : K ≃ₐ[ℚ] K) (s : E ≃ₐ[ℚ] E)
    (hs : ∀ x : K, s (algebraMap K E x) = algebraMap K E (g x)) (b : F) (z : K) :
    TensorModule K E →ₛₗ[g.toRingHom] TensorModule K E :=
  z⁻¹ • conjugateTensor g s hs (algebraMap F E b) (algebraMap ℚ K (Algebra.norm ℚ b))

/-- The quadratic norm identity makes the explicit descent operator involutive. -/
theorem normalizedPeriodConjugation_involutive [FiniteDimensional ℚ K] [IsGalois ℚ K]
    (g : K ≃ₐ[ℚ] K) (hg : g ≠ 1) (hK : finrank ℚ K = 2) (hg₂ : Function.Involutive g)
    (s : E ≃ₐ[ℚ] E) (hs₂ : Function.Involutive s)
    (hs : ∀ x : K, s (algebraMap K E x) = algebraMap K E (g x))
    (hF : ∀ x : F, s (algebraMap F E x) = algebraMap F E x)
    (b : F) (hb : b ≠ 0) (z : K) (hz : z ≠ 0) (hn : Algebra.norm ℚ z = Algebra.norm ℚ b) :
    Function.Involutive (normalizedPeriodConjugation g s hs b z) := by
  have hnorm : z * g z = algebraMap ℚ K (Algebra.norm ℚ b) := by
    rw [← hn, norm_eq_mul_conjugate g hg hK, mul_comm]
  exact normalizedInvolution_of_norm g _ (Algebra.norm ℚ b) z hz hnorm
    (conjugateTensor_square g s hs hg₂ hs₂ (algebraMap F E b)
      ((map_ne_zero (algebraMap F E)).mpr hb) (hF b) (Algebra.norm ℚ b))

variable {L : Type*} [Field L] [Algebra ℚ L] [Algebra K L]
  [IsScalarTower ℚ K E] [IsScalarTower ℚ K L] [Algebra.IsSeparable ℚ F] [IsAlgClosed L]

/-- The norm witness gives the scalar in the coordinate formula for the
second coefficient coset. -/
theorem normalizedPeriodConjugation_coordinates
    (g : K ≃ₐ[ℚ] K) (s : E ≃ₐ[ℚ] E)
    (hs : ∀ x : K, s (algebraMap K E x) = algebraMap K E (g x))
    (τ : Fin 3 ≃ (E →ₐ[K] L)) (σ : Fin 3 ≃ (F →ₐ[ℚ] L))
    (hσ : ∀ i x, τ i (algebraMap F E x) = σ i x)
    (t : L ≃ₐ[ℚ] L) (ht : ∀ x : K, t (algebraMap K L x) = algebraMap K L (g x))
    (hτ : ∀ i x, τ i (s x) = t (τ i x)) (b : F) (hb : b ≠ 0) (z : K) (hz : z ≠ 0)
    (w : TensorModule K E) :
    quadraticOperator t.toRingEquiv (fun i => τ i (algebraMap F E b)) (sectorCoordinates τ w) =
      algebraMap K L z • sectorCoordinates τ ((normalizedPeriodConjugation g s hs b z) w) := by
  have hn : algebraMap K L (algebraMap ℚ K (Algebra.norm ℚ b)) =
      τ 0 (algebraMap F E b) * τ 1 (algebraMap F E b) * τ 2 (algebraMap F E b) := by
    rw [← IsScalarTower.algebraMap_apply, Algebra.norm_eq_prod_embeddings (K := ℚ) (E := L) b]
    simp only [hσ]
    calc
      _ = ∏ i, σ i b := (Equiv.prod_comp σ (fun j => j b)).symm
      _ = _ := Fin.prod_univ_three _
  exact normalized_quaternion_coordinate_formula g τ s t hs ht hτ (algebraMap F E b)
    ((map_ne_zero (algebraMap F E)).mpr hb) _ hn z hz w

#print axioms normalizedPeriodConjugation_involutive
#print axioms normalizedPeriodConjugation_coordinates

end

end Mumford.QuaternionTensor
