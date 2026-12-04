import MumfordUpstream.QuaternionConjugateInverse
import Mumford.BalancedInvariants

/-! # The trace-pairing matrix in the two quaternion markings -/

namespace Mumford.QuaternionHodgeStructure

open Mumford.BalancedInvariants Mumford.Contractions
open OAI.AlgebraicGeometry.ComplexMultiplication
open OAI.AlgebraicGeometry.ComplexMultiplication.CM EmbeddingHodgeType.CM
open Mumford.PolarizationTensor
open scoped TensorProduct

noncomputable section

variable {K : Type*} [Field K]

/-- The negative coordinate vectors obtained by undoing the action of
the quaternion generator with split matrix `[[0,b],[1,0]]`. -/
def negativeQuaternionVector (b : K) (j : Fin 2) : K × K :=
  if j = 0 then (0,b⁻¹) else (1,0)

/-- In this coordinate gauge the trace inverse pairs the two signed
off-diagonal words, with one nonzero scalar for the whole label. -/
theorem inverseTraceBlock_eq_omega (b ξ : K) :
    ξ⁻¹ • ((1,0) ⊗ₜ[K] (1,0) : (K × K) ⊗[K] (K × K)) +
      (-(b * ξ))⁻¹ • ((0,1) ⊗ₜ[K] (0,1) : (K × K) ⊗[K] (K × K)) =
      ∑ a : Fin 2 × Fin 2, (ξ⁻¹ * omega (standardVector a.1) (standardVector a.2)) •
        (standardVector a.1 ⊗ₜ[K] negativeQuaternionVector b a.2) := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_two]
  norm_num [Fin.sum_univ_two, standardVector, negativeQuaternionVector, omega, mul_inv_rev]
  have h : ((0,b⁻¹) : K × K) = b⁻¹ • ((0,1) : K × K) := by
    ext <;> simp [smul_eq_mul]
  rw [h, TensorProduct.tmul_smul, smul_smul, neg_mul]

variable {E : Type} [Field E] [NumberField E] [Algebra ℚ E] [NumberField.IsCMField E]

/-- For the polarization `Tr(t⟨1,-b⟩)`, the actual pair of embedding
components contracts the positive and negative standards by `ω`. -/
theorem inverseTraceTensor_normalized_block (b ξ : E) (hb : b ≠ 0) (hξ : ξ ≠ 0)
    (hp : (traceBinary E ξ (-(b * ξ))).Nondegenerate) (τ : Emb E) :
    TensorProduct.map (embeddingProjection E (conjugateEmbedding τ)) (embeddingProjection E τ)
      (complexify (inverseTensor (traceBinary E ξ (-(b * ξ))) hp)) =
      ∑ a : Fin 2 × Fin 2, ((τ ξ)⁻¹ * omega (standardVector a.1) (standardVector a.2)) •
        (standardVector a.1 ⊗ₜ[ℂ] negativeQuaternionVector (τ b) a.2) := by
  rw [inverseTraceTensor_conjugate_coordinates E ξ (-(b * ξ)) hξ (neg_ne_zero.mpr (mul_ne_zero hb hξ)) hp τ,
    map_neg, map_mul]
  exact inverseTraceBlock_eq_omega (τ b) (τ ξ)

#print axioms inverseTraceTensor_normalized_block

end

end Mumford.QuaternionHodgeStructure
