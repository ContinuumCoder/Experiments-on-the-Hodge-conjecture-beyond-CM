import MumfordUpstream.QuaternionLabelDivisorCoordinates
import Mumford.QuaternionSplit

/-! # The conjugate divisor block becomes the alternating standard tensor -/

namespace Mumford.QuaternionHodgeStructure

open Module OAI.AlgebraicGeometry OAI.AlgebraicGeometry.ComplexMultiplication
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open OAI.AlgebraicGeometry.Albanese.Construction.SegreClosed (abelianProduct)
open WeightOne.CM EmbeddingDecomposition.CM EmbeddingHodgeType.CM
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- The second quaternion generator on the conjugate binary standard. -/
def secondGeneratorTransport (b : ℂ) : (ℂ × ℂ) →ₗ[ℂ] ℂ × ℂ where
  toFun v := (b * v.2, v.1)
  map_add' x y := by ext <;> simp [mul_add]
  map_smul' s x := by ext <;> simp [mul_left_comm]

/-- This transport is the matrix of the second generator in the fixed
quaternion splitting used for the period. -/
theorem secondGeneratorTransport_coordinates (b : ℂ) (v : ℂ × ℂ) :
    (![(secondGeneratorTransport b v).1, (secondGeneratorTransport b v).2] : Fin 2 → ℂ) =
      (QuaternionSplit.secondGenerator b).mulVec ![v.1, v.2] := by
  funext j
  fin_cases j <;>
    simp [secondGeneratorTransport, QuaternionSplit.secondGenerator, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The covariant alternating tensor in the fixed ordered binary basis. -/
def standardAlternatingTensor : (ℂ × ℂ) ⊗[ℂ] (ℂ × ℂ) :=
  ((1, 0) ⊗ₜ[ℂ] (0, 1)) - ((0, 1) ⊗ₜ[ℂ] (1, 0))

private theorem inverseTraceBlock_transport (b ξ : ℂ) (hb : b ≠ 0) (hξ : ξ ≠ 0) :
    TensorProduct.map LinearMap.id (secondGeneratorTransport b)
      (ξ⁻¹ • ((1, 0) ⊗ₜ[ℂ] (1, 0)) + (-b * ξ)⁻¹ • ((0, 1) ⊗ₜ[ℂ] (0, 1))) =
    ξ⁻¹ • standardAlternatingTensor := by
  let e₀ : ℂ × ℂ := (1, 0)
  let e₁ : ℂ × ℂ := (0, 1)
  have h₀ : secondGeneratorTransport b e₀ = e₁ := by ext <;> simp [secondGeneratorTransport, e₀, e₁]
  have h₁ : secondGeneratorTransport b e₁ = b • e₀ := by ext <;> simp [secondGeneratorTransport, e₀, e₁]
  change TensorProduct.map LinearMap.id (secondGeneratorTransport b)
      (ξ⁻¹ • (e₀ ⊗ₜ[ℂ] e₀) + (-b * ξ)⁻¹ • (e₁ ⊗ₜ[ℂ] e₁)) =
    ξ⁻¹ • (e₀ ⊗ₜ[ℂ] e₁ - e₁ ⊗ₜ[ℂ] e₀)
  rw [map_add, map_smul, map_smul, TensorProduct.map_tmul, TensorProduct.map_tmul,
    LinearMap.id_apply, LinearMap.id_apply, h₀, h₁, TensorProduct.tmul_smul,
    smul_smul, smul_sub]
  have hs : (-b * ξ)⁻¹ * b = -ξ⁻¹ := by field_simp [hb, hξ]
  rw [hs, neg_smul, sub_eq_add_neg]

variable {E : Type} [Field E] [NumberField E] [Algebra ℚ E] [NumberField.IsCMField E]

/-- The projected Betti class of a genuine labelled sixfold divisor gives
the alternating tensor after transporting the conjugate embedding by the
second quaternion generator. The scalar is the inverse trace coefficient. -/
theorem exists_label_divisor_with_alternating_transport
    (P Q : Emb E → Submodule ℂ (ℂ × ℂ)) (hc : ∀ σ, IsCompl (P σ) (Q σ))
    (hj : ∀ σ v, conjugateBinary v ∈ Q σ ↔ v ∈ P (conjugateEmbedding σ))
    (B : CMKnownResults.CM.HodgeRealization (hodgeStructure E P Q hc hj))
    (π : CM.Polarization.WeightOnePolarization (hodgeStructure E P Q hc hj))
    (β ξ η : E) (hβ : β ≠ 0) (hξ : ξ ≠ 0)
    (hη : η = -β * ξ) (hπ : π.form = traceBinary E ξ η)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℚ E) (υ : Emb E) :
    ∃ D : ℂ ⊗[ℚ] RationalDimensionCycle (abelianProduct B.abelianVariety B.abelianVariety).variety 1,
      TensorProduct.map LinearMap.id (secondGeneratorTransport (υ β))
        (divisorEmbeddingComponent _ B D (conjugateEmbedding υ) υ) =
      (υ ξ)⁻¹ • standardAlternatingTensor := by
  have hη₀ : η ≠ 0 := hη ▸ mul_ne_zero (neg_ne_zero.mpr hβ) hξ
  obtain ⟨D, hD⟩ := exists_label_divisor_with_conjugate_coordinates P Q hc hj B π
    ξ η hξ hη₀ hπ b (conjugateEmbedding υ)
  refine ⟨D, ?_⟩
  rw [hD, ite_eq_left ⟨rfl, rfl⟩, hη, map_mul, map_neg]
  exact inverseTraceBlock_transport (υ β) (υ ξ)
    (map_ne_zero υ |>.mpr hβ) (map_ne_zero υ |>.mpr hξ)

#print axioms exists_label_divisor_with_alternating_transport

end

end Mumford.QuaternionHodgeStructure
