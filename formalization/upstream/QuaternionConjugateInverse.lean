import MumfordUpstream.QuaternionPairing

/-! # The inverse polarization on a conjugate pair of standard factors -/

namespace Mumford.QuaternionHodgeStructure

open OAI.AlgebraicGeometry.ComplexMultiplication
open WeightOne.CM EmbeddingHodgeType.CM PolarizationTensor
open OAI.AlgebraicGeometry.ComplexMultiplication.CM
open scoped TensorProduct

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

variable (E : Type) [Field E] [NumberField E] [Algebra ℚ E] [NumberField.IsCMField E]

open Classical in
private theorem includedCoordinates (τ σ : Emb E) (v : ℂ × ℂ) :
    coordinates E (embeddingInclusion E τ v) σ = (Pi.single τ v : Emb E → ℂ × ℂ) σ := by
  classical
  simp [embeddingInclusion]

private theorem projection_inclusion (τ : Emb E) (v : ℂ × ℂ) :
    embeddingProjection E τ (embeddingInclusion E τ v) = v := by
  classical
  change coordinates E (embeddingInclusion E τ v) τ = v
  rw [includedCoordinates, Pi.single_eq_same]

private theorem trace_against_included (ξ η : E) (τ : Emb E)
    (x : Complexification (E × E)) (y : ℂ × ℂ) :
    (traceBinary E ξ η).baseChange ℂ x (embeddingInclusion E τ y) =
      τ ξ * (embeddingProjection E (conjugateEmbedding τ) x).1 * y.1 +
        τ η * (embeddingProjection E (conjugateEmbedding τ) x).2 * y.2 := by
  classical
  rw [traceBinary_complex, TraceForm.cmTracePairing_complex, TraceForm.cmTracePairing_complex,
    ← Finset.sum_add_distrib]
  change (∑ σ : Emb E,
    (σ ξ * (coordinates E x (conjugateEmbedding σ)).1 * (coordinates E (embeddingInclusion E τ y) σ).1 +
      σ η * (coordinates E x (conjugateEmbedding σ)).2 * (coordinates E (embeddingInclusion E τ y) σ).2)) = _
  rw [Finset.sum_eq_single τ]
  · simp only [includedCoordinates, Pi.single_eq_same]
    rfl
  · intro σ _ hσ
    simp only [includedCoordinates, Pi.single_eq_of_ne hσ, Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero]
  · simp

/-- On the conjugate pair of embedding summands, the inverse polarization
has the inverse diagonal coefficients of the trace form. -/
theorem inverseTraceTensor_conjugate_coordinates (ξ η : E)
    (hξ : ξ ≠ 0) (hη : η ≠ 0) (hP : (traceBinary E ξ η).Nondegenerate) (τ : Emb E) :
    TensorProduct.map (embeddingProjection E (conjugateEmbedding τ)) (embeddingProjection E τ)
      (complexify (inverseTensor (traceBinary E ξ η) hP)) =
      (τ ξ)⁻¹ • ((1, 0) ⊗ₜ[ℂ] (1, 0) : (ℂ × ℂ) ⊗[ℂ] (ℂ × ℂ)) +
        (τ η)⁻¹ • ((0, 1) ⊗ₜ[ℂ] (0, 1) : (ℂ × ℂ) ⊗[ℂ] (ℂ × ℂ)) := by
  let P := (traceBinary E ξ η).baseChange ℂ
  let C := P.compl₁₂ (embeddingInclusion E (conjugateEmbedding τ)) (embeddingInclusion E τ)
  let p := embeddingProjection E (conjugateEmbedding τ)
  let q := embeddingProjection E τ
  let i := embeddingInclusion E τ
  have hC : C.Nondegenerate := traceBinary_embedding_pairing_nondegenerate E ξ η hξ hη τ
  have hdiag (x y : ℂ × ℂ) : C x y = τ ξ * x.1 * y.1 + τ η * x.2 * y.2 := by
    change P (embeddingInclusion E (conjugateEmbedding τ) x) (i y) = _
    rw [trace_against_included, projection_inclusion]
  have hleft (x : Complexification (E × E)) (v : ℂ × ℂ) : C (p x) v = P x (i v) :=
    (hdiag _ _).trans (trace_against_included E ξ η τ x v).symm
  have hcontract (z : Complexification (E × E) ⊗[ℂ] Complexification (E × E)) (v : ℂ × ℂ) :
      contract C (TensorProduct.map p q z) v = q (contract P z (i v)) := by
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
    | tmul a b => simp only [TensorProduct.map_tmul, contract_tmul, hleft, map_smul]
  have hξ' : τ ξ ≠ 0 := (map_ne_zero τ).mpr hξ
  have hη' : τ η ≠ 0 := (map_ne_zero τ).mpr hη
  apply (contractEquiv C hC).injective
  change contract C _ = contract C _
  apply LinearMap.ext
  intro v
  rw [hcontract]
  change q (contract ((traceBinary E ξ η).baseChange ℂ)
    (complexify (inverseTensor (traceBinary E ξ η) hP)) (i v)) = _
  rw [contract_complexify, contract_inverse, LinearMap.baseChange_id, LinearMap.id_apply]
  change embeddingProjection E τ (embeddingInclusion E τ v) = _
  rw [projection_inclusion]
  simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, contract_tmul, hdiag,
    mul_one, mul_zero, zero_mul, add_zero, zero_add, smul_smul, ← mul_assoc,
    inv_mul_cancel₀ hξ', inv_mul_cancel₀ hη', one_mul]
  exact Prod.ext (by simp) (by simp)

#print axioms inverseTraceTensor_conjugate_coordinates

end

end Mumford.QuaternionHodgeStructure
