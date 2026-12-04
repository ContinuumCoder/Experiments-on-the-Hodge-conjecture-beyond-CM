import MumfordUpstream.QuaternionAbelianAction
import MumfordUpstream.PolarizationTensor

/-! The polarization pairs precisely the potentially nonzero conjugate
embedding components of the binary module in Section 4. -/

namespace Mumford.QuaternionHodgeStructure

open OAI.AlgebraicGeometry.ComplexMultiplication
open WeightOne.CM EmbeddingHodgeType.CM PolarizationTensor
open OAI.AlgebraicGeometry.ComplexMultiplication.CM
open scoped TensorProduct

noncomputable section

variable (E : Type) [Field E] [NumberField E] [Algebra ℚ E] [NumberField.IsCMField E]

omit [NumberField.IsCMField E] in
def embeddingProjection (σ : Emb E) : Complexification (E × E) →ₗ[ℂ] ℂ × ℂ :=
  (LinearMap.proj σ).comp (coordinates E).toLinearMap

omit [NumberField.IsCMField E] in
def embeddingInclusion (σ : Emb E) : (ℂ × ℂ) →ₗ[ℂ] Complexification (E × E) := by
  classical
  exact (coordinates E).symm.toLinearMap.comp (LinearMap.single ℂ (fun _ : Emb E => ℂ × ℂ) σ)

omit [NumberField.IsCMField E] in
open Classical in
private theorem coordinates_embeddingInclusion (σ : Emb E) (x : ℂ × ℂ) (τ : Emb E) :
    coordinates E (embeddingInclusion E σ x) τ = (Pi.single σ x : Emb E → ℂ × ℂ) τ := by
  classical
  simp [embeddingInclusion]

private theorem traceBinary_complex_coordinates (ξ η : E) (x y : Complexification (E × E)) :
    (traceBinary E ξ η).baseChange ℂ x y = ∑ τ : Emb E,
      (τ ξ * (coordinates E x (conjugateEmbedding τ)).1 * (coordinates E y τ).1 +
        τ η * (coordinates E x (conjugateEmbedding τ)).2 * (coordinates E y τ).2) := by
  rw [traceBinary_complex, TraceForm.cmTracePairing_complex, TraceForm.cmTracePairing_complex,
    ← Finset.sum_add_distrib]
  rfl

open Classical in
/-- The trace form restricts to the two-dimensional diagonal pairing on
conjugate embeddings and vanishes on every other pair. -/
theorem traceBinary_embedding_pairing (ξ η : E) (σ τ : Emb E) (x y : ℂ × ℂ) :
    (traceBinary E ξ η).baseChange ℂ (embeddingInclusion E σ x) (embeddingInclusion E τ y) =
      if σ = conjugateEmbedding τ then τ ξ * x.1 * y.1 + τ η * x.2 * y.2 else 0 := by
  rw [traceBinary_complex_coordinates, Finset.sum_eq_single τ]
  · by_cases h : σ = conjugateEmbedding τ
    · subst σ
      simp [coordinates_embeddingInclusion]
    · simp [coordinates_embeddingInclusion, h]
  · intro ω _ hω
    simp [coordinates_embeddingInclusion, Pi.single_eq_of_ne hω]
  · simp

/-- The conjugate embedding pairing used for the independent contractions
is perfect as soon as the two trace coefficients are nonzero. -/
theorem traceBinary_embedding_pairing_nondegenerate (ξ η : E) (hξ : ξ ≠ 0) (hη : η ≠ 0)
    (τ : Emb E) :
    ((traceBinary E ξ η).baseChange ℂ).compl₁₂ (embeddingInclusion E (conjugateEmbedding τ))
      (embeddingInclusion E τ) |>.Nondegenerate := by
  have hξ' : τ ξ ≠ 0 := (map_ne_zero τ).mpr hξ
  have hη' : τ η ≠ 0 := (map_ne_zero τ).mpr hη
  have h (x y : ℂ × ℂ) := traceBinary_embedding_pairing E ξ η (conjugateEmbedding τ) τ x y
  simp at h
  constructor
  · intro x hx
    have hx₁ := hx ((1, 0) : ℂ × ℂ)
    have hx₂ := hx ((0, 1) : ℂ × ℂ)
    simp only [LinearMap.compl₁₂_apply, h, mul_one, mul_zero, zero_add, add_zero] at hx₁ hx₂
    exact Prod.ext ((mul_eq_zero.mp hx₁).resolve_left hξ') ((mul_eq_zero.mp hx₂).resolve_left hη')
  · intro y hy
    have hy₁ := hy ((1, 0) : ℂ × ℂ)
    have hy₂ := hy ((0, 1) : ℂ × ℂ)
    simp only [LinearMap.compl₁₂_apply, h, mul_one, mul_zero, zero_mul, zero_add, add_zero] at hy₁ hy₂
    exact Prod.ext ((mul_eq_zero.mp hy₁).resolve_left hξ') ((mul_eq_zero.mp hy₂).resolve_left hη')

omit [NumberField.IsCMField E] in
private theorem embeddingProjection_scalar (σ : Emb E) (a : E) :
    (embeddingProjection E σ).comp ((scalarEndomorphism E a).baseChange ℂ) =
      σ a • embeddingProjection E σ := by
  apply LinearMap.ext
  intro z
  exact coordinates_scalar E a z σ

/-- The inverse of the trace pairing has zero component at a pair of
embeddings that are not conjugate. -/
theorem inverseTraceTensor_vanishes_at_nonconjugate_embeddings (ξ η : E)
    (hP : (traceBinary E ξ η).Nondegenerate) (σ τ : Emb E) (hστ : σ ≠ conjugateEmbedding τ) :
    TensorProduct.map (embeddingProjection E σ) (embeddingProjection E τ)
      (complexify (inverseTensor (traceBinary E ξ η) hP)) = 0 := by
  obtain ⟨a, ha⟩ : ∃ a, σ a ≠ conjugateEmbedding τ a := by
    by_contra! h
    exact hστ (AlgHom.ext h)
  have ha' : σ a ≠ τ (TraceForm.cmFieldConjugation E a) := by
    simpa only [conjugateEmbedding_apply, TraceForm.cmFieldConjugation_embedding] using ha
  let z := complexify (inverseTensor (traceBinary E ξ η) hP)
  let f := embeddingProjection E σ
  let g := embeddingProjection E τ
  let Z := TensorProduct.map f g z
  have he := congrArg complexify (inverseTensor_adjoint_twist (traceBinary E ξ η) hP
    (scalarEndomorphism E a) (scalarEndomorphism E (TraceForm.cmFieldConjugation E a))
    (traceBinary_scalar_adjoint E ξ η a))
  rw [complexify_map, complexify_map, LinearMap.baseChange_id] at he
  have h := congrArg (TensorProduct.map f g) he
  simp only [← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.comp_id,
    f, g, embeddingProjection_scalar, TensorProduct.map_smul_left, TensorProduct.map_smul_right,
    LinearMap.smul_apply] at h
  change σ a • Z = τ (TraceForm.cmFieldConjugation E a) • Z at h
  have hz : (σ a - τ (TraceForm.cmFieldConjugation E a)) • Z = 0 :=
    (sub_smul (σ a) (τ (TraceForm.cmFieldConjugation E a)) Z).trans (sub_eq_zero.mpr h)
  exact (smul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr ha')

#print axioms inverseTraceTensor_vanishes_at_nonconjugate_embeddings
#print axioms traceBinary_embedding_pairing_nondegenerate

end

end Mumford.QuaternionHodgeStructure
