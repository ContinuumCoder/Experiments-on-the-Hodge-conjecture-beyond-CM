import MumfordUpstream.QuaternionLabelDivisor
import MumfordUpstream.QuaternionConjugateInverse
import MumfordUpstream.FiveFactorPairing

/-! # Betti coordinates of the labelled algebraic divisor -/

namespace Mumford.QuaternionHodgeStructure

open OAI.AlgebraicGeometry OAI.AlgebraicGeometry.ComplexMultiplication
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open OAI.AlgebraicGeometry.Albanese.Construction.SegreClosed (abelianProduct)
open WeightOne.CM EmbeddingDecomposition.CM EmbeddingHodgeType.CM
open PolarizationTensor PairingEndomorphismTwists Mumford.AllPowersPairings
open scoped TensorProduct

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

variable {E : Type} [Field E] [NumberField E] [Algebra ℚ E] [NumberField.IsCMField E]

private def actualProjection (H : WeightOneHodgeStructure (E × E))
    (B : CMKnownResults.CM.HodgeRealization H) (τ : Emb E) :
    Complexification (B.abelianVariety.variety.rationalCohomology 1) →ₗ[ℂ] ℂ × ℂ :=
  (LinearMap.proj τ).comp (realizationCoordinates E H B)

omit [NumberField.IsCMField E] in
private theorem actualProjection_comparison (H : WeightOneHodgeStructure (E × E))
    (B : CMKnownResults.CM.HodgeRealization H) (τ : Emb E) :
    (actualProjection H B τ).comp (B.comparison.toLinearMap.baseChange ℂ) = embeddingProjection E τ := by
  apply LinearMap.ext
  intro x
  let e := B.comparison.baseChange ℚ ℂ _ _
  change coordinates E (e.symm (e x)) τ = coordinates E x τ
  rw [e.symm_apply_apply]

open Classical in
omit [NumberField.IsCMField E] in
private theorem actualProjection_projector (H : WeightOneHodgeStructure (E × E))
    (B : CMKnownResults.CM.HodgeRealization H) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℚ E) (σ τ : Emb E) :
    (actualProjection H B τ).comp (compositumBettiProjector H B b σ) =
      if σ = τ then actualProjection H B τ else 0 := by
  apply LinearMap.ext
  intro x
  have h := compositumBettiProjector_complex_coordinates H B b σ τ x
  by_cases he : σ = τ <;> simp only [he, ite_true, ite_false, LinearMap.comp_apply, LinearMap.zero_apply,
    actualProjection, LinearMap.proj_apply] at h ⊢ <;> exact h

/-- The specified ordered pair of embedding components in the projected
middle Künneth class of an actual divisor on the sixfold square. -/
def divisorEmbeddingComponent (H : WeightOneHodgeStructure (E × E))
    (B : CMKnownResults.CM.HodgeRealization H)
    (D : ℂ ⊗[ℚ] RationalDimensionCycle (abelianProduct B.abelianVariety B.abelianVariety).variety 1)
    (τ υ : Emb E) : (ℂ × ℂ) ⊗[ℂ] (ℂ × ℂ) :=
  let A := B.abelianVariety
  let F := TensorProduct.AlgebraTensorModule.distribBaseChange ℚ ℂ
    (A.variety.rationalCohomology 1) (A.variety.rationalCohomology 1)
  TensorProduct.map (actualProjection H B τ) (actualProjection H B υ)
    (F (((mixedKunnethProjection A A).baseChange ℂ)
      (((abelianProduct A A).variety.rationalCycleClass 1).baseChange ℂ D)))

private theorem inverseTensor_congr {U : Type*} [AddCommGroup U] [Module ℚ U] [FiniteDimensional ℚ U]
    (P Q : LinearMap.BilinForm ℚ U) (e : P = Q) (hP : P.Nondegenerate) (hQ : Q.Nondegenerate) :
    inverseTensor P hP = inverseTensor Q hQ := by subst Q; rfl

open Classical in
/-- Each labelled inverse polarization divisor has one conjugate block in
the actual Betti cohomology of the abelian square. The entries of that block
are the inverses of the original trace-form coefficients. -/
theorem exists_label_divisor_with_conjugate_coordinates_and_middle_tensor
    (P Q : Emb E → Submodule ℂ (ℂ × ℂ)) (hc : ∀ σ, IsCompl (P σ) (Q σ))
    (hj : ∀ σ v, conjugateBinary v ∈ Q σ ↔ v ∈ P (conjugateEmbedding σ))
    (B : CMKnownResults.CM.HodgeRealization (hodgeStructure E P Q hc hj))
    (π : CM.Polarization.WeightOnePolarization (hodgeStructure E P Q hc hj))
    (ξ η : E) (hξ : ξ ≠ 0) (hη : η ≠ 0) (hπ : π.form = traceBinary E ξ η)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℚ E) (σ : Emb E) :
    ∃ D : ℂ ⊗[ℚ] RationalDimensionCycle (abelianProduct B.abelianVariety B.abelianVariety).variety 1,
      ((abelianProduct B.abelianVariety B.abelianVariety).variety.rationalCycleClass 1).baseChange ℂ D =
        (mixedExternal B.abelianVariety B.abelianVariety).baseChange ℂ (sixfoldLabelTensor B π b σ) ∧
      ∀ τ υ, divisorEmbeddingComponent _ B D τ υ = if σ = τ ∧ τ = conjugateEmbedding υ then
        (υ ξ)⁻¹ • ((1, 0) ⊗ₜ[ℂ] (1, 0) : (ℂ × ℂ) ⊗[ℂ] (ℂ × ℂ)) +
          (υ η)⁻¹ • ((0, 1) ⊗ₜ[ℂ] (0, 1) : (ℂ × ℂ) ⊗[ℂ] (ℂ × ℂ)) else 0 := by
  classical
  let H := hodgeStructure E P Q hc hj
  let A := B.abelianVariety
  let U := A.variety.rationalCohomology 1
  let F := TensorProduct.AlgebraTensorModule.distribBaseChange ℚ ℂ U U
  let J := compositumBettiProjector H B b σ
  let z := TensorProduct.map B.comparison.toLinearMap B.comparison.toLinearMap
    (inverseTensor π.form π.nondegenerate)
  obtain ⟨D, hD⟩ := exists_compositum_label_divisor P Q hc hj B π b σ
  have hsplit : (mixedKunnethProjection A A).comp (mixedExternal A A) = LinearMap.id :=
    LinearMap.ext (mixedKunnethProjection_externalCup A A)
  have hsplit' := congrArg (LinearMap.baseChange ℂ) hsplit
  rw [LinearMap.baseChange_comp, LinearMap.baseChange_id] at hsplit'
  have hmid : F (((mixedKunnethProjection A A).baseChange ℂ)
      (((abelianProduct A A).variety.rationalCycleClass 1).baseChange ℂ D)) =
      TensorProduct.map J LinearMap.id (complexify z) := by
    change _ = TensorProduct.map J LinearMap.id (F ((1 : ℂ) ⊗ₜ[ℚ] z))
    rw [hD]
    have h := LinearMap.congr_fun hsplit' (F.symm (TensorProduct.map J LinearMap.id (F ((1 : ℂ) ⊗ₜ[ℚ] z))))
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at h
    rw [h, F.apply_symm_apply]
  have hP : (traceBinary E ξ η).Nondegenerate := hπ ▸ π.nondegenerate
  have hz := inverseTensor_congr π.form (traceBinary E ξ η) hπ π.nondegenerate hP
  refine ⟨D, hD, fun τ υ => ?_⟩
  change TensorProduct.map (actualProjection H B τ) (actualProjection H B υ)
    (F (((mixedKunnethProjection A A).baseChange ℂ)
      (((abelianProduct A A).variety.rationalCycleClass 1).baseChange ℂ D))) = _
  rw [hmid]
  simp only [← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.comp_id, J, actualProjection_projector]
  by_cases hστ : σ = τ
  · simp only [hστ, ite_true, true_and, z, complexify_map]
    simp only [← LinearMap.comp_apply, ← TensorProduct.map_comp, actualProjection_comparison, hz]
    by_cases h : τ = conjugateEmbedding υ
    · simpa only [h, ite_true] using inverseTraceTensor_conjugate_coordinates E ξ η hξ hη hP υ
    · simpa only [h, ite_false] using inverseTraceTensor_vanishes_at_nonconjugate_embeddings E ξ η hP τ υ h
  · simp [hστ, TensorProduct.map_zero_left]

open Classical in
/-- The same divisor has the indicated inverse trace coordinates. -/
theorem exists_label_divisor_with_conjugate_coordinates
    (P Q : Emb E → Submodule ℂ (ℂ × ℂ)) (hc : ∀ σ, IsCompl (P σ) (Q σ))
    (hj : ∀ σ v, conjugateBinary v ∈ Q σ ↔ v ∈ P (conjugateEmbedding σ))
    (B : CMKnownResults.CM.HodgeRealization (hodgeStructure E P Q hc hj))
    (π : CM.Polarization.WeightOnePolarization (hodgeStructure E P Q hc hj))
    (ξ η : E) (hξ : ξ ≠ 0) (hη : η ≠ 0) (hπ : π.form = traceBinary E ξ η)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℚ E) (σ : Emb E) :
    ∃ D : ℂ ⊗[ℚ] RationalDimensionCycle (abelianProduct B.abelianVariety B.abelianVariety).variety 1,
      ∀ τ υ, divisorEmbeddingComponent _ B D τ υ = if σ = τ ∧ τ = conjugateEmbedding υ then
        (υ ξ)⁻¹ • ((1, 0) ⊗ₜ[ℂ] (1, 0) : (ℂ × ℂ) ⊗[ℂ] (ℂ × ℂ)) +
          (υ η)⁻¹ • ((0, 1) ⊗ₜ[ℂ] (0, 1) : (ℂ × ℂ) ⊗[ℂ] (ℂ × ℂ)) else 0 := by
  obtain ⟨D, _, hD⟩ := exists_label_divisor_with_conjugate_coordinates_and_middle_tensor P Q hc hj B π ξ η hξ hη hπ b σ
  exact ⟨D, hD⟩

#print axioms exists_label_divisor_with_conjugate_coordinates_and_middle_tensor
#print axioms exists_label_divisor_with_conjugate_coordinates

end

end Mumford.QuaternionHodgeStructure
