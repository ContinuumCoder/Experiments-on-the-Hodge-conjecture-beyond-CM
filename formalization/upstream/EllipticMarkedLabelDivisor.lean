import MumfordUpstream.QuaternionMarkedLabelDivisor

/-! # The full matched polarization tensor on the elliptic square -/

namespace Mumford.QuadraticCompanion

open Module OAI.AlgebraicGeometry OAI.AlgebraicGeometry.ComplexMultiplication
open OAI.AlgebraicGeometry.ComplexMultiplication.CM
open OAI.AlgebraicGeometry.Albanese.Construction.SegreClosed (abelianProduct)
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open WeightOne.CM EmbeddingDecomposition.CM EmbeddingHodgeType.CM
open Mumford.AllPowersPairings Mumford.PairingEndomorphismTwists Mumford.PolarizationTensor
open Mumford.QuaternionHodgeStructure (markedEllipticEigenvector markedEllipticEigenvector_coordinates
  tensor_eq_of_pi_projections twoEllipticEmbeddings)
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

variable {E : Type} [Field E] [NumberField E] [Algebra ℚ E] [NumberField.IsCMField E]

/-- The trace-dual projector on the first leg of the elliptic pairing
selects the tensor of the chosen eigenline and its conjugate. -/
theorem ellipticLabelTensor_eq_marked_pair (ε : TypeHodgeStructure.CMEmbeddingType E)
    (R : CMKnownResults.CM.HodgeRealization ε.hodgeStructure)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℚ E) (σ : E →ₐ[ℚ] ℂ) :
    ellipticLabelTensor ε R b σ = ((conjugateEmbedding σ) ε.imaginaryElement)⁻¹ •
      coefficientPair ℂ (markedEllipticEigenvector ε R σ 0) (markedEllipticEigenvector ε R σ 1) := by
  classical
  let A := R.abelianVariety
  let U := A.variety.rationalCohomology 1
  let T := TensorProduct.AlgebraTensorModule.distribBaseChange ℚ ℂ U U
  let e := (R.comparison.symm.baseChange ℚ ℂ _ _).trans (fieldComplexificationEquiv E)
  let τ := conjugateEmbedding σ
  let u := inverseTensor ε.polarization.form ε.polarization.nondegenerate
  let z := TensorProduct.map R.comparison.toLinearMap R.comparison.toLinearMap u
  apply T.injective
  apply tensor_eq_of_pi_projections e
  intro ρ υ
  apply (TensorProduct.lid ℂ ℂ).injective
  let P := ellipticBettiEvaluation ε R ρ
  let Q := ellipticBettiEvaluation ε R υ
  let d := (τ ε.imaginaryElement)⁻¹
  have hT (a : ℂ) (v : U ⊗[ℚ] U) : T (a ⊗ₜ[ℚ] v) = a • complexify v := by
    have h : a • ((1 : ℂ) ⊗ₜ[ℚ] v) = a ⊗ₜ[ℚ] v := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    exact (congrArg T h.symm).trans (T.map_smul a _)
  have hProj (ω : E →ₐ[ℚ] ℂ) : (ellipticBettiEvaluation ε R ω).comp (R.comparison.toLinearMap.baseChange ℂ) =
      (LinearMap.proj ω).comp (fieldComplexificationEquiv E).toLinearMap := by
    apply LinearMap.ext
    intro v
    let k := R.comparison.baseChange ℚ ℂ _ _
    change fieldComplexificationEquiv E (k.symm (k v)) ω = _
    rw [k.symm_apply_apply]
    rfl
  let dρ := if υ = conjugateEmbedding ρ then ((conjugateEmbedding ρ) ε.imaginaryElement)⁻¹ else (0 : ℂ)
  have hsingle (a : E) : TensorProduct.lid ℂ ℂ (TensorProduct.map P Q (complexify
      (TensorProduct.map (bettiScalar ε R a) LinearMap.id z))) = ρ a * dρ := by
    rw [complexify_map, ← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.baseChange_id, LinearMap.comp_id]
    change TensorProduct.lid ℂ ℂ
      (TensorProduct.map ((ellipticBettiEvaluation ε R ρ).comp ((bettiScalar ε R a).baseChange ℂ)) Q
        (complexify z)) = _
    rw [ellipticBettiEvaluation_scalar, TensorProduct.map_smul_left, LinearMap.smul_apply, map_smul]
    dsimp only [z,Q]
    rw [complexify_map, ← LinearMap.comp_apply, ← TensorProduct.map_comp, hProj, hProj]
    have h := ellipticInversePolarization_embedding_scalar ε (conjugateEmbedding ρ) υ
    simp only [conjugateEmbedding_involutive] at h
    exact congrArg (ρ a * ·) h
  have hρ : (∑ j, σ (b j) * ρ (b.traceDual j)) = if σ = ρ then 1 else 0 := by
    simpa [Mumford.SeparabilityTensor.separabilityTensor] using
      Mumford.SeparabilityTensor.separabilityTensor_evaluate b σ ρ
  change TensorProduct.lid ℂ ℂ (TensorProduct.map P Q (T (ellipticLabelTensor ε R b σ))) =
    TensorProduct.lid ℂ ℂ (TensorProduct.map P Q (T (d • coefficientPair ℂ
       (markedEllipticEigenvector ε R σ 0) (markedEllipticEigenvector ε R σ 1))))
  have hx : P (markedEllipticEigenvector ε R σ 0) = if ρ = σ then (1 : ℂ) else 0 := by
    rw [show P = ellipticBettiEvaluation ε R ρ from rfl, markedEllipticEigenvector_coordinates]
    simp [twoEllipticEmbeddings, Pi.single_apply]
  have hy : Q (markedEllipticEigenvector ε R σ 1) = if υ = τ then (1 : ℂ) else 0 := by
    rw [show Q = ellipticBettiEvaluation ε R υ from rfl, markedEllipticEigenvector_coordinates]
    simp [τ, twoEllipticEmbeddings, Pi.single_apply]
  have hPair (x y : Complexification U) : T (coefficientPair ℂ (X := A.variety) (Y := A.variety)
      (p := 1) (q := 1) x y) = x ⊗ₜ[ℂ] y := coefficientPair_unpack ℂ x y
  simp only [ellipticLabelTensor, map_sum, hT, map_smul, hPair, TensorProduct.map_tmul,
    TensorProduct.lid_tmul, hx, hy, smul_eq_mul]
  calc
    _ = ∑ j, σ (b j) * (ρ (b.traceDual j) * dρ) := by
      apply Finset.sum_congr rfl
      intro j _
      exact congrArg (σ (b j) * ·) (hsingle (b.traceDual j))
    _ = _ := by
      simp only [← mul_assoc]
      rw [← Finset.sum_mul, hρ]
      by_cases h : σ = ρ
      · subst ρ
        by_cases h' : υ = conjugateEmbedding σ <;> simp [h', dρ, d, τ]
      · simp only [h, Ne.symm h, ite_false, zero_mul, mul_zero]

/-- The specified elliptic realization supplies an actual divisor for
each normalized pairing between conjugate eigenlines. -/
theorem marked_elliptic_label_divisor_on_realization (ε : TypeHodgeStructure.CMEmbeddingType E)
    (R : CMKnownResults.CM.HodgeRealization ε.hodgeStructure) (σ : E →ₐ[ℚ] ℂ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℚ E) :
    let A := R.abelianVariety
    ∃ D : ℂ ⊗[ℚ] RationalDimensionCycle (abelianProduct A A).variety 1,
      ((abelianProduct A A).variety.rationalCycleClass 1).baseChange ℂ D =
        (mixedExternal A A).baseChange ℂ (((conjugateEmbedding σ) ε.imaginaryElement)⁻¹ •
          coefficientPair ℂ (markedEllipticEigenvector ε R σ 0) (markedEllipticEigenvector ε R σ 1)) := by
  dsimp only
  obtain ⟨D, hD⟩ := ellipticLabelDivisor_on_realization ε R ℂ b σ
  refine ⟨D, ?_⟩
  rw [← ellipticLabelTensor_eq_marked_pair ε R b σ]
  simpa only [ellipticLabelTensor, map_sum, LinearMap.baseChange_tmul] using hD

#print axioms ellipticLabelTensor_eq_marked_pair
#print axioms marked_elliptic_label_divisor_on_realization

end

end Mumford.QuadraticCompanion
