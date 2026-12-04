import MumfordUpstream.QuadraticCompanionDivisor
import Mumford.SeparabilityTensor

/-! # The scalar of the elliptic inverse-polarization block -/

namespace Mumford.QuadraticCompanion

open Module OAI.AlgebraicGeometry OAI.AlgebraicGeometry.ComplexMultiplication
open OAI.AlgebraicGeometry.ComplexMultiplication.CM
open OAI.AlgebraicGeometry.Albanese.Construction.SegreClosed (abelianProduct)
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open WeightOne.CM EmbeddingDecomposition.CM EmbeddingHodgeType.CM
open Mumford.PolarizationTensor Mumford.PairingEndomorphismTwists
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096

variable {E : Type} [Field E] [NumberField E] [Algebra ℚ E] [NumberField.IsCMField E]

private abbrev evaluation (τ : E →ₐ[ℚ] ℂ) : Complexification E →ₗ[ℂ] ℂ :=
  (LinearMap.proj τ).comp (fieldComplexificationEquiv E).toLinearMap

open Classical in
/-- The inverse trace pairing has its inverse coefficient on each
conjugate pair of elliptic eigenlines and zero on the other blocks. -/
theorem ellipticInversePolarization_embedding_scalar (ε : TypeHodgeStructure.CMEmbeddingType E)
    (τ υ : E →ₐ[ℚ] ℂ) :
    TensorProduct.lid ℂ ℂ
      (TensorProduct.map (evaluation (conjugateEmbedding τ)) (evaluation υ)
        (complexify (inverseTensor ε.polarization.form ε.polarization.nondegenerate))) =
      if υ = τ then (τ ε.imaginaryElement)⁻¹ else 0 := by
  classical
  let P := ε.polarization.form.baseChange ℂ
  let i : Complexification E := (fieldComplexificationEquiv E).symm (Pi.single τ 1)
  let ξ := τ ε.imaginaryElement
  let p := evaluation (conjugateEmbedding τ)
  let q := evaluation υ
  let z := complexify (inverseTensor ε.polarization.form ε.polarization.nondegenerate)
  have hi (υ : E →ₐ[ℚ] ℂ) : evaluation υ i = (Pi.single τ (1 : ℂ) : (E →ₐ[ℚ] ℂ) → ℂ) υ := by
    change (fieldComplexificationEquiv E) ((fieldComplexificationEquiv E).symm _) υ = _
    rw [LinearEquiv.apply_symm_apply]
  have hlocal (x : Complexification E) : P x i = ξ * p x := by
    change (TraceForm.cmTracePairing E ε.imaginaryElement).baseChange ℂ x i = _
    rw [TraceForm.cmTracePairing_complex, Finset.sum_eq_single τ]
    · change ξ * p x * evaluation τ i = _
      rw [hi, Pi.single_eq_same, mul_one]
    · intro υ _ hυ
      change _ * evaluation υ i = 0
      rw [hi, Pi.single_eq_of_ne hυ, mul_zero]
    · simp
  have hcontract (w : Complexification E ⊗[ℂ] Complexification E) :
      q (contract P w i) = ξ * TensorProduct.lid ℂ ℂ (TensorProduct.map p q w) := by
    induction w using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy, mul_add]
    | tmul x y =>
      simp only [contract_tmul, map_smul, TensorProduct.map_tmul, TensorProduct.lid_tmul, smul_eq_mul, hlocal, mul_assoc]
  have hq : q i = if υ = τ then (1 : ℂ) else 0 := by
    rw [hi υ, Pi.single_apply]
  have h := hcontract z
  change q (contract (ε.polarization.form.baseChange ℂ)
    (complexify (inverseTensor ε.polarization.form ε.polarization.nondegenerate)) i) = _ at h
  rw [contract_complexify, contract_inverse, LinearMap.baseChange_id, LinearMap.id_apply, hq] at h
  have hξ : ξ ≠ 0 := (map_ne_zero τ).mpr ε.imaginaryElement_ne_zero
  change TensorProduct.lid ℂ ℂ (TensorProduct.map p q z) = if υ = τ then ξ⁻¹ else 0
  apply mul_left_cancel₀ hξ
  rw [← h]
  by_cases he : υ = τ <;> simp [he, hξ]

/-- The inverse trace coefficient on a fixed conjugate pair. -/
theorem ellipticInversePolarization_label_scalar (ε : TypeHodgeStructure.CMEmbeddingType E)
    (τ : E →ₐ[ℚ] ℂ) :
    TensorProduct.lid ℂ ℂ
      (TensorProduct.map (evaluation (conjugateEmbedding τ)) (evaluation τ)
        (complexify (inverseTensor ε.polarization.form ε.polarization.nondegenerate))) =
      (τ ε.imaginaryElement)⁻¹ := by
  classical
  simpa only [ite_true] using ellipticInversePolarization_embedding_scalar ε τ τ

/-- Evaluation on an actual elliptic Betti eigenline via its weight-one
realization over the chosen field. -/
def ellipticBettiEvaluation (ε : TypeHodgeStructure.CMEmbeddingType E)
    (R : CMKnownResults.CM.HodgeRealization ε.hodgeStructure) (τ : E →ₐ[ℚ] ℂ) :
    Complexification (R.abelianVariety.variety.rationalCohomology 1) →ₗ[ℂ] ℂ :=
  (evaluation τ).comp (R.comparison.symm.baseChange ℚ ℂ _ _).toLinearMap

omit [NumberField.IsCMField E] in
theorem ellipticBettiEvaluation_scalar (ε : TypeHodgeStructure.CMEmbeddingType E)
    (R : CMKnownResults.CM.HodgeRealization ε.hodgeStructure) (τ : E →ₐ[ℚ] ℂ) (a : E) :
    (ellipticBettiEvaluation ε R τ).comp ((bettiScalar ε R a).baseChange ℂ) =
      τ a • ellipticBettiEvaluation ε R τ := by
  apply LinearMap.ext
  intro x
  let e := R.comparison.baseChange ℚ ℂ _ _
  have h : ((bettiScalar ε R a).baseChange ℂ) x =
      e ((scalarEndomorphism E a).baseChange ℂ (e.symm x)) := by
    change (R.comparison.conjAlgEquiv ℚ (Algebra.lmul ℚ E a)).baseChange ℂ x = _
    rw [LinearEquiv.conjAlgEquiv_apply]
    simp only [LinearMap.baseChange_comp, LinearMap.comp_apply]
    rfl
  rw [LinearMap.comp_apply, h, LinearMap.smul_apply]
  change fieldComplexificationEquiv E (e.symm (e ((scalarEndomorphism E a).baseChange ℂ (e.symm x)))) τ =
    τ a * fieldComplexificationEquiv E (e.symm x) τ
  rw [e.symm_apply_apply, fieldComplexificationEquiv_scalar]

/-- The conjugate-coordinate scalar of the actual mixed divisor class on
the chosen elliptic square. -/
def ellipticLabelDivisorScalar (ε : TypeHodgeStructure.CMEmbeddingType E)
    (R : CMKnownResults.CM.HodgeRealization ε.hodgeStructure)
    (D : ℂ ⊗[ℚ] RationalDimensionCycle (abelianProduct R.abelianVariety R.abelianVariety).variety 1)
    (τ : E →ₐ[ℚ] ℂ) : ℂ :=
  let A := R.abelianVariety
  let U := A.variety.rationalCohomology 1
  let x := ((mixedKunnethProjection A A).baseChange ℂ)
    (((abelianProduct A A).variety.rationalCycleClass 1).baseChange ℂ D)
  TensorProduct.lid ℂ ℂ (TensorProduct.map (ellipticBettiEvaluation ε R (conjugateEmbedding τ))
    (ellipticBettiEvaluation ε R τ) ((TensorProduct.AlgebraTensorModule.distribBaseChange ℚ ℂ U U) x))

/-- The actual elliptic divisor for either conjugate matching has the
nonzero inverse trace coefficient on the two selected eigenlines. -/
theorem exists_elliptic_label_divisor_with_scalar (hE : finrank ℚ E = 2) (σ : E →ₐ[ℚ] ℂ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℚ E) :
    let ε := chosenType hE σ
    ∃ R : CMKnownResults.CM.HodgeRealization ε.hodgeStructure,
      R.abelianVariety.variety.complexDimension = 1 ∧
        ∀ τ : E →ₐ[ℚ] ℂ,
          ∃ D : ℂ ⊗[ℚ] RationalDimensionCycle (abelianProduct R.abelianVariety R.abelianVariety).variety 1,
            ellipticLabelDivisorScalar ε R D τ = (τ ε.imaginaryElement)⁻¹ := by
  dsimp only
  let ε := chosenType hE σ
  obtain ⟨R, hR, hRdiv⟩ := exists_elliptic_with_label_divisors hE σ
  refine ⟨R, hR, fun τ => ?_⟩
  let A := R.abelianVariety
  let ρ := conjugateEmbedding τ
  let P := ellipticBettiEvaluation ε R ρ
  let Q := ellipticBettiEvaluation ε R τ
  let T := TensorProduct.AlgebraTensorModule.distribBaseChange ℚ ℂ
    (A.variety.rationalCohomology 1) (A.variety.rationalCohomology 1)
  let u := inverseTensor ε.polarization.form ε.polarization.nondegenerate
  let z := TensorProduct.map R.comparison.toLinearMap R.comparison.toLinearMap u
  obtain ⟨D, hD⟩ := hRdiv ℂ b ρ
  refine ⟨D, ?_⟩
  have hmid : ((mixedKunnethProjection A A).baseChange ℂ)
      (((abelianProduct A A).variety.rationalCycleClass 1).baseChange ℂ D) =
        ∑ i, ρ (b i) ⊗ₜ[ℚ] TensorProduct.map (bettiScalar ε R (b.traceDual i)) LinearMap.id z := by
    rw [hD, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [LinearMap.baseChange_tmul, mixedKunnethProjection_externalCup]
  have hP : P.comp (R.comparison.toLinearMap.baseChange ℂ) = evaluation ρ := by
    apply LinearMap.ext
    intro x
    let e := R.comparison.baseChange ℚ ℂ _ _
    change evaluation ρ (e.symm (e x)) = evaluation ρ x
    rw [e.symm_apply_apply]
  have hQ : Q.comp (R.comparison.toLinearMap.baseChange ℂ) = evaluation τ := by
    apply LinearMap.ext
    intro x
    let e := R.comparison.baseChange ℚ ℂ _ _
    change evaluation τ (e.symm (e x)) = evaluation τ x
    rw [e.symm_apply_apply]
  have hT (a : ℂ) (v : A.variety.rationalCohomology 1 ⊗[ℚ] A.variety.rationalCohomology 1) :
      T (a ⊗ₜ[ℚ] v) = a • complexify v := by
    have hv : a • ((1 : ℂ) ⊗ₜ[ℚ] v) = a ⊗ₜ[ℚ] v := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    exact (congrArg T hv.symm).trans (T.map_smul a _)
  have hsingle (a : E) :
      TensorProduct.lid ℂ ℂ (TensorProduct.map P Q (complexify
        (TensorProduct.map (bettiScalar ε R a) LinearMap.id z))) =
      ρ a * (τ ε.imaginaryElement)⁻¹ := by
    rw [complexify_map, ← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.baseChange_id, LinearMap.comp_id]
    change TensorProduct.lid ℂ ℂ
      (TensorProduct.map ((ellipticBettiEvaluation ε R ρ).comp ((bettiScalar ε R a).baseChange ℂ)) Q
        (complexify z)) = _
    rw [ellipticBettiEvaluation_scalar, TensorProduct.map_smul_left, LinearMap.smul_apply, map_smul]
    dsimp only [z]
    rw [complexify_map, ← LinearMap.comp_apply, ← TensorProduct.map_comp, hP, hQ]
    exact congrArg (ρ a * ·) (ellipticInversePolarization_label_scalar ε τ)
  have hρ : (∑ j, ρ (b j) * ρ (b.traceDual j)) = 1 := by
    simpa [Mumford.SeparabilityTensor.separabilityTensor] using
      Mumford.SeparabilityTensor.separabilityTensor_evaluate b ρ ρ
  change TensorProduct.lid ℂ ℂ (TensorProduct.map P Q (T _)) = _
  rw [hmid]
  simp only [map_sum, hT, map_smul, smul_eq_mul]
  trans ∑ j, ρ (b j) * (ρ (b.traceDual j) * (τ ε.imaginaryElement)⁻¹)
  · exact Finset.sum_congr rfl fun j _ => congrArg (ρ (b j) * ·) (hsingle (b.traceDual j))
  · simp only [← mul_assoc]
    rw [← Finset.sum_mul, hρ, one_mul]

#print axioms ellipticInversePolarization_label_scalar
#print axioms ellipticInversePolarization_embedding_scalar
#print axioms exists_elliptic_label_divisor_with_scalar

end

end Mumford.QuadraticCompanion
