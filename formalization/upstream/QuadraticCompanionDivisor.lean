import MumfordUpstream.PolarizationDivisor
import MumfordUpstream.RiemannRealization
import MumfordUpstream.RationalAbelianActions
import OAI.AlgebraicGeometry.AbelianVariety.BettiNumbers
import OAI.AlgebraicGeometry.ComplexMultiplication.CM.Polarization

/-! # The labelled divisors on the two elliptic factors of the cube -/

namespace Mumford.QuadraticCompanion

open Module OAI.AlgebraicGeometry OAI.AlgebraicGeometry.ComplexMultiplication
open OAI.AlgebraicGeometry.ComplexMultiplication.CM
open OAI.AlgebraicGeometry.AbelianVariety.BettiNumbers.Constructions.ExteriorCohomology
open OAI.AlgebraicGeometry.Albanese.Construction.SegreClosed (abelianProduct)
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open WeightOne.CM EmbeddingHodgeType.CM GeometricCorrespondences
open scoped TensorProduct

noncomputable section

set_option maxRecDepth 4096

variable {E : Type} [Field E] [NumberField E] [Algebra ℚ E] [NumberField.IsCMField E]

private theorem conjugate_ne (σ : E →ₐ[ℚ] ℂ) : conjugateEmbedding σ ≠ σ := by
  intro h
  obtain ⟨x, hx⟩ := TypeHodgeStructure.CMEmbeddingType.exists_positive_im σ
  have he := congrArg (fun ρ : E →ₐ[ℚ] ℂ => (ρ x).im) h
  change -(σ x).im = (σ x).im at he
  linarith

open Classical in
/-- The CM type of a quadratic field with the stipulated holomorphic line. -/
def chosenType (hE : finrank ℚ E = 2) (σ : E →ₐ[ℚ] ℂ) : TypeHodgeStructure.CMEmbeddingType E := by
  refine ⟨fun τ => decide (τ = σ), fun τ => ?_⟩
  have hu : (Finset.univ : Finset (E →ₐ[ℚ] ℂ)) = {σ, conjugateEmbedding σ} := by
    symm
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    simp [AlgHom.card, hE, Ne.symm (conjugate_ne σ)]
  have hτ : τ = σ ∨ τ = conjugateEmbedding σ := by
    have hm : τ ∈ ({σ, conjugateEmbedding σ} : Finset (E →ₐ[ℚ] ℂ)) := hu ▸ Finset.mem_univ τ
    simpa using hm
  rcases hτ with rfl | rfl <;> simp [conjugate_ne]

theorem chosenType_holomorphic (hE : finrank ℚ E = 2) (σ : E →ₐ[ℚ] ℂ) :
    EmbeddingDecomposition.CM.embeddingVector E σ ∈ (chosenType hE σ).hodgeStructure.holomorphic := by
  apply ((chosenType hE σ).embeddingVector_mem_subspace true σ).mpr
  simp [chosenType]

variable (ε : TypeHodgeStructure.CMEmbeddingType E)

private abbrev H := ε.hodgeStructure

/-- Multiplication by the CM field on the actual first Betti group. -/
def bettiScalar (R : CMKnownResults.CM.HodgeRealization (H ε)) : E →ₐ[ℚ] H1End R.abelianVariety :=
  (R.comparison.conjAlgEquiv ℚ).toAlgHom.comp (Algebra.lmul ℚ E)

omit [NumberField.IsCMField E] in
/-- The CM field acts by rational algebraic endomorphisms on the specified
realization, with its prescribed multiplication on first cohomology. -/
theorem abelianRealization_quadratic_action (R : CMKnownResults.CM.HodgeRealization (H ε)) :
    ∃! e : E →ₐ[ℚ] RationalGroupEnd R.abelianVariety, ∀ a,
      rationalGroupEndH1 R.abelianVariety (e a) = MulOpposite.op (bettiScalar ε R a) := by
  let A := R.abelianVariety
  let e := R.comparison.baseChange ℚ ℂ _ _
  have hρ (a : E) (x : Complexification (A.variety.rationalCohomology 1)) :
      (bettiScalar ε R a).baseChange ℂ x =
        e ((scalarEndomorphism E a).baseChange ℂ (e.symm x)) := by
    change (R.comparison.conjAlgEquiv ℚ (Algebra.lmul ℚ E a)).baseChange ℂ x = _
    rw [LinearEquiv.conjAlgEquiv_apply]
    simp only [LinearMap.baseChange_comp, LinearMap.comp_apply]
    rfl
  apply algebraizeRationalFieldAction A (bettiScalar ε R)
  · intro a v hv
    rw [hρ]
    apply (R.holomorphic _).mpr
    apply ε.scalarEndomorphism_preserves a true
    apply (R.holomorphic (e.symm v)).mp
    change e (e.symm v) ∈ _
    simpa only [e.apply_symm_apply] using hv
  · intro a v hv
    rw [hρ]
    apply (R.antiholomorphic _).mpr
    apply ε.scalarEndomorphism_preserves a false
    apply (R.antiholomorphic (e.symm v)).mp
    change e (e.symm v) ∈ _
    simpa only [e.apply_symm_apply] using hv

/-- The trace-dual divisor exists on the specified realization. -/
theorem ellipticLabelDivisor_on_realization (R : CMKnownResults.CM.HodgeRealization (H ε))
    (K : Type*) [Field K] [Algebra ℚ K] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℚ E) (τ : E →ₐ[ℚ] K) :
    let A := R.abelianVariety
    let X := (abelianProduct A A).variety
    let z := TensorProduct.map R.comparison.toLinearMap R.comparison.toLinearMap
      (PolarizationTensor.inverseTensor ε.polarization.form ε.polarization.nondegenerate)
    ∃ D : K ⊗[ℚ] RationalDimensionCycle X 1,
      (X.rationalCycleClass 1).baseChange K D =
        ∑ i, τ (b i) ⊗ₜ[ℚ] PairingEndomorphismTwists.mixedExternal A A
          (TensorProduct.map (bettiScalar ε R (b.traceDual i)) LinearMap.id z) := by
  dsimp only
  obtain ⟨e, he, _⟩ := abelianRealization_quadratic_action ε R
  obtain ⟨D, hD⟩ := Mumford.PolarizationMixedClass.inversePolarization_embeddingDivisor
    ε.hodgeStructure ε.polarization R b τ e
  refine ⟨D, ?_⟩
  simpa only [he, MulOpposite.unop_op] using hD

/-- The chosen elliptic factor has the prescribed type and its inverse
polarization has a genuine trace-dual divisor at every coefficient-field
embedding. The same elliptic curve and action work for all slots. -/
theorem exists_elliptic_with_label_divisors (hE : finrank ℚ E = 2) (σ : E →ₐ[ℚ] ℂ) :
    let ε := chosenType hE σ
    ∃ R : CMKnownResults.CM.HodgeRealization ε.hodgeStructure,
      R.abelianVariety.variety.complexDimension = 1 ∧
      ∀ (K : Type*) [Field K] [Algebra ℚ K] {ι : Type*} [Fintype ι] [DecidableEq ι]
        (b : Basis ι ℚ E) (τ : E →ₐ[ℚ] K),
        let A := R.abelianVariety
        let X := (abelianProduct A A).variety
        let z := TensorProduct.map R.comparison.toLinearMap R.comparison.toLinearMap
          (PolarizationTensor.inverseTensor ε.polarization.form ε.polarization.nondegenerate)
        ∃ D : K ⊗[ℚ] RationalDimensionCycle X 1,
          (X.rationalCycleClass 1).baseChange K D =
            ∑ i, τ (b i) ⊗ₜ[ℚ] PairingEndomorphismTwists.mixedExternal A A
              (TensorProduct.map (bettiScalar ε R (b.traceDual i)) LinearMap.id z) := by
  dsimp only
  let ε := chosenType hE σ
  obtain ⟨R⟩ := Mumford.polarizedWeightOneH1Realized ε.hodgeStructure ε.polarization
  have hr := R.comparison.finrank_eq
  rw [hE, abelian_h1_finrank] at hr
  exact ⟨R, by omega, fun K _ _ ι _ _ b τ => ellipticLabelDivisor_on_realization ε R K b τ⟩

#print axioms chosenType_holomorphic
#print axioms ellipticLabelDivisor_on_realization
#print axioms exists_elliptic_with_label_divisors

end

end Mumford.QuadraticCompanion
