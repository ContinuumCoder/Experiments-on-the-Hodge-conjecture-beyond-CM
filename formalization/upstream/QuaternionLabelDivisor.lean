import MumfordUpstream.PolarizationDivisor
import MumfordUpstream.QuaternionAbelianAction

/-! # The labelled polarization divisors on the actual auxiliary sixfold -/

namespace Mumford.QuaternionHodgeStructure

open Module OAI.AlgebraicGeometry OAI.AlgebraicGeometry.ComplexMultiplication
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open OAI.AlgebraicGeometry.Albanese.Construction.SegreClosed (abelianProduct)
open WeightOne.CM EmbeddingDecomposition.CM EmbeddingHodgeType.CM
open PolarizationTensor PairingEndomorphismTwists PolarizationMixedClass
open scoped TensorProduct

noncomputable section

set_option maxRecDepth 4096

variable {K : Type*} [Field K] [Algebra ℚ K]

private theorem project_first_tensor {U V : Type*} [AddCommGroup U] [Module ℚ U]
    [AddCommGroup V] [Module ℚ V] {ι : Type*} [Fintype ι]
    (c : ι → K) (L : ι → Module.End ℚ U) (z : U ⊗[ℚ] V) :
    let e := TensorProduct.AlgebraTensorModule.distribBaseChange ℚ K U V
    e.symm (TensorProduct.map (∑ i, c i • (L i).baseChange K) LinearMap.id (e ((1 : K) ⊗ₜ[ℚ] z))) =
      ∑ i, c i ⊗ₜ[ℚ] TensorProduct.map (L i) (LinearMap.id (R := ℚ) (M := V)) z := by
  dsimp only
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, Finset.sum_add_distrib, hx, hy]
  | tmul x y =>
    simp only [TensorProduct.AlgebraTensorModule.distribBaseChange_tmul, TensorProduct.map_tmul,
      LinearMap.id_apply, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.baseChange_tmul,
      TensorProduct.sum_tmul, map_sum, TensorProduct.smul_tmul', smul_eq_mul, mul_one,
      TensorProduct.AlgebraTensorModule.distribBaseChange_symm_tmul]

variable {E : Type} [Field E] [NumberField E] [Algebra ℚ E]

/-- The first-factor projector specified by an embedding of the compositum
in the coefficient field. -/
def compositumBettiProjector (H : WeightOneHodgeStructure (E × E))
    (B : CMKnownResults.CM.HodgeRealization H) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℚ E) (σ : E →ₐ[ℚ] K) : Module.End K (K ⊗[ℚ] B.abelianVariety.variety.rationalCohomology 1) :=
  ∑ i, σ (b i) • (sixfoldBettiAction E H B (b.traceDual i)).baseChange K

open Classical in
/-- Over the complex numbers this is the coordinate projector onto exactly
the specified two-dimensional summand of the actual auxiliary H¹. -/
theorem compositumBettiProjector_complex_coordinates (H : WeightOneHodgeStructure (E × E))
    (B : CMKnownResults.CM.HodgeRealization H) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℚ E) (σ τ : Emb E)
    (x : Complexification (B.abelianVariety.variety.rationalCohomology 1)) :
    realizationCoordinates E H B (compositumBettiProjector H B b σ x) τ =
      if σ = τ then realizationCoordinates E H B x τ else 0 := by
  simpa only [compositumBettiProjector, LinearMap.sum_apply, LinearMap.smul_apply] using
    realizationCoordinates_embedding_projector E H B b σ τ x

/-- The component of the inverse polarization for the specified field
embedding is represented by a genuine divisor on the actual square.
The scalar action on the abelian realization is constructed from its
weight-one comparison. -/
theorem exists_compositum_label_divisor
    (P Q : Emb E → Submodule ℂ (ℂ × ℂ))
    (hc : ∀ σ, IsCompl (P σ) (Q σ))
    (hj : ∀ σ v, conjugateBinary v ∈ Q σ ↔ v ∈ P (conjugateEmbedding σ))
    (B : CMKnownResults.CM.HodgeRealization (hodgeStructure E P Q hc hj))
    (π : CM.Polarization.WeightOnePolarization (hodgeStructure E P Q hc hj))
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℚ E) (σ : E →ₐ[ℚ] K) :
    let A := B.abelianVariety
    let X := (abelianProduct A A).variety
    let U := A.variety.rationalCohomology 1
    let F := TensorProduct.AlgebraTensorModule.distribBaseChange ℚ K U U
    let z := TensorProduct.map B.comparison.toLinearMap B.comparison.toLinearMap
      (inverseTensor π.form π.nondegenerate)
    ∃ D : K ⊗[ℚ] RationalDimensionCycle X 1,
      (X.rationalCycleClass 1).baseChange K D = (mixedExternal A A).baseChange K
        (F.symm (TensorProduct.map (compositumBettiProjector _ B b σ) LinearMap.id (F ((1 : K) ⊗ₜ[ℚ] z)))) := by
  dsimp only
  let H := hodgeStructure E P Q hc hj
  let A := B.abelianVariety
  let z := TensorProduct.map B.comparison.toLinearMap B.comparison.toLinearMap
    (inverseTensor π.form π.nondegenerate)
  obtain ⟨e, he, _⟩ := abelianRealization_compositum_action E P Q hc hj B
  obtain ⟨D, hD⟩ := inversePolarization_embeddingDivisor H π B b σ e
  refine ⟨D, hD.trans ?_⟩
  rw [compositumBettiProjector, project_first_tensor]
  simp only [he, MulOpposite.unop_op, map_sum, LinearMap.baseChange_tmul]

#print axioms compositumBettiProjector_complex_coordinates
#print axioms exists_compositum_label_divisor

end

end Mumford.QuaternionHodgeStructure
