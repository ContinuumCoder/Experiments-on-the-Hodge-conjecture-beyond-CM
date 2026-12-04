import MumfordUpstream.PolarizationMixedClass
import OAI.AlgebraicGeometry.HodgeConjecture.DegreeTwo.Algebraicity

/-! Apply the actual rational Lefschetz `(1,1)` theorem to the specified
inverse polarization tensor. This provides the divisor used as the seed
for the field-embedding projector in Section 4. -/

namespace Mumford.PolarizationMixedClass

open OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.Albanese.Construction.SegreClosed (abelianProduct)
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open OAI.AlgebraicGeometry.ComplexMultiplication
open WeightOne.CM PolarizationTensor PairingEndomorphismTwists GeometricCorrespondences
open scoped TensorProduct

noncomputable section

variable {U : Type*} [AddCommGroup U] [Module ℚ U]

/-- The rational inverse polarization is realized by a codimension-one
cycle on the actual square of its abelian realization. -/
theorem inversePolarization_mixedDivisor (H : WeightOneHodgeStructure U)
    (P : CM.Polarization.WeightOnePolarization H) (R : CMKnownResults.CM.HodgeRealization H) :
    let : FiniteDimensional ℚ U := H.finiteDimensional
    let A := R.abelianVariety
    let X := (abelianProduct A A).variety
    ∃ D : RationalDimensionCycle X 1, X.rationalCycleClass 1 D = mixedExternal A A
      (TensorProduct.map R.comparison.toLinearMap R.comparison.toLinearMap
        (inverseTensor P.form P.nondegenerate)) := by
  dsimp only
  obtain ⟨D, hD⟩ := HodgeConjecture.DegreeTwo.Algebraicity.CM.degree_two_algebraicity_unconditional
    _ _ (inversePolarization_mixedClass_hodge H P R)
  refine ⟨D, ?_⟩
  rw [CycleClass.Thom.GeometricTrace.Constructions.HigherThom.rationalCycleClassMap_eq_geometric]
  exact hD

/-- The embedding component of the inverse polarization is an actual
divisor class after extension to the coefficient field. -/
theorem inversePolarization_embeddingDivisor (H : WeightOneHodgeStructure U)
    (P : CM.Polarization.WeightOnePolarization H) (R : CMKnownResults.CM.HodgeRealization H)
    {E K : Type*} [Field E] [Algebra ℚ E] [FiniteDimensional ℚ E] [Algebra.IsSeparable ℚ E]
    [Field K] [Algebra ℚ K] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℚ E) (σ : E →ₐ[ℚ] K) (e : E →ₐ[ℚ] RationalGroupEnd R.abelianVariety) :
    let : FiniteDimensional ℚ U := H.finiteDimensional
    let A := R.abelianVariety
    let X := (abelianProduct A A).variety
    let z := TensorProduct.map R.comparison.toLinearMap R.comparison.toLinearMap
      (inverseTensor P.form P.nondegenerate)
    ∑ i, σ (b i) ⊗ₜ[ℚ] mixedExternal A A
      (TensorProduct.map (MulOpposite.unop (rationalGroupEndH1 A (e (b.traceDual i)))) LinearMap.id z) ∈
      coefficientCycleClasses K X 1 := by
  dsimp only
  let A := R.abelianVariety
  let : FiniteDimensional ℚ U := H.finiteDimensional
  let z := TensorProduct.map R.comparison.toLinearMap R.comparison.toLinearMap
    (inverseTensor P.form P.nondegenerate)
  obtain ⟨D, hD⟩ := inversePolarization_mixedDivisor H P R
  have hz : mixedExternal A A z ∈ (abelianProduct A A).variety.geometricAlgebraicClasses 1 := by
    refine ⟨D, ?_⟩
    rw [← CycleClass.Thom.GeometricTrace.Constructions.HigherThom.rationalCycleClassMap_eq_geometric]
    exact hD
  exact fieldEmbeddingTwist_mixedDivisor A A z hz b σ e

#print axioms inversePolarization_mixedDivisor
#print axioms inversePolarization_embeddingDivisor

end

end Mumford.PolarizationMixedClass
