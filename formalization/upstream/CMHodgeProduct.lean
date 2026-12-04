import OAI.AlgebraicGeometry.ComplexMultiplication.WeightOne
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-! # Hodge-preserving rank-one CM field-product data -/

namespace Mumford.CMHodgeProduct

open Module OAI.AlgebraicGeometry.ComplexMultiplication WeightOne.CM

noncomputable section

variable {U : Type*} [AddCommGroup U] [Module ℚ U]

def onProduct {n : ℕ} (K : Fin n → Type) [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    (e : U ≃ₗ[ℚ] (∀ i, K i)) (a : ∀ i, K i) : Module.End ℚ U :=
  e.symm.toLinearMap ∘ₗ LinearMap.mul ℚ (∀ i, K i) a ∘ₗ e.toLinearMap

/-- The rank-one field-product model on an actual rational Hodge vector
space, in the form used by the pinned geometric CM theorem. -/
structure HodgeProduct (H : WeightOneHodgeStructure U) where
  n : ℕ
  K : Fin n → Type
  [fields : ∀ i, Field (K i)]
  [numberFields : ∀ i, NumberField (K i)]
  [CMFields : ∀ i, NumberField.IsCMField (K i)]
  comparison : U ≃ₗ[ℚ] (∀ i, K i)
  hodge : ∀ a, IsHodgeMap H H (onProduct K comparison a)

attribute [instance] HodgeProduct.fields HodgeProduct.numberFields HodgeProduct.CMFields

end

end Mumford.CMHodgeProduct
