import MumfordUpstream.NativeProductCorrespondence

/-! # The exterior product of the two half-kernels for four slots -/

namespace Mumford.GeometricCorrespondences

open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace Correspondence

/-- The rational Betti action of a degree-ten to degree-two kernel with
target an eightfold. -/
def realizedDegreeTen {X Y : Variety} (Γ : Correspondence X Y 5 1)
    (hY : Y.complexDimension = 8) : X.rationalCohomology 10 →ₗ[ℚ] Y.rationalCohomology 2 :=
  rationalGradedCycleAction Γ.first Γ.second Γ.codimension 10 2 14
    (by have h := Γ.degreeEquation; omega) (by omega) Γ.cycle

/-- The degree-ten action agrees with the old even action after extending
the coefficients of the genuine rational kernel. -/
theorem realizedDegreeTen_baseChange {X Y : Variety} (Γ : Correspondence X Y 5 1)
    (hY : Y.complexDimension = 8) (K : Type*) [Field K] [Algebra ℚ K] :
    (Γ.realizedDegreeTen hY).baseChange K = Γ.actionWithCoefficients K ((1 : K) ⊗ₜ[ℚ] Γ.cycle) := by
  have hP : ((Γ.codimension + Γ.codimension) + 10) + 14 = 2 * Γ.product.complexDimension := by
    have h := Γ.degreeEquation
    omega
  have hY' : 2 + 14 = 2 * Y.complexDimension := by omega
  rw [← Γ.gradedAction_eq_actionWithCoefficients K 14 hP hY']
  exact (gradedCycleAction_of_rational K _ _ _ _ _ _ _ _ _).symm

/-- An exterior product of two actual half-kernels acts on the full middle
`(10,10)` input summand by the two separate rational Betti actions. -/
theorem exists_degreeTwenty_to_degreeFour_on_middle_tensor
    {X₁ X₂ Y₁ Y₂ : Variety} [PathConnectedSpace X₁.analyticSpace] [PathConnectedSpace X₂.analyticSpace]
    [PathConnectedSpace Y₁.analyticSpace] [PathConnectedSpace Y₂.analyticSpace]
    (F : Correspondence X₁ Y₁ 5 1) (G : Correspondence X₂ Y₂ 5 1)
    (hY₁ : Y₁.complexDimension = 8) (hY₂ : Y₂.complexDimension = 8) :
    ∃ Γ : Correspondence (nativeProduct X₁ X₂) (nativeProduct Y₁ Y₂) 10 2,
    ∀ (K : Type*) [Field K] [Algebra ℚ K],
      (Γ.actionWithCoefficients K ((1 : K) ⊗ₜ[ℚ] Γ.cycle)).comp ((nativeExternalCup X₁ X₂ 10 10).baseChange K) =
        ((nativeExternalCup Y₁ Y₂ 2 2).baseChange K).comp
          ((TensorProduct.map (F.realizedDegreeTen hY₁) (G.realizedDegreeTen hY₂)).baseChange K) := by
  have hF : ((F.codimension + F.codimension) + 10) + 14 = 2 * F.product.complexDimension := by
    have h := F.degreeEquation
    omega
  have hG : ((G.codimension + G.codimension) + 10) + 14 = 2 * G.product.complexDimension := by
    have h := G.degreeEquation
    omega
  have hdeg : F.codimension + G.codimension + 10 + (nativeProduct Y₁ Y₂).complexDimension =
      2 + (nativeProduct F.product G.product).complexDimension := by
    rw [nativeProduct_dim Y₁ Y₂, nativeProduct_dim F.product G.product]
    have h₁ := F.degreeEquation
    have h₂ := G.degreeEquation
    omega
  obtain ⟨u, hu⟩ := F.exists_normalized_exterior_cycle_action G F.cycle G.cycle
  let Γ := F.exteriorProductWithKernel G 10 2 hdeg u
  have hPΓ : ((Γ.codimension + Γ.codimension) + 20) + 28 = 2 * Γ.product.complexDimension := by
    change (((F.codimension + G.codimension) + (F.codimension + G.codimension)) + 20) + 28 =
      2 * (nativeProduct F.product G.product).complexDimension
    rw [nativeProduct_dim]
    omega
  have hYΓ : 4 + 28 = 2 * (nativeProduct Y₁ Y₂).complexDimension := by
    rw [nativeProduct_dim]
    omega
  let E := rationalGradedCycleAction Γ.first Γ.second Γ.codimension 20 4 28 hPΓ hYΓ Γ.cycle
  refine ⟨Γ, ?_⟩
  intro K _ _
  have hΓ : Γ.actionWithCoefficients K ((1 : K) ⊗ₜ[ℚ] Γ.cycle) = E.baseChange K := by
    rw [← Γ.gradedAction_eq_actionWithCoefficients K 28 hPΓ hYΓ]
    exact gradedCycleAction_of_rational K _ _ _ _ _ _ _ _ _
  rw [hΓ, ← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp]
  congr 1
  apply TensorProduct.ext'
  intro x y
  simp only [LinearMap.comp_apply, TensorProduct.map_tmul]
  exact hu 10 10 2 2 14 14 hF hG (by omega) (by omega) x y

#print axioms exists_degreeTwenty_to_degreeFour_on_middle_tensor

end Correspondence

end

end Mumford.GeometricCorrespondences
