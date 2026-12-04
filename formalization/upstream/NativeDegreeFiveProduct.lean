import MumfordUpstream.NativeProductCorrespondence

/-! # Two degree-five kernels acting on an actual degree-ten cup -/

namespace Mumford.GeometricCorrespondences

open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

/-- A native exterior cup, bilinear in the two classes after extension of
the coefficient field. -/
def coefficientNativeExternalCup (K : Type*) [Field K] [Algebra ℚ K] (X Y : Variety) (p q : ℕ) :
    (K ⊗[ℚ] X.rationalCohomology p) →ₗ[K] (K ⊗[ℚ] Y.rationalCohomology q) →ₗ[K]
      K ⊗[ℚ] (nativeProduct X Y).rationalCohomology (p + q) :=
  TensorProduct.curry ((nativeExternalCup X Y p q).baseChange K ∘ₗ
    (TensorProduct.AlgebraTensorModule.distribBaseChange ℚ K
      (X.rationalCohomology p) (Y.rationalCohomology q)).symm.toLinearMap)

@[simp] theorem coefficientNativeExternalCup_tmul (K : Type*) [Field K] [Algebra ℚ K]
    (X Y : Variety) (p q : ℕ) (a b : K) (x : X.rationalCohomology p) (y : Y.rationalCohomology q) :
    coefficientNativeExternalCup K X Y p q (a ⊗ₜ[ℚ] x) (b ⊗ₜ[ℚ] y) =
      (a * b) ⊗ₜ[ℚ] nativeExternalCup X Y p q (x ⊗ₜ[ℚ] y) := by
  change ((nativeExternalCup X Y p q).baseChange K)
    ((TensorProduct.AlgebraTensorModule.distribBaseChange ℚ K
      (X.rationalCohomology p) (Y.rationalCohomology q)).symm
      ((a ⊗ₜ[ℚ] x) ⊗ₜ[K] (b ⊗ₜ[ℚ] y))) = _
  rw [TensorProduct.AlgebraTensorModule.distribBaseChange_symm_tmul, LinearMap.baseChange_tmul]

namespace Correspondence

variable {X₁ X₂ Y₁ Y₂ : Variety}

/-- The rational Betti map from degree five to degree one of the given
algebraic kernel with a fourfold target. -/
def realizedDegreeFive {X Y : Variety} (F : Correspondence X Y 3 1)
    (hY : Y.complexDimension = 4) : X.rationalCohomology 5 →ₗ[ℚ] Y.rationalCohomology 1 :=
  rationalGradedCycleAction F.first F.second F.codimension 5 1 7
    (by have h := F.degreeEquation; omega) (by omega) F.cycle

/-- The exterior product of two rational kernels of shift `−4` has a single
normalized rational cycle for its `H¹⁰ → H²` action. On the actual exterior
cup it applies the two separate `H⁵ → H¹` maps. The left side is the existing
even correspondence action, over an arbitrary splitting field. -/
theorem exists_degreeTen_to_degreeTwo_of_degreeFive [PathConnectedSpace X₁.analyticSpace]
    [PathConnectedSpace X₂.analyticSpace] [PathConnectedSpace Y₁.analyticSpace] [PathConnectedSpace Y₂.analyticSpace]
    (F : Correspondence X₁ Y₁ 3 1) (G : Correspondence X₂ Y₂ 3 1)
    (m n : ℕ) (hY₁ : 1 + m = 2 * Y₁.complexDimension) (hY₂ : 1 + n = 2 * Y₂.complexDimension) :
    ∃ Γ : Correspondence (nativeProduct X₁ X₂) (nativeProduct Y₁ Y₂) 5 1,
    ∀ (K : Type*) [Field K] [Algebra ℚ K] (a : K ⊗[ℚ] X₁.rationalCohomology 5) (b : K ⊗[ℚ] X₂.rationalCohomology 5),
      Γ.actionWithCoefficients K ((1 : K) ⊗ₜ[ℚ] Γ.cycle) (coefficientNativeExternalCup K X₁ X₂ 5 5 a b) =
      coefficientNativeExternalCup K Y₁ Y₂ 1 1
        (F.gradedAction K 5 1 m (by have h := F.degreeEquation; omega) hY₁ ((1 : K) ⊗ₜ[ℚ] F.cycle) a)
        (G.gradedAction K 5 1 n (by have h := G.degreeEquation; omega) hY₂ ((1 : K) ⊗ₜ[ℚ] G.cycle) b) := by
  have hF : ((F.codimension + F.codimension) + 5) + m = 2 * F.product.complexDimension := by
    have h := F.degreeEquation
    omega
  have hG : ((G.codimension + G.codimension) + 5) + n = 2 * G.product.complexDimension := by
    have h := G.degreeEquation
    omega
  have hdeg : F.codimension + G.codimension + 5 + (nativeProduct Y₁ Y₂).complexDimension =
      1 + (nativeProduct F.product G.product).complexDimension := by
    rw [nativeProduct_dim Y₁ Y₂, nativeProduct_dim F.product G.product]
    have h₁ := F.degreeEquation
    have h₂ := G.degreeEquation
    omega
  obtain ⟨u, hu⟩ := F.exists_normalized_exterior_cycle_action G F.cycle G.cycle
  let Γ := F.exteriorProductWithKernel G 5 1 hdeg u
  have hPΓ : ((Γ.codimension + Γ.codimension) + 10) + (m + n) = 2 * Γ.product.complexDimension := by
    change (((F.codimension + G.codimension) + (F.codimension + G.codimension)) + 10) + (m + n) =
      2 * (nativeProduct F.product G.product).complexDimension
    rw [nativeProduct_dim]
    omega
  have hYΓ : 2 + (m + n) = 2 * (nativeProduct Y₁ Y₂).complexDimension := by
    rw [nativeProduct_dim]
    omega
  refine ⟨Γ, ?_⟩
  intro K _ _ a b
  have hΓ : Γ.actionWithCoefficients K ((1 : K) ⊗ₜ[ℚ] Γ.cycle) =
      (rationalGradedCycleAction Γ.first Γ.second Γ.codimension 10 2 (m + n) hPΓ hYΓ Γ.cycle).baseChange K := by
    rw [← Γ.gradedAction_eq_actionWithCoefficients K (m + n) hPΓ hYΓ]
    exact gradedCycleAction_of_rational K _ _ _ _ _ _ _ _ _
  have h₁ : F.gradedAction K 5 1 m hF hY₁ ((1 : K) ⊗ₜ[ℚ] F.cycle) =
      (rationalGradedCycleAction F.first F.second F.codimension 5 1 m hF hY₁ F.cycle).baseChange K :=
    gradedCycleAction_of_rational K _ _ _ _ _ _ _ _ _
  have h₂ : G.gradedAction K 5 1 n hG hY₂ ((1 : K) ⊗ₜ[ℚ] G.cycle) =
      (rationalGradedCycleAction G.first G.second G.codimension 5 1 n hG hY₂ G.cycle).baseChange K :=
    gradedCycleAction_of_rational K _ _ _ _ _ _ _ _ _
  rw [hΓ, h₁, h₂]
  induction a using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | tmul a x =>
    induction b using TensorProduct.inductionOn with
    | add y z hy hz => simp only [map_add, hy, hz]
    | tmul b y =>
      simp only [coefficientNativeExternalCup_tmul, LinearMap.baseChange_tmul]
      exact congrArg (fun w => (a * b) ⊗ₜ[ℚ] w) (hu 5 5 1 1 m n hF hG hY₁ hY₂ x y)

/-- The same normalized cycle acts on the entire middle tensor summand,
including arbitrary sums and scalar extension of the pure tensors. -/
theorem exists_degreeTen_to_degreeTwo_on_middle_tensor [PathConnectedSpace X₁.analyticSpace]
    [PathConnectedSpace X₂.analyticSpace] [PathConnectedSpace Y₁.analyticSpace] [PathConnectedSpace Y₂.analyticSpace]
    (F : Correspondence X₁ Y₁ 3 1) (G : Correspondence X₂ Y₂ 3 1)
    (m n : ℕ) (hY₁ : 1 + m = 2 * Y₁.complexDimension) (hY₂ : 1 + n = 2 * Y₂.complexDimension) :
    ∃ Γ : Correspondence (nativeProduct X₁ X₂) (nativeProduct Y₁ Y₂) 5 1,
    ∀ (K : Type*) [Field K] [Algebra ℚ K],
      (Γ.actionWithCoefficients K ((1 : K) ⊗ₜ[ℚ] Γ.cycle)).comp ((nativeExternalCup X₁ X₂ 5 5).baseChange K) =
      ((nativeExternalCup Y₁ Y₂ 1 1).baseChange K).comp
        ((TensorProduct.map
          (rationalGradedCycleAction F.first F.second F.codimension 5 1 m
            (by have h := F.degreeEquation; omega) hY₁ F.cycle)
          (rationalGradedCycleAction G.first G.second G.codimension 5 1 n
            (by have h := G.degreeEquation; omega) hY₂ G.cycle)).baseChange K) := by
  obtain ⟨Γ, hΓ⟩ := exists_degreeTen_to_degreeTwo_of_degreeFive F G m n hY₁ hY₂
  refine ⟨Γ, ?_⟩
  intro K _ _
  apply LinearMap.ext
  intro z
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul t z =>
    induction z using TensorProduct.inductionOn with
    | add a b ha hb => simp only [TensorProduct.tmul_add, map_add, ha, hb]
    | tmul x y =>
      have hF : ((F.codimension + F.codimension) + 5) + m = 2 * F.product.complexDimension := by
        have h := F.degreeEquation
        omega
      have hG : ((G.codimension + G.codimension) + 5) + n = 2 * G.product.complexDimension := by
        have h := G.degreeEquation
        omega
      have h₁ : F.gradedAction K 5 1 m hF hY₁ ((1 : K) ⊗ₜ[ℚ] F.cycle) =
          (rationalGradedCycleAction F.first F.second F.codimension 5 1 m hF hY₁ F.cycle).baseChange K :=
        gradedCycleAction_of_rational K _ _ _ _ _ _ _ _ _
      have h₂ : G.gradedAction K 5 1 n hG hY₂ ((1 : K) ⊗ₜ[ℚ] G.cycle) =
          (rationalGradedCycleAction G.first G.second G.codimension 5 1 n hG hY₂ G.cycle).baseChange K :=
        gradedCycleAction_of_rational K _ _ _ _ _ _ _ _ _
      have h := hΓ K (t ⊗ₜ[ℚ] x) ((1 : K) ⊗ₜ[ℚ] y)
      rw [h₁, h₂] at h
      simpa only [LinearMap.comp_apply, LinearMap.baseChange_tmul, TensorProduct.map_tmul,
        coefficientNativeExternalCup_tmul, mul_one] using h

end Correspondence

#print axioms Correspondence.exists_degreeTen_to_degreeTwo_of_degreeFive
#print axioms Correspondence.exists_degreeTen_to_degreeTwo_on_middle_tensor

end

end Mumford.GeometricCorrespondences
