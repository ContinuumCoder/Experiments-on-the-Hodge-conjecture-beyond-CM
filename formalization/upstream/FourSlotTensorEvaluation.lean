import MumfordUpstream.FourSlotHalfActionNormalization

/-! # Evaluating the grouped crossed tensor in the actual square -/

namespace Mumford.AllPowersPairings

open OAI.AlgebraicGeometry OAI.AlgebraicTopology Products.CupCohomology
open OAI.AlgebraicGeometry.ComplexMultiplication.CMAbelianVariety.CM
open Mumford.AbelianProducts Mumford.GeometricCorrespondences Mumford.MumfordSquare
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

universe u

/-- The two genuine halves of the crossed correspondence, followed by the
two diagonals, evaluate a grouped source term by the ordinary cups of the
four degree-five Betti maps. The displayed result keeps the two degree-two
factors before the exterior product on the square. -/
theorem fourSlot_repeatedTensor_on_grouped_sum (A B E : AbelianVariety)
    (hA : A.variety.complexDimension = 4)
    (F G : Correspondence (auxiliaryProduct B E).variety A.variety 3 1)
    (F₂ G₂ : Correspondence (halfProduct B E 1).variety (square A) 5 1)
    (hF₂ : FourSlotHalfRealization.{u} A B E hA F F₂)
    (hG₂ : FourSlotHalfRealization.{u} A B E hA G G₂)
    (K : Type u) [Field K] [Algebra ℚ K] {ι : Type*} [Fintype ι] (c : ι → K)
    (x₀ x₁ y₀ y₁ : ι → (auxiliaryProduct B E).variety.rationalCohomology 5) :
    let S := (auxiliaryProduct B E).variety
    let hY : (square A).complexDimension = 8 := by
      change (nativeProduct A.variety A.variety).complexDimension = 8
      rw [nativeProduct_dim, hA]
    let cup := singularCohomologyCup (R := ℚ) (Betti.Scheme.schemePointSpace A.toOver) 1 1
    repeatMiddleTensor K A
      (((TensorProduct.map (F₂.realizedDegreeTen hY) (G₂.realizedDegreeTen hY)).baseChange K)
        (∑ i, c i ⊗ₜ[ℚ] (nativeExternalCup S S 5 5 (x₀ i ⊗ₜ[ℚ] x₁ i) ⊗ₜ[ℚ]
          nativeExternalCup S S 5 5 (y₀ i ⊗ₜ[ℚ] y₁ i)))) =
      ∑ i, (c i ⊗ₜ[ℚ] cup (F.realizedDegreeFive hA (x₀ i)) (F.realizedDegreeFive hA (x₁ i))) ⊗ₜ[K]
        ((1 : K) ⊗ₜ[ℚ] cup (G.realizedDegreeFive hA (y₀ i)) (G.realizedDegreeFive hA (y₁ i))) := by
  dsimp only
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  let p := evenPullback (repeatedPair A) 1
  let Y := square A
  let S := (auxiliaryProduct B E).variety
  let d := TensorProduct.AlgebraTensorModule.distribBaseChange ℚ K
    (A.variety.rationalCohomology 2) (A.variety.rationalCohomology 2)
  let hY : Y.complexDimension = 8 := by
    change (nativeProduct A.variety A.variety).complexDimension = 8
    rw [nativeProduct_dim, hA]
  let x := nativeExternalCup S S 5 5 (x₀ i ⊗ₜ[ℚ] x₁ i)
  let y := nativeExternalCup S S 5 5 (y₀ i ⊗ₜ[ℚ] y₁ i)
  let f := F₂.realizedDegreeTen hY
  let g := G₂.realizedDegreeTen hY
  change d (((TensorProduct.map p p).baseChange K)
    (((TensorProduct.map f g).baseChange K) (c i ⊗ₜ[ℚ] (x ⊗ₜ[ℚ] y)))) = _
  rw [LinearMap.baseChange_tmul, TensorProduct.map_tmul, LinearMap.baseChange_tmul, TensorProduct.map_tmul,
    TensorProduct.AlgebraTensorModule.distribBaseChange_tmul]
  have hx := fourSlot_halfAction_is_cup A B E hA F F₂ hF₂ K (c i) (x₀ i) (x₁ i)
  have hy := fourSlot_halfAction_is_cup A B E hA G G₂ hG₂ K 1 (y₀ i) (y₁ i)
  simp only [LinearMap.baseChange_tmul] at hx hy
  exact congrArg₂ (TensorProduct.tmul K) hx hy

#print axioms fourSlot_repeatedTensor_on_grouped_sum

end

end Mumford.AllPowersPairings
