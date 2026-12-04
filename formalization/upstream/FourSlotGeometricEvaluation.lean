import MumfordUpstream.FourSlotGroupedSource
import MumfordUpstream.FourSlotTensorEvaluation

/-! # The complete Betti evaluation of the geometric four-slot pairing -/

namespace Mumford.AllPowersPairings

open OAI.AlgebraicGeometry OAI.AlgebraicTopology Products.CupCohomology
open OAI.AlgebraicGeometry.ComplexMultiplication.CMAbelianVariety.CM
open Mumford.AbelianProducts Mumford.GeometricCorrespondences Mumford.MumfordSquare Mumford.SlotInvariants
open Mumford.ExteriorSquare (CupComparison HodgeOne)
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

universe u

private theorem externalCup_smul_units (X : Variety) (a : ℚ) (s : ℤˣ)
    (x y : X.rationalCohomology 5) :
    nativeExternalCup X X 5 5 ((a • (s • x)) ⊗ₜ[ℚ] y) =
      a • (s • nativeExternalCup X X 5 5 (x ⊗ₜ[ℚ] y)) := by
  simp only [Units.smul_def]
  rw [← TensorProduct.smul_tmul', map_smul, ← TensorProduct.smul_tmul', map_zsmul]

/-- Once the two degree-five maps are fixed, the actual middle H⁴ tensor
of the crossed cycle is the explicit sum of products of their values on
the ordered five-factor cup classes. The two geometric diagonal maps and
all source ordering signs are included. -/
theorem fourSlot_repeatedTensor_of_label_expansion (A B E : AbelianVariety)
    (hA : A.variety.complexDimension = 4)
    (F G : Correspondence (auxiliaryProduct B E).variety A.variety 3 1)
    (F₂ G₂ : Correspondence (halfProduct B E 1).variety (square A) 5 1)
    (hF₂ : FourSlotHalfRealization.{u} A B E hA F F₂) (hG₂ : FourSlotHalfRealization.{u} A B E hA G G₂)
    {H : HodgeOne (halfProduct B E 1)} (C : CupComparison (halfProduct B E 1) H)
    (K : Type u) [Field K] [Algebra ℚ K] (σ : SlotPerm (Fin 3) (Fin 2)) {ι : Type*} [Fintype ι]
    (c : Fin 5 → Fin 2 → ι → K)
    (v w : ∀ j : Fin 5, Fin 2 → ι → (auxiliaryFactor B E j).variety.rationalCohomology 1) :
    let hY : (square A).complexDimension = 8 := by
      change (nativeProduct A.variety A.variety).complexDimension = 8
      rw [nativeProduct_dim, hA]
    let pick (z : Fin 10 → ι) (j : Fin 5) (k : Fin 2) := z ((pairingIndices 1).symm (j, k))
    let x (z : Fin 10 → ι) (k : Fin 2) := auxiliarySlotCup B E (fun j => v j k (pick z j k))
    let y (z : Fin 10 → ι) (k : Fin 2) := auxiliarySlotCup B E (fun j =>
      let l := (labelPermutation σ j).symm k
      w j l (pick z j l))
    let x₀ (z : Fin 10 → ι) := (-1 : ℚ) ^ (Nat.choose 10 2) •
      ((halfGroupingPermutation ordinaryOrder).sign⁻¹ • x z 0)
    let y₀ (z : Fin 10 → ι) := (halfGroupingPermutation σ).sign⁻¹ • y z 0
    let cup := singularCohomologyCup (R := ℚ) (Betti.Scheme.schemePointSpace A.toOver) 1 1
    repeatMiddleTensor K A
      (((TensorProduct.map (F₂.realizedDegreeTen hY) (G₂.realizedDegreeTen hY)).baseChange K)
        (actualPairingTensor K B E 1 σ (fun j k => ∑ b, c j k b ⊗ₜ[ℚ] (v j k b ⊗ₜ[ℚ] w j k b)))) =
      ∑ z : Fin 10 → ι,
        ((∏ i : Fin 10, c ((pairingIndices 1) i).1 ((pairingIndices 1) i).2 (z i)) ⊗ₜ[ℚ]
          cup (F.realizedDegreeFive hA (x₀ z)) (F.realizedDegreeFive hA (x z 1))) ⊗ₜ[K]
        ((1 : K) ⊗ₜ[ℚ] cup (G.realizedDegreeFive hA (y₀ z)) (G.realizedDegreeFive hA (y z 1))) := by
  dsimp only
  let S := (auxiliaryProduct B E).variety
  let pick (z : Fin 10 → ι) (j : Fin 5) (k : Fin 2) := z ((pairingIndices 1).symm (j, k))
  let x (z : Fin 10 → ι) (k : Fin 2) := auxiliarySlotCup B E (fun j => v j k (pick z j k))
  let y (z : Fin 10 → ι) (k : Fin 2) := auxiliarySlotCup B E (fun j =>
    let l := (labelPermutation σ j).symm k
    w j l (pick z j l))
  let x₀ (z : Fin 10 → ι) := (-1 : ℚ) ^ (Nat.choose 10 2) •
    ((halfGroupingPermutation ordinaryOrder).sign⁻¹ • x z 0)
  let y₀ (z : Fin 10 → ι) := (halfGroupingPermutation σ).sign⁻¹ • y z 0
  let s (z : Fin 10 → ι) := ∏ i : Fin 10, c ((pairingIndices 1) i).1 ((pairingIndices 1) i).2 (z i)
  have h : actualPairingTensor K B E 1 σ (fun j k => ∑ b, c j k b ⊗ₜ[ℚ] (v j k b ⊗ₜ[ℚ] w j k b)) =
      ∑ z : Fin 10 → ι, s z ⊗ₜ[ℚ]
        (nativeExternalCup S S 5 5 (x₀ z ⊗ₜ[ℚ] x z 1) ⊗ₜ[ℚ]
          nativeExternalCup S S 5 5 (y₀ z ⊗ₜ[ℚ] y z 1)) := by
    refine (fourSlot_actualPairingTensor_grouped K B E C σ c v w).trans ?_
    apply Finset.sum_congr rfl
    intro z _
    have hp := externalCup_smul_units S ((-1 : ℚ) ^ (Nat.choose 10 2))
      (halfGroupingPermutation ordinaryOrder).sign⁻¹ (x z 0) (x z 1)
    have hn := externalCup_smul_units S 1 (halfGroupingPermutation σ).sign⁻¹ (y z 0) (y z 1)
    simp only [one_smul] at hn
    change _ = s z ⊗ₜ[ℚ]
      (nativeExternalCup S S 5 5 (x₀ z ⊗ₜ[ℚ] x z 1) ⊗ₜ[ℚ]
        nativeExternalCup S S 5 5 (y₀ z ⊗ₜ[ℚ] y z 1))
    dsimp only [x₀, y₀]
    rw [hp, hn, ← TensorProduct.smul_tmul']
    rfl
  rw [h]
  exact fourSlot_repeatedTensor_on_grouped_sum A B E hA F G F₂ G₂ hF₂ hG₂ K s x₀ (fun z => x z 1)
    y₀ (fun z => y z 1)

#print axioms fourSlot_repeatedTensor_of_label_expansion

end

end Mumford.AllPowersPairings
