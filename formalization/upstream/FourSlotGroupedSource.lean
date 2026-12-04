import MumfordUpstream.FourSlotHalfGrouping

/-! # Explicit grouped source terms of the genuine ten-divisor class -/

namespace Mumford.AllPowersPairings

open OAI.AlgebraicGeometry.ComplexMultiplication.CMAbelianVariety.CM
open Mumford.AbelianProducts Mumford.GeometricCorrespondences Mumford.SlotInvariants
open Mumford.ExteriorSquare (CupComparison HodgeOne)
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

/-- The unchanged matching of the two slots at each of the three labels. -/
def ordinaryOrder : SlotPerm (Fin 3) (Fin 2) := fun _ => Equiv.refl _

private theorem secondIndex_ordinaryOrder (j : Fin 5) (k : Fin 2) :
    secondIndex ordinaryOrder j k = k := by
  unfold ordinaryOrder secondIndex
  split <;> rfl

private theorem labelPermutation_ordinaryOrder (j : Fin 5) : labelPermutation ordinaryOrder j = 1 := by
  unfold labelPermutation ordinaryOrder
  split <;> rfl

/-- The actual ten-divisor tensor is a sum of explicit middle Künneth
classes, with the five inputs in each genuine normalized-cube slot grouped
together before applying the two half-kernels. The input divisors may have
a common indexing set for their elementary tensor expansions. -/
theorem fourSlot_actualPairingTensor_grouped (K : Type*) [Field K] [Algebra ℚ K]
    (B E : AbelianVariety) {H : HodgeOne (halfProduct B E 1)} (C : CupComparison (halfProduct B E 1) H)
    (σ : SlotPerm (Fin 3) (Fin 2)) {ι : Type*} [Fintype ι]
    (c : Fin 5 → Fin 2 → ι → K)
    (u v : ∀ j : Fin 5, Fin 2 → ι → (auxiliaryFactor B E j).variety.rationalCohomology 1) :
    let S := (auxiliaryProduct B E).variety
    let atLabel (w : Fin 10 → ι) (j : Fin 5) (k : Fin 2) := w ((pairingIndices 1).symm (j, k))
    let x (w : Fin 10 → ι) (k : Fin 2) := auxiliarySlotCup B E (fun j => u j k (atLabel w j k))
    let y (w : Fin 10 → ι) (k : Fin 2) := auxiliarySlotCup B E (fun j =>
      let l := (labelPermutation σ j).symm k
      v j l (atLabel w j l))
    actualPairingTensor K B E 1 σ (fun j k => ∑ a, c j k a ⊗ₜ[ℚ] (u j k a ⊗ₜ[ℚ] v j k a)) =
      ∑ w : Fin 10 → ι,
        (∏ i : Fin 10, c ((pairingIndices 1) i).1 ((pairingIndices 1) i).2 (w i)) ⊗ₜ[ℚ]
          ((-1 : ℚ) ^ (Nat.choose 10 2) •
            (((halfGroupingPermutation ordinaryOrder).sign⁻¹ •
              nativeExternalCup S S 5 5 (x w 0 ⊗ₜ[ℚ] x w 1)) ⊗ₜ[ℚ]
              ((halfGroupingPermutation σ).sign⁻¹ •
                nativeExternalCup S S 5 5 (y w 0 ⊗ₜ[ℚ] y w 1)))) := by
  dsimp only
  have h := actualPairingTensor_sum_decomposable K B E 1 σ (ι := fun _ _ => ι) c u v
  dsimp only at h
  refine h.trans ?_
  apply Finset.sum_congr rfl
  intro w _
  have hx := fourSlot_orderedHalfCup B E C ordinaryOrder (fun j k => u j k (w ((pairingIndices 1).symm (j, k))))
  have hy := fourSlot_orderedHalfCup B E C σ (fun j k => v j k (w ((pairingIndices 1).symm (j, k))))
  have hIndex (i : Fin 10) : (pairingIndices 1).symm (((pairingIndices 1) i).1, ((pairingIndices 1) i).2) = i :=
    (pairingIndices 1).symm_apply_apply i
  dsimp only at hx hy
  simp only [secondIndex_ordinaryOrder, labelPermutation_ordinaryOrder, hIndex] at hx
  simp only [hIndex] at hy
  exact congrArg (fun z => (∏ i : Fin 10, c ((pairingIndices 1) i).1 ((pairingIndices 1) i).2 (w i))
    ⊗ₜ[ℚ] ((-1 : ℚ) ^ (Nat.choose 10 2) • z)) (congrArg₂ (TensorProduct.tmul ℚ) hx hy)

#print axioms fourSlot_actualPairingTensor_grouped

end

end Mumford.AllPowersPairings
