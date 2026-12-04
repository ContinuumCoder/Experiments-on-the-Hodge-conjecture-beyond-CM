import MumfordUpstream.FourSlotCoefficientCrossing
import MumfordUpstream.FourSlotWordMatching

/-! # Evaluating the crossed tensor using the normalized exterior cube -/

namespace Mumford.AllPowersPairings

open Module OAI.AlgebraicGeometry OAI.AlgebraicGeometry.ComplexMultiplication.CMAbelianVariety.CM
open Mumford.AbelianProducts Mumford.ActualDivisorSquare Mumford.Contractions
open Mumford.BalancedInvariants Mumford.ExteriorInvariants Mumford.GeometricCorrespondences
open Mumford.ExteriorTensor (extendedH1)
open Mumford.MixedKunnethCoefficientCup Mumford.MumfordSquare Mumford.SlotInvariants
open Mumford.ExteriorSquare (CupComparison FactorWord HodgeOne)
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

universe u

variable (K : Type u) [Field K] [Algebra ℚ K]

private abbrev H (X : Variety) (n : ℕ) := K ⊗[ℚ] X.rationalCohomology n

private def coordinateIndex (j : Fin 5) (a : Fin 2) : Fin 2 :=
  Fin.addCases (fun _ : Fin 3 => a) (fun _ : Fin 2 => 0) j

private theorem labelPermutation_standard (σ : SlotPerm (Fin 3) (Fin 2)) (j : Fin 3) :
    labelPermutation σ (j.castAdd 2) = σ j := by
  unfold labelPermutation
  rw [dite_eq_left (show (j.castAdd 2).val < 3 from j.isLt)]
  rfl

/-- The six choices at the sixfold and the four choices at the elliptic
factors specify a genuine tensor of labelled divisors on the source. -/
def normalizedSlotTensor (B E : AbelianVariety)
    (x y : ∀ j : Fin 5, Fin 2 → H K (auxiliaryFactor B E j).variety 1)
    (c : Fin 3 → K) (r : Fin 2 → K) (j : Fin 5) : ScalarH1Pair (K := K) (auxiliaryFactor B E j) :=
  ∑ a : Fin 2 × Fin 2, normalizedSlotCoefficient K c r j a •
    coefficientPair K (x j (coordinateIndex j a.1)) (y j (coordinateIndex j a.2))

theorem normalizedSlotTensor_standard (B E : AbelianVariety)
    (x y : ∀ j : Fin 5, Fin 2 → H K (auxiliaryFactor B E j).variety 1)
    (c : Fin 3 → K) (r : Fin 2 → K) (j : Fin 3) :
    normalizedSlotTensor K B E x y c r (j.castAdd 2) =
      ∑ a : Fin 2 × Fin 2, (c j * omega (standardVector a.1) (standardVector a.2)) •
        coefficientPair K (x (j.castAdd 2) a.1) (y (j.castAdd 2) a.2) := by
  simp only [normalizedSlotTensor,normalizedSlotCoefficient,coordinateIndex,Fin.addCases_left]

theorem normalizedSlotTensor_elliptic (B E : AbelianVariety)
    (x y : ∀ j : Fin 5, Fin 2 → H K (auxiliaryFactor B E j).variety 1)
    (c : Fin 3 → K) (r : Fin 2 → K) (j : Fin 2) :
    normalizedSlotTensor K B E x y c r (j.natAdd 3) =
      r j • coefficientPair K (x (j.natAdd 3) 0) (y (j.natAdd 3) 0) := by
  simp only [normalizedSlotTensor,normalizedSlotCoefficient,coordinateIndex,Fin.addCases_right]
  rw [Finset.sum_eq_single_of_mem (0,0) (Finset.mem_univ _)]
  · rfl
  · intro a _ ha
    simp only [ha, ite_false, zero_smul]

/-- On the normalization words for the chosen Mumford period, the
actual crossed correspondence and square diagonals give the prescribed
word tensor, with its entire nonzero scalar explicitly accounted for. -/
theorem fourSlot_repeatedTensor_of_normalized_words (A B E : AbelianVariety)
    (hA : A.variety.complexDimension = 4)
    (F G : Correspondence (auxiliaryProduct B E).variety A.variety 3 1)
    (F₂ G₂ : Correspondence (halfProduct B E 1).variety (square A) 5 1)
    (hF₂ : FourSlotHalfRealization.{u} A B E hA F F₂) (hG₂ : FourSlotHalfRealization.{u} A B E hA G G₂)
    {J : HodgeOne (halfProduct B E 1)} (C : CupComparison (halfProduct B E 1) J)
    (p : Profile) (b : Basis FactorWord K (extendedH1 K A))
    (x y : ∀ j : Fin 5, Fin 2 → H K (auxiliaryFactor B E j).variety 1)
    (c : Fin 3 → K) (r : Fin 2 → K)
    (s t : K) (hs : s ≠ 0) (ht : t ≠ 0) (hc : ∀ l, c l ≠ 0) (hr : ∀ l, r l ≠ 0)
    (hF : ∀ w : FactorWord, ((F.realizedDegreeFive hA).baseChange K)
      (nativeH1ProductClass K 4 (auxiliaryFactor B E) (fun j => x j (Fin.append w (fun _ : Fin 2 => 0) j))) = s • b w)
    (hG : ∀ w : FactorWord, ((G.realizedDegreeFive hA).baseChange K)
      (nativeH1ProductClass K 4 (auxiliaryFactor B E) (fun j => y j (Fin.append w (fun _ : Fin 2 => 0) j))) = t • b w) :
    let hY : (square A).complexDimension = 8 := by
      change (nativeProduct A.variety A.variety).complexDimension = 8
      rw [nativeProduct_dim, hA]
    ∃ d : K, d ≠ 0 ∧ repeatMiddleTensor K A
      (((TensorProduct.map (F₂.realizedDegreeTen hY) (G₂.realizedDegreeTen hY)).baseChange K)
        (actualPairingTensor K B E 1 (crossingPermutation p) (fun j _ => normalizedSlotTensor K B E x y c r j))) =
      d • fourSlotWordTensor K A b p := by
  dsimp only
  let σ := crossingPermutation p
  let d := fourSlotSourceSign K σ * ((∏ l, c l) * ∏ l, r l) ^ 2 * (s^2 * t^2)
  refine ⟨d, mul_ne_zero (mul_ne_zero (fourSlotSourceSign_ne_zero K σ) (pow_ne_zero _ (mul_ne_zero
      (Finset.prod_ne_zero_iff.mpr fun l _ => hc l) (Finset.prod_ne_zero_iff.mpr fun l _ => hr l))))
      (mul_ne_zero (pow_ne_zero _ hs) (pow_ne_zero _ ht)), ?_⟩
  have hx (z : Fin 10 → Fin 2 × Fin 2) (k : Fin 2) :
      (fun j => x j (coordinateIndex j (fourSlotChoice z j k).1)) =
        fun j => x j (Fin.append (fun l => fourSlotPositiveWords z l k) (fun _ : Fin 2 => 0) j) := by
    funext j
    refine Fin.addCases (m := 3) (n := 2) (fun l => ?_) (fun l => ?_) j
    · simp only [coordinateIndex, Fin.addCases_left, Fin.append_left, fourSlotPositiveWords]
    · simp only [coordinateIndex, Fin.addCases_right, Fin.append_right]
  have hy (z : Fin 10 → Fin 2 × Fin 2) (k : Fin 2) :
      (fun j => y j (coordinateIndex j (fourSlotChoice z j ((labelPermutation σ j).symm k)).2)) =
        fun j => y j (Fin.append (fun l => fourSlotNegativeWords σ z l k) (fun _ : Fin 2 => 0) j) := by
    funext j
    refine Fin.addCases (m := 3) (n := 2) (fun l => ?_) (fun l => ?_) j
    · simp only [coordinateIndex, Fin.addCases_left, Fin.append_left, labelPermutation_standard, fourSlotNegativeWords]
    · simp only [coordinateIndex, Fin.addCases_right, Fin.append_right]
  let cup := coefficientBettiCup K (Betti.Scheme.schemePointSpace A.toOver) 1 1
  let cu (w : FourfoldWord) := cup (b (fun l => w l 0)) (b (fun l => w l 1))
  let v (w w' : FourfoldWord) := cu w ⊗ₜ[K] cu w'
  have hcu (w : FourfoldWord) (a : K) :
      cup (a • b (fun l => w l 0)) (a • b (fun l => w l 1)) = a^2 • cu w := by
    simp only [cup, map_smul, LinearMap.smul_apply, cu, smul_smul, pow_two]
  have heval := fourSlot_repeatedTensor_sum_coefficientPair K A B E hA F G F₂ G₂ hF₂ hG₂ C σ
    (fun j _ => normalizedSlotCoefficient K c r j)
    (fun j _ a => x j (coordinateIndex j a.1)) (fun j _ a => y j (coordinateIndex j a.2))
  change _ = d • _
  refine heval.trans ?_
  dsimp only at *
  simp only [fourSlotChoice] at hx hy
  dsimp only [cup] at hcu
  simp only [hx, hy, hF, hG, hcu, TensorProduct.smul_tmul_smul, smul_smul]
  rw [show (∑ z : Fin 10 → Fin 2 × Fin 2,
      ((∏ i : Fin 10, normalizedSlotCoefficient K c r (pairingIndices 1 i).1 (z i)) * (s ^ 2 * t ^ 2)) •
        v (fourSlotPositiveWords z) (fourSlotNegativeWords σ z)) =
      (s ^ 2 * t ^ 2) • ∑ z : Fin 10 → Fin 2 × Fin 2,
        (∏ i : Fin 10, normalizedSlotCoefficient K c r (pairingIndices 1 i).1 (z i)) •
          v (fourSlotPositiveWords z) (fourSlotNegativeWords σ z) by
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro z _
    rw [smul_smul, mul_comm], fourSlot_normalizedChoice_sum K σ c r v]
  simp only [d, σ, fourSlotWordTensor, cup, v, cu, smul_smul]
  congr 1
  ring

#print axioms fourSlot_repeatedTensor_of_normalized_words

end

end Mumford.AllPowersPairings
