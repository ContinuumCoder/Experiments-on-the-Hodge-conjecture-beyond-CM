import MumfordUpstream.FourSlotHalfGrouping

/-! # The contraction on the three independent binary labels -/

namespace Mumford.AllPowersPairings

open Mumford.BalancedInvariants Mumford.Contractions Mumford.ExteriorInvariants Mumford.SlotInvariants

noncomputable section

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

variable (K : Type*) [Field K]

private abbrev BinaryPair := Fin 2 × Fin 2

private abbrev Choices := Fin 10 → BinaryPair

private abbrev EllipticChoices := Fin 2 → Fin 2 → BinaryPair

/-- The selected coordinate pair on a label and the positive slot. -/
def fourSlotChoice (z : Choices) (j : Fin 5) (k : Fin 2) : BinaryPair :=
  z ((pairingIndices 1).symm (j,k))

/-- The two positive binary words, with the elliptic eigenlines omitted. -/
def fourSlotPositiveWords (z : Choices) : FourfoldWord :=
  fun l k => (fourSlotChoice z (l.castAdd 2) k).1

/-- The two negative binary words, using the inverses of the three
matching permutations to put the entries back in the original slots. -/
def fourSlotNegativeWords (σ : SlotPerm (Fin 3) (Fin 2)) (z : Choices) : FourfoldWord :=
  fun l k => (fourSlotChoice z (l.castAdd 2) ((σ l).symm k)).2

private def binaryWordEquiv (σ : SlotPerm (Fin 3) (Fin 2)) :
    (Fin 3 → Fin 2 → BinaryPair) ≃ FourfoldWord × FourfoldWord where
  toFun z := (fun l k => (z l k).1, fun l k => (z l ((σ l).symm k)).2)
  invFun w := fun l k => (w.1 l k, w.2 l (σ l k))
  left_inv z := by funext l k; simp only [Equiv.symm_apply_apply, Prod.mk.eta]
  right_inv w := by ext l k <;> simp only [Equiv.apply_symm_apply]

private def choiceEquiv (σ : SlotPerm (Fin 3) (Fin 2)) :
    Choices ≃ (FourfoldWord × FourfoldWord) × EllipticChoices :=
  ((Equiv.arrowCongr (pairingIndices 1) (Equiv.refl BinaryPair)).trans (Equiv.curry _ _ _)).trans
    (((Equiv.arrowCongr (@finSumFinEquiv 3 2).symm (Equiv.refl (Fin 2 → BinaryPair))).trans
      (Equiv.sumArrowEquivProdArrow _ _ _)).trans ((binaryWordEquiv σ).prodCongr (Equiv.refl EllipticChoices)))

private theorem choiceEquiv_standard (σ : SlotPerm (Fin 3) (Fin 2)) (z : Choices) (l : Fin 3) (k : Fin 2) :
    fourSlotChoice z (l.castAdd 2) k = ((choiceEquiv σ z).1.1 l k, (choiceEquiv σ z).1.2 l (σ l k)) := by
  change _ = ((fourSlotChoice z (l.castAdd 2) k).1,
    (fourSlotChoice z (l.castAdd 2) ((σ l).symm ((σ l) k))).2)
  rw [Equiv.symm_apply_apply, Prod.mk.eta]

/-- The coefficient of one summand in the tensor expansion of the
chosen polarization divisor. The elliptic summands each contain one pair. -/
def normalizedSlotCoefficient (c : Fin 3 → K) (r : Fin 2 → K) (j : Fin 5) (a : BinaryPair) : K :=
  Fin.addCases (fun l : Fin 3 => c l * omega (standardVector a.1) (standardVector a.2))
    (fun l : Fin 2 => if a = (0,0) then r l else 0) j

private theorem choiceProduct (σ : SlotPerm (Fin 3) (Fin 2)) (c : Fin 3 → K) (r : Fin 2 → K) (z : Choices) :
    (∏ i : Fin 10, normalizedSlotCoefficient K c r (pairingIndices 1 i).1 (z i)) =
      ((∏ l : Fin 3, c l) ^ 2 * pairingMatrix σ (choiceEquiv σ z).1.1 (choiceEquiv σ z).1.2) *
        ∏ l : Fin 2, ∏ k : Fin 2, if (choiceEquiv σ z).2 l k = (0,0) then r l else 0 := by
  have h : (∏ i : Fin 10, normalizedSlotCoefficient K c r (pairingIndices 1 i).1 (z i)) =
      ∏ l : Fin 5, ∏ k : Fin 2, normalizedSlotCoefficient K c r l (fourSlotChoice z l k) := by
    rw [Fintype.prod_equiv (pairingIndices 1) _
      (fun q => normalizedSlotCoefficient K c r q.1 (fourSlotChoice z q.1 q.2))]
    · rw [Fintype.prod_prod_type]
    · intro i
      simp only [fourSlotChoice, Prod.mk.eta, Equiv.symm_apply_apply]
  rw [h, Fin.prod_univ_add (a := 3) (b := 2)]
  congr 1
  · simp only [normalizedSlotCoefficient, Fin.addCases_left, choiceEquiv_standard σ]
    rw [pairingMatrix_eq_labelwisePairing, labelwisePairing]
    simp only [permutationPairing, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Finset.prod_pow]

private theorem ellipticChoiceProduct (r : Fin 2 → K) (z : EllipticChoices) :
    (∏ l : Fin 2, ∏ k : Fin 2, if z l k = (0,0) then r l else 0) =
      if z = (fun _ _ => (0,0)) then (∏ l : Fin 2, r l) ^ 2 else 0 := by
  split
  · rename_i h
    rw [h]
    simp only [ite_true, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.prod_pow]
  · rename_i h
    have he : ∃ l k, z l k ≠ (0,0) := by
      by_contra! hc
      exact h (funext fun l => funext (hc l))
    obtain ⟨l,k,hk⟩ := he
    apply Finset.prod_eq_zero (Finset.mem_univ l)
    apply Finset.prod_eq_zero (Finset.mem_univ k)
    simp only [hk, ite_false]

/-- Once the five local coefficient matrices have been fixed, the
ten independent choices give the four-slot matching matrix. -/
theorem fourSlot_normalizedChoice_sum {V : Type*} [AddCommMonoid V] [Module K V]
    (σ : SlotPerm (Fin 3) (Fin 2)) (c : Fin 3 → K) (r : Fin 2 → K) (v : FourfoldWord → FourfoldWord → V) :
    (∑ z : Choices, (∏ i : Fin 10, normalizedSlotCoefficient K c r (pairingIndices 1 i).1 (z i)) •
      v (fourSlotPositiveWords z) (fourSlotNegativeWords σ z)) =
      ((∏ l, c l) * ∏ l, r l) ^ 2 •
        (∑ x : FourfoldWord, ∑ y : FourfoldWord, pairingMatrix (k := K) σ x y • v x y) := by
  classical
  let e := choiceEquiv σ
  have h (z : Choices) : (e z).1 = (fourSlotPositiveWords z, fourSlotNegativeWords σ z) := rfl
  rw [Fintype.sum_equiv e _ (fun w =>
    (((∏ l : Fin 3, c l) ^ 2 * pairingMatrix σ w.1.1 w.1.2) *
      (if w.2 = (fun _ _ => (0,0)) then (∏ l : Fin 2, r l) ^ 2 else 0)) • v w.1.1 w.1.2)]
  · rw [Fintype.sum_prod_type]
    rw [show (∑ x : FourfoldWord, ∑ y : FourfoldWord, pairingMatrix (k := K) σ x y • v x y) =
      ∑ w : FourfoldWord × FourfoldWord, pairingMatrix (k := K) σ w.1 w.2 • v w.1 w.2 from
        (Fintype.sum_prod_type (fun w : FourfoldWord × FourfoldWord => pairingMatrix (k := K) σ w.1 w.2 • v w.1 w.2)).symm]
    rw [Finset.smul_sum, mul_pow]
    apply Finset.sum_congr rfl
    intro w _
    rw [Finset.sum_eq_single_of_mem (fun _ _ => (0,0)) (Finset.mem_univ _)]
    · simp only [ite_true, smul_smul]
      congr 1
      ring
    · intro u _ hu
      simp only [hu, ite_false, mul_zero, zero_smul]
  · intro z
    rw [choiceProduct, ellipticChoiceProduct]
    rfl

#print axioms fourSlot_normalizedChoice_sum

end

end Mumford.AllPowersPairings
