import MumfordUpstream.PairingCupGrouping
import MumfordUpstream.BranchGysin

/-! # Assigning each of the ten odd factors to its actual half-product slot -/

namespace Mumford.AllPowersPairings

open CategoryTheory OAI.AlgebraicGeometry OAI.AlgebraicTopology
open Products.CupCohomology Products.CupCohomologyAlgebra
open OAI.AlgebraicGeometry.ComplexMultiplication.CMAbelianVariety.CM
open Mumford.AbelianProducts Mumford.GeometricCorrespondences Mumford.SlotInvariants
open Mumford.Betti (pullback)
open Mumford.ExteriorSquare (CupComparison HodgeOne)
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096

/-- The selected negative slot permutation at a sixfold label, with the
identity matching on the two elliptic factors. -/
def labelPermutation (σ : SlotPerm (Fin 3) (Fin 2)) (j : Fin 5) : Equiv.Perm (Fin 2) :=
  if h : (j : ℕ) < 3 then σ ⟨j, h⟩ else 1

private theorem labelPermutation_apply (σ : SlotPerm (Fin 3) (Fin 2)) (j : Fin 5) (k : Fin 2) :
    labelPermutation σ j k = secondIndex σ j k := by
  unfold labelPermutation secondIndex
  split <;> rfl

private def labelAndSlotPermutation (σ : SlotPerm (Fin 3) (Fin 2)) :
    Equiv.Perm (Fin 5 × Fin 2) where
  toFun q := (q.1, labelPermutation σ q.1 q.2)
  invFun q := (q.1, (labelPermutation σ q.1).symm q.2)
  left_inv q := by simp
  right_inv q := by simp

private def inSlotOrder : Fin 10 ≃ Fin 5 × Fin 2 :=
  (finProdFinEquiv : (Fin 2 × Fin 5) ≃ Fin (2 * 5)).symm.trans (Equiv.prodComm _ _)

private theorem inSlotOrder_left (j : Fin 5) : inSlotOrder (Fin.castAdd 5 j) = (j, 0) := by
  apply inSlotOrder.symm.injective
  rw [inSlotOrder.symm_apply_apply]
  apply Fin.ext
  rfl

private theorem inSlotOrder_right (j : Fin 5) : inSlotOrder (Fin.natAdd 5 j) = (j, 1) := by
  apply inSlotOrder.symm.injective
  rw [inSlotOrder.symm_apply_apply]
  apply Fin.ext
  change 5 + j.val = j.val + 5
  omega

/-- Regroup the selected ten factors by their actual half-product slots.
The inverse of the label matching accounts for the order of the paired inputs. -/
def halfGroupingPermutation (σ : SlotPerm (Fin 3) (Fin 2)) : Equiv.Perm (Fin 10) :=
  (inSlotOrder.trans (labelAndSlotPermutation σ).symm).trans (pairingIndices 1).symm

theorem halfGroupingPermutation_left (σ : SlotPerm (Fin 3) (Fin 2)) (j : Fin 5) :
    pairingIndices 1 (halfGroupingPermutation σ (Fin.castAdd 5 j)) =
      (j, (labelPermutation σ j).symm 0) := by
  simp only [halfGroupingPermutation, Equiv.trans_apply, Equiv.apply_symm_apply, inSlotOrder_left]
  rfl

theorem halfGroupingPermutation_right (σ : SlotPerm (Fin 3) (Fin 2)) (j : Fin 5) :
    pairingIndices 1 (halfGroupingPermutation σ (Fin.natAdd 5 j)) =
      (j, (labelPermutation σ j).symm 1) := by
  simp only [halfGroupingPermutation, Equiv.trans_apply, Equiv.apply_symm_apply, inSlotOrder_right]
  rfl

theorem secondIndex_labelPermutation_symm (σ : SlotPerm (Fin 3) (Fin 2)) (j : Fin 5) (k : Fin 2) :
    secondIndex σ j ((labelPermutation σ j).symm k) = k := by
  rw [← labelPermutation_apply, Equiv.apply_symm_apply]

/-- The genuine cup of the five selected factors of one normalized-cube slot. -/
def auxiliarySlotCup (B E : AbelianVariety)
    (u : ∀ j, (auxiliaryFactor B E j).variety.rationalCohomology 1) :
    (auxiliaryProduct B E).variety.rationalCohomology 5 :=
  orderedDegreeOneCup (auxiliaryProduct B E).variety 5 fun j => pullback (factorProjection 4 (auxiliaryFactor B E) j) 1 (u j)

set_option maxHeartbeats 1200000 in
/-- The five-factor cup used in the geometric support calculation is the
same ordered cup as the slot in the fourfold pairing calculation. -/
theorem auxiliarySlotCup_eq_fiveFactorCup (B E : AbelianVariety)
    (u : ∀ j, (auxiliaryFactor B E j).variety.rationalCohomology 1) :
    auxiliarySlotCup B E u =
      Mumford.Betti.fiveFactorCup (fun j => (auxiliaryFactor B E j).variety)
        (factorProjection 4 (auxiliaryFactor B E)) u := by
  let A := (auxiliaryProduct B E).variety
  let v (j : Fin 5) : A.rationalCohomology 1 := pullback (factorProjection 4 (auxiliaryFactor B E) j) 1 (u j)
  let T := TopCat.of A.analyticSpace
  have h : singularCohomologyCup T 0 1 (Cycles.Functoriality.UnitCap.cohomologyUnit A) (v 0) = v 0 :=
    cohomologyCupUnit_cup (TopCat.toSSet.obj T) (v 0)
  let finish (a : A.rationalCohomology 1) : A.rationalCohomology 5 :=
    singularCohomologyCup T 4 1
      (singularCohomologyCup T 3 1 (singularCohomologyCup T 2 1
        (singularCohomologyCup T 1 1 a (v 1)) (v 2)) (v 3)) (v 4)
  change finish (singularCohomologyCup T 0 1 (Cycles.Functoriality.UnitCap.cohomologyUnit A) (v 0)) = finish (v 0)
  exact congrArg finish h

private theorem pullback_comp {X Y Z : Variety} (f : X.toOver ⟶ Y.toOver) (g : Y.toOver ⟶ Z.toOver)
    (n : ℕ) : pullback (f ≫ g) n = (pullback f n).comp (pullback g n) := by
  have h := (Betti.Scheme.schemeBettiFunctor (ModuleCat.of ℚ ℚ) n).map_comp g.op f.op
  exact congrArg ModuleCat.Hom.hom h

/-- On the actual half-product, the ten crossed odd factors are the
external product of the two genuine five-cups, with the precise
orientation induced by grouping them by slot. -/
theorem fourSlot_orderedHalfCup (B E : AbelianVariety) {H : HodgeOne (halfProduct B E 1)}
    (C : CupComparison (halfProduct B E 1) H)
    (σ : SlotPerm (Fin 3) (Fin 2))
    (u : ∀ j : Fin 5, Fin 2 → (auxiliaryFactor B E j).variety.rationalCohomology 1) :
    let S := (auxiliaryProduct B E).variety
    let V (i : Fin 10) : (halfProduct B E 1).variety.rationalCohomology 1 :=
      let j := (pairingIndices 1 i).1
      let k := (pairingIndices 1 i).2
      pullback (halfLabelProjection B E 1 j (secondIndex σ j k)) 1 (u j k)
    orderedDegreeOneCup (halfProduct B E 1).variety 10 V =
      (halfGroupingPermutation σ).sign⁻¹ • nativeExternalCup S S 5 5
        (auxiliarySlotCup B E (fun j => u j ((labelPermutation σ j).symm 0)) ⊗ₜ[ℚ]
          auxiliarySlotCup B E (fun j => u j ((labelPermutation σ j).symm 1))) := by
  dsimp only
  let S := (auxiliaryProduct B E).variety
  let V (i : Fin 10) : (halfProduct B E 1).variety.rationalCohomology 1 :=
    let j := (pairingIndices 1 i).1
    let k := (pairingIndices 1 i).2
    pullback (halfLabelProjection B E 1 j (secondIndex σ j k)) 1 (u j k)
  let π := halfGroupingPermutation σ
  let g (k : Fin 2) (j : Fin 5) : S.rationalCohomology 1 :=
    pullback (factorProjection 4 (auxiliaryFactor B E) j) 1 (u j ((labelPermutation σ j).symm k))
  have hπ (i : Fin 10) : pairingIndices 1 (π i) = (labelAndSlotPermutation σ).symm (inSlotOrder i) := by
    simp [π, halfGroupingPermutation]
  let evaluate (q : Fin 5 × Fin 2) : (halfProduct B E 1).variety.rationalCohomology 1 :=
    pullback (halfLabelProjection B E 1 q.1 (secondIndex σ q.1 q.2)) 1 (u q.1 q.2)
  have hEval (i : Fin 10) : (V ∘ π) i = evaluate ((labelAndSlotPermutation σ).symm (inSlotOrder i)) :=
    congrArg evaluate (hπ i)
  have hslot (j : Fin 5) (k : Fin 2) : secondIndex σ j ((labelPermutation σ j).symm k) = k := by
    rw [← labelPermutation_apply, Equiv.apply_symm_apply]
  have h : V ∘ π =
      Fin.append (fun j => pullback (nativeProductFst S S) 1 (g 0 j))
        (fun j => pullback (nativeProductSnd S S) 1 (g 1 j)) := by
    funext i
    refine Fin.addCases (m := 5) (n := 5) (fun j => ?_) (fun j => ?_) i
    · rw [hEval, inSlotOrder_left, Fin.append_left]
      change pullback (halfLabelProjection B E 1 j (secondIndex σ j ((labelPermutation σ j).symm 0))) 1 _ = _
      rw [hslot]
      change pullback (nativeProductFst S S ≫ factorProjection 4 (auxiliaryFactor B E) j) 1 _ = _
      rw [pullback_comp]
      rfl
    · rw [hEval, inSlotOrder_right, Fin.append_right]
      change pullback (halfLabelProjection B E 1 j (secondIndex σ j ((labelPermutation σ j).symm 1))) 1 _ = _
      rw [hslot]
      change pullback ((nativeProductSnd S S ≫ 𝟙 S.toOver) ≫ factorProjection 4 (auxiliaryFactor B E) j) 1 _ = _
      rw [Category.comp_id, pullback_comp]
      rfl
  have hPerm := orderedDegreeOneCup_permutation (halfProduct B E 1) C 10 V π
  rw [h] at hPerm
  have hGroup := nativeExternalCup_orderedDegreeOneCup S S 5 5 (g 0) (g 1)
  change orderedDegreeOneCup (nativeProduct S S) 10 _ = _ at hPerm
  have he := hGroup.symm.trans hPerm
  exact (inv_smul_smul π.sign (orderedDegreeOneCup (halfProduct B E 1).variety 10 V)).symm.trans
    (congrArg (π.sign⁻¹ • ·) he.symm)

#print axioms auxiliarySlotCup_eq_fiveFactorCup
#print axioms fourSlot_orderedHalfCup

end

end Mumford.AllPowersPairings
