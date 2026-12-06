import MumfordUpstream.FourSlotCoefficientGrouping

/-! # The crossed geometric evaluation on independent coefficient vectors -/

namespace Mumford.AllPowersPairings

open OAI.AlgebraicGeometry OAI.AlgebraicGeometry.ComplexMultiplication.CMAbelianVariety.CM
open Mumford.AbelianProducts Mumford.GeometricCorrespondences Mumford.MumfordSquare Mumford.SlotInvariants
open Mumford.Betti (pullback)
open Mumford.MixedKunnethCoefficientCup
open Mumford.ExteriorSquare (CupComparison HodgeOne)
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

universe u

variable (K : Type u) [Field K] [Algebra ℚ K]

private abbrev H (X : Variety) (n : ℕ) := K ⊗[ℚ] X.rationalCohomology n

/-- The Koszul sign for the two half-products, converted to the
coefficient field. It depends on the matching and not on the Betti vectors. -/
def fourSlotSourceSign (σ : SlotPerm (Fin 3) (Fin 2)) : K :=
  (-1 : K) ^ (Nat.choose 10 2) *
    ((↑((halfGroupingPermutation ordinaryOrder).sign⁻¹) : ℤ) : K) *
    ((↑((halfGroupingPermutation σ).sign⁻¹) : ℤ) : K)

theorem fourSlotSourceSign_ne_zero (σ : SlotPerm (Fin 3) (Fin 2)) : fourSlotSourceSign K σ ≠ 0 := by
  let : CharZero K := charZero_of_injective_ringHom (algebraMap ℚ K).injective
  unfold fourSlotSourceSign
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    (Int.cast_ne_zero.mpr (Units.ne_zero _))) (Int.cast_ne_zero.mpr (Units.ne_zero _))

private theorem ordinary_secondIndex (j : Fin 5) (k : Fin 2) :
    secondIndex ordinaryOrder j k = k := by
  unfold ordinaryOrder secondIndex
  split <;> rfl

private theorem ordinary_labelPermutation (j : Fin 5) :
    labelPermutation ordinaryOrder j = 1 := by
  unfold labelPermutation ordinaryOrder
  split <;> rfl

private theorem sourceSign_smul {V : Type*} [AddCommGroup V] [Module ℚ V]
    (a b : K) (v : K ⊗[ℚ] V) :
    (-1 : ℚ) ^ Nat.choose 10 2 • (b * a) • v = ((-1 : K) ^ Nat.choose 10 2 * (a * b)) • v := by
  have h (q : ℚ) (z : K ⊗[ℚ] V) : q • z = (algebraMap ℚ K q) • z := by
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => simp only [smul_add, hx, hy]
    | tmul s u =>
      change (q • s) ⊗ₜ[ℚ] u = ((algebraMap ℚ K q) * s) ⊗ₜ[ℚ] u
      rw [Algebra.smul_def]
  rw [h, map_pow, map_neg, map_one, smul_smul, mul_comm b a]

/-- The actual ordered product on four copies of the auxiliary product,
restricted to decomposable pairs of coefficient-valued Betti vectors. -/
theorem actualPairingTensor_coefficientPair (B E : AbelianVariety) {J : HodgeOne (halfProduct B E 1)}
    (C : CupComparison (halfProduct B E 1) J) (σ : SlotPerm (Fin 3) (Fin 2))
    (x y : ∀ j : Fin 5, Fin 2 → H K (auxiliaryFactor B E j).variety 1) :
    let S := (auxiliaryProduct B E).variety
    let U (k : Fin 2) := nativeH1ProductClass K 4 (auxiliaryFactor B E) (fun j => x j k)
    let V (k : Fin 2) := nativeH1ProductClass K 4 (auxiliaryFactor B E)
      (fun j => y j ((labelPermutation σ j).symm k))
    actualPairingTensor K B E 1 σ (fun j k => coefficientPair K (x j k) (y j k)) =
      fourSlotSourceSign K σ • coefficientPair K
        (coefficientNativeExternalCup K S S 5 5 (U 0) (U 1))
        (coefficientNativeExternalCup K S S 5 5 (V 0) (V 1)) := by
  dsimp only
  let X := (halfProduct B E 1).variety
  let j (i : Fin 10) := (pairingIndices 1 i).1
  let k (i : Fin 10) := (pairingIndices 1 i).2
  let u (i : Fin 10) : H K X 1 :=
    (pullback (halfLabelProjection B E 1 (j i) (k i)) 1).baseChange K (x (j i) (k i))
  let v (i : Fin 10) : H K X 1 :=
    (pullback (halfLabelProjection B E 1 (j i) (secondIndex σ (j i) (k i))) 1).baseChange K (y (j i) (k i))
  have hSource : actualPairingTensor K B E 1 σ (fun j k => coefficientPair K (x j k) (y j k)) =
      orderedMixedTensor K X X 10 (fun i => coefficientPair K (u i) (v i)) := by
    unfold actualPairingTensor
    congr 1
    funext i
    exact coefficientPair_map K _ _ (x (j i) (k i)) (y (j i) (k i))
  have h₁ := fourSlot_coefficientOrderedHalfCup K B E C ordinaryOrder x
  have h₂ := fourSlot_coefficientOrderedHalfCup K B E C σ y
  dsimp only at h₁ h₂
  simp only [ordinary_secondIndex, ordinary_labelPermutation, Equiv.Perm.one_symm,
    Equiv.Perm.one_apply] at h₁
  rw [hSource, orderedMixedTensor_coefficientPair, show coefficientOrderedSlotCup K X 10 u = _ from h₁,
    show coefficientOrderedSlotCup K X 10 v = _ from h₂]
  simp only [Units.smul_def, ← Int.cast_smul_eq_zsmul K, coefficientPair_smul_left, coefficientPair_smul_right,
    smul_smul, fourSlotSourceSign, mul_assoc]
  exact sourceSign_smul K _ _ _

/-- An actual crossed tensor composed with two halves and the two square
diagonals is evaluated by the four ordered coefficient-valued Betti words. -/
theorem fourSlot_repeatedTensor_coefficientPair (A B E : AbelianVariety)
    (hA : A.variety.complexDimension = 4)
    (F G : Correspondence (auxiliaryProduct B E).variety A.variety 3 1)
    (F₂ G₂ : Correspondence (halfProduct B E 1).variety (square A) 5 1)
    (hF₂ : FourSlotHalfRealization.{u} A B E hA F F₂) (hG₂ : FourSlotHalfRealization.{u} A B E hA G G₂)
    {J : HodgeOne (halfProduct B E 1)} (C : CupComparison (halfProduct B E 1) J)
    (σ : SlotPerm (Fin 3) (Fin 2))
    (x y : ∀ j : Fin 5, Fin 2 → H K (auxiliaryFactor B E j).variety 1) :
    let hY : (square A).complexDimension = 8 := by
      change (nativeProduct A.variety A.variety).complexDimension = 8
      rw [nativeProduct_dim, hA]
    let P (k : Fin 2) := ((F.realizedDegreeFive hA).baseChange K)
      (nativeH1ProductClass K 4 (auxiliaryFactor B E) (fun j => x j k))
    let Q (k : Fin 2) := ((G.realizedDegreeFive hA).baseChange K)
      (nativeH1ProductClass K 4 (auxiliaryFactor B E) (fun j => y j ((labelPermutation σ j).symm k)))
    let cup := coefficientBettiCup K (Betti.Scheme.schemePointSpace A.toOver) 1 1
    repeatMiddleTensor K A
      (((TensorProduct.map (F₂.realizedDegreeTen hY) (G₂.realizedDegreeTen hY)).baseChange K)
        (actualPairingTensor K B E 1 σ (fun j k => coefficientPair K (x j k) (y j k)))) =
      fourSlotSourceSign K σ • (cup (P 0) (P 1) ⊗ₜ[K] cup (Q 0) (Q 1)) := by
  dsimp only
  rw [actualPairingTensor_coefficientPair K B E C σ x y, map_smul, map_smul, coefficientPair_map]
  unfold repeatMiddleTensor
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [coefficientPair_map K (X := square A) (Y := square A) (X' := A.variety) (Y' := A.variety),
    coefficientPair_unpack K (X := A.variety) (Y := A.variety)]
  rw [← nativeExternalCup_coefficientPair, ← nativeExternalCup_coefficientPair,
    fourSlot_halfAction_is_coefficient_cup K A B E hA F F₂ hF₂,
    fourSlot_halfAction_is_coefficient_cup K A B E hA G G₂ hG₂]

/-- Extend the geometric crossed evaluation to the independent finite
inverse-trace expansions of the ten half-product inputs. -/
theorem fourSlot_repeatedTensor_sum_coefficientPair (A B E : AbelianVariety)
    (hA : A.variety.complexDimension = 4)
    (F G : Correspondence (auxiliaryProduct B E).variety A.variety 3 1)
    (F₂ G₂ : Correspondence (halfProduct B E 1).variety (square A) 5 1)
    (hF₂ : FourSlotHalfRealization.{u} A B E hA F F₂) (hG₂ : FourSlotHalfRealization.{u} A B E hA G G₂)
    {J : HodgeOne (halfProduct B E 1)} (C : CupComparison (halfProduct B E 1) J)
    (σ : SlotPerm (Fin 3) (Fin 2)) {ι : Type*} [Fintype ι]
    (c : Fin 5 → Fin 2 → ι → K)
    (x y : ∀ j : Fin 5, Fin 2 → ι → H K (auxiliaryFactor B E j).variety 1) :
    let hY : (square A).complexDimension = 8 := by
      change (nativeProduct A.variety A.variety).complexDimension = 8
      rw [nativeProduct_dim, hA]
    let pick (z : Fin 10 → ι) (j : Fin 5) (k : Fin 2) := z ((pairingIndices 1).symm (j, k))
    let P (z : Fin 10 → ι) (k : Fin 2) := ((F.realizedDegreeFive hA).baseChange K)
      (nativeH1ProductClass K 4 (auxiliaryFactor B E) (fun j => x j k (pick z j k)))
    let Q (z : Fin 10 → ι) (k : Fin 2) := ((G.realizedDegreeFive hA).baseChange K)
      (nativeH1ProductClass K 4 (auxiliaryFactor B E) (fun j =>
        let l := (labelPermutation σ j).symm k
        y j l (pick z j l)))
    let cup := coefficientBettiCup K (Betti.Scheme.schemePointSpace A.toOver) 1 1
    repeatMiddleTensor K A
      (((TensorProduct.map (F₂.realizedDegreeTen hY) (G₂.realizedDegreeTen hY)).baseChange K)
        (actualPairingTensor K B E 1 σ (fun j k => ∑ a, c j k a • coefficientPair K (x j k a) (y j k a)))) =
      fourSlotSourceSign K σ • ∑ z : Fin 10 → ι,
        (∏ i : Fin 10, c (pairingIndices 1 i).1 (pairingIndices 1 i).2 (z i)) •
          (cup (P z 0) (P z 1) ⊗ₜ[K] cup (Q z 0) (Q z 1)) := by
  dsimp only
  let T := (halfProduct B E 1).variety
  let O := orderedMixedTensorMultilinear K T T 10
  let j (i : Fin 10) := (pairingIndices 1 i).1
  let k (i : Fin 10) := (pairingIndices 1 i).2
  let a (i : Fin 10) (b : ι) := selectedPairTensorPullback K B E 1 σ (j i) (k i)
    (coefficientPair K (x (j i) (k i) b) (y (j i) (k i) b))
  let pick (z : Fin 10 → ι) (j : Fin 5) (k : Fin 2) := z ((pairingIndices 1).symm (j, k))
  have hExpand : actualPairingTensor K B E 1 σ (fun j k => ∑ b, c j k b • coefficientPair K (x j k b) (y j k b)) =
      O (fun i => ∑ b, c (j i) (k i) b • a i b) := by
    unfold actualPairingTensor
    rw [← orderedMixedTensorMultilinear_apply]
    congr 1
    funext i
    simp only [map_sum, map_smul, a, j, k]
  rw [hExpand, O.map_sum, Finset.smul_sum]
  simp only [O.map_smul_univ, RingHom.id_apply, map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro z _
  rw [show O (fun i => a i (z i)) = actualPairingTensor K B E 1 σ
      (fun j k => coefficientPair K (x j k (pick z j k)) (y j k (pick z j k))) by
    rw [orderedMixedTensorMultilinear_apply, actualPairingTensor]
    congr 1
    funext i
    have hi : pick z (j i) (k i) = z i := by
      change z ((pairingIndices 1).symm (((pairingIndices 1) i).1, ((pairingIndices 1) i).2)) = z i
      rw [Prod.mk.eta, Equiv.symm_apply_apply]
    change a i (z i) = a i (pick z (j i) (k i))
    rw [hi],
    fourSlot_repeatedTensor_coefficientPair K A B E hA F G F₂ G₂ hF₂ hG₂ C]
  rw [smul_comm]

#print axioms fourSlotSourceSign_ne_zero
#print axioms actualPairingTensor_coefficientPair
#print axioms fourSlot_repeatedTensor_coefficientPair
#print axioms fourSlot_repeatedTensor_sum_coefficientPair

end

end Mumford.AllPowersPairings
