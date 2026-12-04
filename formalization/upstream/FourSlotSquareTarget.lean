import Mumford.FourSlotCrossing
import MumfordUpstream.MumfordSquareProjectorCup
import MumfordUpstream.NativeGradedProductKernels

/-! # The actual square receives the four-slot matching by a diagonal pullback -/

namespace Mumford.MumfordSquare

open CategoryTheory CartesianMonoidalCategory Module
open OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.ComplexMultiplication.CMAbelianVariety.CM
open Mumford.ActualDivisorSquare Mumford.BalancedInvariants Mumford.Contractions
open Mumford.ExteriorInvariants Mumford.ExteriorTensor Mumford.GeometricCorrespondences
open Mumford.ExteriorSquare (HodgeOne CupComparison FactorWord)
open Mumford.Betti (pointsMap pullback_externalCup_distributes)
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable (K : Type*) [Field K] [Algebra ℚ K]

private abbrev squareTensor (A : AbelianVariety) :=
  (square A).rationalCohomology 2 ⊗[ℚ] (square A).rationalCohomology 2

/-- The honest scheme diagonal sending one weight-one slot to two copies. -/
def repeatedPair (A : AbelianVariety) : A.toOver ⟶ (square A).toOver :=
  lift (𝟙 A.toOver) (𝟙 A.toOver)

/-- Independently apply the diagonal on the two factors of the square. -/
def repeatedFourSlots (A : AbelianVariety) :
    (square A).toOver ⟶ (nativeProduct (square A) (square A)).toOver :=
  lift (nativeProductFst A.variety A.variety ≫ repeatedPair A)
    (nativeProductSnd A.variety A.variety ≫ repeatedPair A)

/-- The middle degree-four tensor obtained by repeating each pair of
slots in the actual product. -/
def repeatMiddleTensor (A : AbelianVariety) :
    (K ⊗[ℚ] squareTensor A) →ₗ[K]
      ((K ⊗[ℚ] A.variety.rationalCohomology 2) ⊗[K] (K ⊗[ℚ] A.variety.rationalCohomology 2)) :=
  (TensorProduct.AlgebraTensorModule.distribBaseChange ℚ K
    (A.variety.rationalCohomology 2) (A.variety.rationalCohomology 2)).toLinearMap.comp
    ((TensorProduct.map (evenPullback (repeatedPair A) 1) (evenPullback (repeatedPair A) 1)).baseChange K)

/-- The genuine diagonal pullback of the middle class commutes with the
actual degree-two Künneth product. -/
theorem repeatedFourSlots_pullback (A : AbelianVariety)
    (z : K ⊗[ℚ] squareTensor A) :
    ((evenPullback (repeatedFourSlots A) 2).baseChange K)
        (((nativeExternalCup (square A) (square A) 2 2).baseChange K) z) =
      squareExternal22OverField K A (repeatMiddleTensor K A z) := by
  have h : (evenPullback (repeatedFourSlots A) 2).comp (nativeExternalCup (square A) (square A) 2 2) =
      (nativeExternalCup A.variety A.variety 2 2).comp
        (TensorProduct.map (evenPullback (repeatedPair A) 1) (evenPullback (repeatedPair A) 1)) := by
    apply TensorProduct.ext'
    intro x y
    simp only [LinearMap.comp_apply]
    exact pullback_externalCup_distributes (nativeProductFst A.variety A.variety)
      (nativeProductSnd A.variety A.variety) (nativeProductFst (square A) (square A))
      (nativeProductSnd (square A) (square A)) (repeatedPair A) (repeatedPair A) (repeatedFourSlots A)
      (CartesianMonoidalCategory.lift_fst _ _) (CartesianMonoidalCategory.lift_snd _ _) 2 2 x y
  have he := congrArg (LinearMap.baseChange K) h
  simp only [LinearMap.baseChange_comp] at he
  rw [show nativeExternalCup A.variety A.variety 2 2 = nativeSquareExternal22 A by
    rw [nativeSquareExternal22_eq_projectionCup]] at he
  simp only [squareExternal22OverField, repeatMiddleTensor, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply]
  exact DFunLike.congr_fun he z

/-- The sum of the paired word coefficients, taking the true degree-two
cup in each of the two copies of the original fourfold. -/
def fourSlotWordTensor (A : AbelianVariety) (b : Basis FactorWord K (extendedH1 K A)) (p : Profile) :
    ((K ⊗[ℚ] A.variety.rationalCohomology 2) ⊗[K] (K ⊗[ℚ] A.variety.rationalCohomology 2)) :=
  let cu (x : FourfoldWord) := MixedKunnethCoefficientCup.coefficientBettiCup K
    (Betti.Scheme.schemePointSpace A.toOver) 1 1 (b fun l => x l 0) (b fun l => x l 1)
  ∑ x : FourfoldWord, ∑ y : FourfoldWord, pairingMatrix (k := K) (crossingPermutation p) x y • (cu x ⊗ₜ[K] cu y)

/-- The crossed operator class in Example 4.1 is exactly the external
cup of the two-word cup tensor, including the factor order and signs. -/
theorem squareOperatorComparison_crossed (A : AbelianVariety)
    {H : HodgeOne A} (C : CupComparison A H) {ι : Type*} [LinearOrder ι]
    (b₀ : Basis ι ℚ (A.variety.rationalCohomology 1)) (b : Basis FactorWord K (extendedH1 K A))
    (p : Profile) :
    squareOperatorComparison K A C b₀ b (Contractions.extendCoefficients (crossedEndomorphism p)) =
      squareExternal22OverField K A (fourSlotWordTensor K A b p) := by
  let : CharZero K := charZero_of_injective_ringHom (algebraMap ℚ K).injective
  simp only [squareOperatorComparison, LinearMap.comp_apply, LinearMap.mulLeft_apply,
    MixedDivisorSquare.exteriorPairOfMatrix_basis_expansion, fourSlotWordTensor,
    map_sum, map_smul, TensorProduct.map_tmul, LinearEquiv.coe_coe]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  have hc (a : FourfoldWord) :
      abelianScalarExterior C 2 b₀ (exteriorPower.ιMulti K 2 (fun j => b fun l => a l j)) =
        MixedKunnethCoefficientCup.coefficientBettiCup K
          (Betti.Scheme.schemePointSpace A.toOver) 1 1 (b fun l => a l 0) (b fun l => a l 1) := by
    rw [coefficientBettiCup_eq_wedge C b₀]
    congr 1
  rw [hc, hc, reindexExteriorLinear_apply, lower_crossedEndomorphism]

#print axioms repeatedFourSlots_pullback
#print axioms squareOperatorComparison_crossed

end

end Mumford.MumfordSquare
