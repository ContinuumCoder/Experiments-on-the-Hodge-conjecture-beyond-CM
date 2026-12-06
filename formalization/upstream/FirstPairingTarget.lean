import Mumford.FirstPairingExpansion
import MumfordUpstream.AbelianPowerHodge
import MumfordUpstream.AbelianPowerBasisPullback
import MumfordUpstream.TwofoldTensorCup
import MumfordUpstream.CubicFirstPairingAction

/-! # Betti realization of the target two-slot word matrix -/

namespace Mumford.AbelianPowerHodge

open CategoryTheory CartesianMonoidalCategory Module
open OAI.AlgebraicGeometry OAI.AlgebraicTopology Products.CupCohomology
open OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Intrinsic.Maps.IntrinsicLinearMaps
open Mumford.AbelianProducts Mumford.GeometricCorrespondences Mumford.Betti
open Mumford.BalancedInvariants Mumford.ExteriorSquare Mumford.ExteriorTensor
open Mumford.ExternalCupKoszul Mumford.MixedKunnethCoefficientCup Mumford.PowerTensorCoordinates
open Mumford.TensorHodgeReduction
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false

private abbrev H1 (A : AbelianVariety) := A.variety.rationalCohomology 1

variable {K : Type*} [Field K] [Algebra ℚ K]

/-- The actual morphism from an abelian power to its two selected slots. -/
def firstPairingSlotMap (A : AbelianVariety) (r : ℕ) (i : SlotFactors (Fin (r + 1)) 1) :
    (abelianPower A r).toOver ⟶ (nativeProduct A.variety A.variety).toOver :=
  lift (factorProjection r (fun _ => A) (i 0)) (factorProjection r (fun _ => A) (i 1))

private abbrev tensorBaseChange (A : AbelianVariety) :=
  TensorProduct.AlgebraTensorModule.distribBaseChange ℚ K (H1 A) (H1 A)

/-- The word matrix as a middle tensor in the two actual first Betti groups. -/
def firstPairingWordTensor (A : AbelianVariety)
    (b : Basis PowerTensorCoordinates.FactorWord K (K ⊗[ℚ] H1 A))
    (M : BalancedForm K 1) : K ⊗[ℚ] (H1 A ⊗[ℚ] H1 A) :=
  (tensorBaseChange (K := K) A).symm
    (∑ x : BalancedWord 1, ∑ y : BalancedWord 1, M x y •
      (b (fun l => x l 0) ⊗ₜ[K] b (fun l => y l 0)))

private theorem firstPairingSlotMap_pullback_tmul (A : AbelianVariety) (r : ℕ)
    (i : SlotFactors (Fin (r + 1)) 1) (x y : K ⊗[ℚ] H1 A) :
    ((evenPullback (firstPairingSlotMap A r i) 1).baseChange K)
        (((nativeExternalCup A.variety A.variety 1 1).baseChange K)
          ((tensorBaseChange (K := K) A).symm (x ⊗ₜ[K] y))) =
      coefficientBettiCup K (OAI.AlgebraicGeometry.Betti.Scheme.schemePointSpace (abelianPower A r).toOver) 1 1
        (((ComplexMultiplication.CMAbelianVariety.CM.AbelianVariety.h1Pullback
          (factorProjection r (fun _ => A) (i 0))).baseChange K) x)
        (((ComplexMultiplication.CMAbelianVariety.CM.AbelianVariety.h1Pullback
          (factorProjection r (fun _ => A) (i 1))).baseChange K) y) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, LinearMap.add_apply, hx, hy]
  | tmul a x =>
    induction y using TensorProduct.inductionOn with
    | add y z hy hz => simp only [TensorProduct.tmul_add, map_add, hy, hz]
    | tmul b y =>
      simp only [TensorProduct.AlgebraTensorModule.distribBaseChange_symm_tmul,
        LinearMap.baseChange_tmul, coefficientBettiCup_tmul]
      have hf : firstPairingSlotMap A r i ≫ nativeProductFst A.variety A.variety =
          factorProjection r (fun _ => A) (i 0) := CartesianMonoidalCategory.lift_fst _ _
      have hg : firstPairingSlotMap A r i ≫ nativeProductSnd A.variety A.variety =
          factorProjection r (fun _ => A) (i 1) := CartesianMonoidalCategory.lift_snd _ _
      have h := externalCup_pullback (pointsMap (nativeProductFst A.variety A.variety))
        (pointsMap (nativeProductSnd A.variety A.variety)) (pointsMap (firstPairingSlotMap A r i)) 1 1 (x ⊗ₜ[ℚ] y)
      rw [← Functor.map_comp, ← Functor.map_comp, hf, hg, externalCup_tmul] at h
      exact congrArg (fun z => (a * b) ⊗ₜ[ℚ] z) h

/-- Returning a single balanced degree-two matrix to Betti cohomology
is actual pullback of its ordered middle class along the two slot projections. -/
theorem returnToBetti_firstPairing (A : AbelianVariety) (r : ℕ)
    {J : HodgeOne (abelianPower A r)} (C : CupComparison (abelianPower A r) J)
    {ι : Type*} [LinearOrder ι] (b₀ : Basis ι ℚ (H1 (abelianPower A r)))
    (b : Basis PowerTensorCoordinates.FactorWord K (K ⊗[ℚ] H1 A)) (i : SlotFactors (Fin (r + 1)) 1)
    (M : BalancedForm K 1) :
    returnToBetti C 1 r b₀ (powerH1Basis A r b) (Pi.single i M) =
      ((evenPullback (firstPairingSlotMap A r i) 1).baseChange K)
        (((nativeExternalCup A.variety A.variety 1 1).baseChange K) (firstPairingWordTensor A b M)) := by
  classical
  rw [returnToBetti, LinearMap.comp_apply, LinearEquiv.coe_coe, balancedCoordinates_one_single]
  simp only [firstPairingWordTensor, map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  rw [toCohomology_two_tprod, powerH1Basis_eq_factorPullback, powerH1Basis_eq_factorPullback,
    firstPairingSlotMap_pullback_tmul]

#print axioms returnToBetti_firstPairing

end

end Mumford.AbelianPowerHodge
