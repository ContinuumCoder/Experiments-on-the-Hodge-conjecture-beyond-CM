import MumfordUpstream.FirstPairingTarget

/-! # The crossed correspondence on the actual Mumford square -/

namespace Mumford.AbelianPowerHodge

open CategoryTheory CartesianMonoidalCategory Module
open OAI.AlgebraicGeometry OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.Functor
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open Mumford.AbelianProducts Mumford.GeometricCorrespondences
open Mumford.ExteriorSquare Mumford.PowerTensorCoordinates
open Mumford.AllPowersPairings Mumford.PairingCycleConstruction Mumford.PairingEndomorphismTwists
open Mumford.SlotInvariants Mumford.BalancedInvariants
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

private abbrev H1 (A : AbelianVariety) := A.variety.rationalCohomology 1

private theorem firstPairingSquareSlot_id (A : AbelianVariety) :
    firstPairingSlotMap A 1 id = 𝟙 (nativeProduct A.variety A.variety).toOver := by
  apply CartesianMonoidalCategory.hom_ext
  · exact (CartesianMonoidalCategory.lift_fst _ _).trans
      (Category.id_comp (nativeProductFst A.variety A.variety)).symm
  · have h : firstPairingSlotMap A 1 id ≫ nativeProductSnd A.variety A.variety =
        nativeProductSnd A.variety A.variety ≫ 𝟙 A.toOver :=
      CartesianMonoidalCategory.lift_snd _ _
    exact h.trans ((Category.comp_id (nativeProductSnd A.variety A.variety)).trans
      (Category.id_comp (nativeProductSnd A.variety A.variety)).symm)

private theorem evenPullback_id (X : Variety) (q : ℕ) : evenPullback (𝟙 X.toOver) q = LinearMap.id := by
  change (singularCohomologyPullback (ModuleCat.of ℚ ℚ) (Mumford.Betti.pointsMap (𝟙 X.toOver)) (q + q)).hom = _
  rw [show Mumford.Betti.pointsMap (𝟙 X.toOver) = 𝟙 (TopCat.of X.analyticSpace) from
    CategoryTheory.Functor.map_id _ _,
    singularCohomologyPullback_id]
  rfl

/-- On the two distinct standard slots of the square the actual crossed
cycle gives the required Betti action whenever the two degree-five maps
give the specified middle tensor up to a nonzero scalar. The scalar is
absorbed into the coefficient cycle. -/
theorem exists_crossed_pairing_bettiAction_on_square
    (K : Type*) [Field K] [Algebra ℚ K] (A B E : AbelianVariety) (hA : A.variety.complexDimension = 4)
    {J : HodgeOne (abelianPower A 1)} (C : CupComparison (abelianPower A 1) J)
    {ι : Type*} [LinearOrder ι] (b₀ : Basis ι ℚ (H1 (abelianPower A 1)))
    (b : Basis PowerTensorCoordinates.FactorWord K (K ⊗[ℚ] H1 A))
    (F G : Correspondence (auxiliaryProduct B E).variety A.variety 3 1) :
    ∃ Γ : Correspondence (pairingSource B E 0).variety (powerVariety A 1) 5 1,
      ∀ (σ : SlotPerm (Fin 3) (Fin 1))
        (a : ∀ j : Fin 5, Fin 1 → ScalarH1Pair (K := K) (auxiliaryFactor B E j))
        (D : ∀ j : Fin 5, Fin 1 → K ⊗[ℚ] RationalDimensionCycle (pairingVariety B E j) 1),
      (∀ j k, ((pairingVariety B E j).rationalCycleClass 1).baseChange K (D j k) =
        (mixedExternal (auxiliaryFactor B E j) (auxiliaryFactor B E j)).baseChange K (a j k)) →
      ∀ s : K, s ≠ 0 →
      ((TensorProduct.map (F.realizedDegreeFive hA) (G.realizedDegreeFive hA)).baseChange K)
        (actualPairingTensor K B E 0 σ a) = s • firstPairingWordTensor A b (pairingMatrix σ) →
      ∃ z : K ⊗[ℚ] RationalDimensionCycle Γ.product Γ.codimension,
        Γ.actionWithCoefficients K z (pairingClass K B E 0 σ D) =
          returnToBetti C 1 1 b₀ (powerH1Basis A 1 b) (Pi.single id (pairingMatrix σ)) := by
  obtain ⟨Γ, hΓ⟩ := exists_first_crossed_pairing_action A B E hA F G
  refine ⟨Γ, ?_⟩
  intro σ a D hD s hs₀ hWord
  refine ⟨s⁻¹ • ((1 : K) ⊗ₜ[ℚ] Γ.cycle), ?_⟩
  have hs : Γ.actionWithCoefficients K (s⁻¹ • ((1 : K) ⊗ₜ[ℚ] Γ.cycle)) (pairingClass K B E 0 σ D) =
      s⁻¹ • Γ.actionWithCoefficients K ((1 : K) ⊗ₜ[ℚ] Γ.cycle) (pairingClass K B E 0 σ D) := by
    unfold Correspondence.actionWithCoefficients
    simp only [LinearMap.comp_apply, map_smul, LinearMap.smul_apply]
  refine hs.trans ((congrArg (s⁻¹ • ·) (hΓ K σ a D hD)).trans ?_)
  rw [returnToBetti_firstPairing, firstPairingSquareSlot_id,
    evenPullback_id (nativeProduct A.variety A.variety) 1, LinearMap.baseChange_id]
  let T := (nativeExternalCup A.variety A.variety 1 1).baseChange K
  change s⁻¹ • T (((TensorProduct.map (F.realizedDegreeFive hA) (G.realizedDegreeFive hA)).baseChange K)
    (actualPairingTensor K B E 0 σ a)) = T (firstPairingWordTensor A b (pairingMatrix σ))
  rw [hWord, map_smul, smul_smul, inv_mul_cancel₀ hs₀, one_smul]

#print axioms exists_crossed_pairing_bettiAction_on_square

end

end Mumford.AbelianPowerHodge
