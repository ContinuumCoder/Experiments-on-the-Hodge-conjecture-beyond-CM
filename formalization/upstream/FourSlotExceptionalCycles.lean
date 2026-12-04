import MumfordUpstream.FourSlotPairingAction
import MumfordUpstream.FourSlotSquareTarget

/-! # Four-slot algebraic cycles for the crossed operator on the square -/

namespace Mumford.MumfordSquare

open CategoryTheory CartesianMonoidalCategory Module
open OAI.AlgebraicGeometry.ComplexMultiplication.CMAbelianVariety.CM
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open Mumford.AbelianProducts Mumford.AllPowersPairings Mumford.Contractions
open Mumford.ExteriorInvariants Mumford.ExteriorTensor Mumford.GeometricCorrespondences
open Mumford.ExteriorSquare (HodgeOne CupComparison FactorWord)
open Mumford.PairingCycleConstruction Mumford.PairingEndomorphismTwists
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

/-- The four geometric copies of the degree-five correspondence produce
the eight crossed operator classes on the actual square, once the
normalized-cube comparison is specified on the two middle Betti factors.
The nonzero scalar in that comparison can be different for each matching. -/
theorem exists_fourSlot_coefficientCycles (A B E : AbelianVariety)
    (hA : A.variety.complexDimension = 4)
    (F G : Correspondence (auxiliaryProduct B E).variety A.variety 3 1) :
    let X := (halfProduct B E 1).variety
    let hY : (square A).complexDimension = 8 := by
      change (nativeProduct A.variety A.variety).complexDimension = 8
      rw [nativeProduct_dim, hA]
    ∃ F₂ G₂ : Correspondence X (square A) 5 1,
      FourSlotHalfRealization A B E hA F F₂ ∧ FourSlotHalfRealization A B E hA G G₂ ∧
      ∀ (K : Type*) [Field K] [Algebra ℚ K]
        {H : HodgeOne A} (C : CupComparison A H) {ι : Type*} [LinearOrder ι]
        (b₀ : Basis ι ℚ (A.variety.rationalCohomology 1)) (b : Basis FactorWord K (extendedH1 K A))
        (p : Profile) (a : ∀ j : Fin 5, Fin 2 → ScalarH1Pair (K := K) (auxiliaryFactor B E j))
        (D : ∀ j : Fin 5, Fin 2 → K ⊗[ℚ] RationalDimensionCycle (pairingVariety B E j) 1),
      (∀ j k, ((pairingVariety B E j).rationalCycleClass 1).baseChange K (D j k) =
        (mixedExternal (auxiliaryFactor B E j) (auxiliaryFactor B E j)).baseChange K (a j k)) →
      ∀ s : K, s ≠ 0 →
      repeatMiddleTensor K A (((TensorProduct.map (F₂.realizedDegreeTen hY) (G₂.realizedDegreeTen hY)).baseChange K)
        (actualPairingTensor K B E 1 (crossingPermutation p) a)) = s • fourSlotWordTensor K A b p →
      ∀ c : K, c • squareOperatorComparison K A C b₀ b (Contractions.extendCoefficients (crossedEndomorphism p)) ∈
        coefficientCycleClasses K (square A) 2 := by
  dsimp only
  obtain ⟨F₂, G₂, Γ, hF, hG, hΓ⟩ := exists_fourSlot_crossing_action A B E hA F G
  refine ⟨F₂, G₂, hF, hG, ?_⟩
  intro K _ _ H C ι _ b₀ b p a D hD s hs hWord c
  let k := pairingClass K B E 1 (crossingPermutation p) D
  let z := Γ.actionWithCoefficients K ((1 : K) ⊗ₜ[ℚ] Γ.cycle) k
  have hz : z ∈ coefficientCycleClasses K (nativeProduct (square A) (square A)) 2 :=
    Correspondence.actionWithCoefficients_preserves_cycles K Γ _ k (pairingClass_algebraic K B E 1 _ D)
  have hpull := rational_map_baseChange_preserves_cycles K (evenPullback (repeatedFourSlots A) 2)
    (evenPullback_preserves_algebraic (repeatedFourSlots A) 2) z hz
  have he : ((evenPullback (repeatedFourSlots A) 2).baseChange K) z =
      s • squareOperatorComparison K A C b₀ b (Contractions.extendCoefficients (crossedEndomorphism p)) := by
    dsimp only [z, k]
    rw [hΓ K p a D hD]
    refine (repeatedFourSlots_pullback K A _).trans ?_
    exact (congrArg (squareExternal22OverField K A) hWord).trans (by
      rw [map_smul, squareOperatorComparison_crossed K A C b₀ b])
  rw [he] at hpull
  have hx := (coefficientCycleClasses K (square A) 2).smul_mem (c / s) hpull
  rwa [smul_smul, div_mul_cancel₀ _ hs] at hx

#print axioms exists_fourSlot_coefficientCycles

end

end Mumford.MumfordSquare
