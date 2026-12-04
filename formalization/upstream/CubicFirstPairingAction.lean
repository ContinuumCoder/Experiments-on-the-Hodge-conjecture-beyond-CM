import MumfordUpstream.NativeDegreeFiveProduct
import MumfordUpstream.PairingTensorFold
import OAI.AlgebraicGeometry.HodgeConjecture.CMReduction.Connected

/-! # The crossed degree-ten pairing on the actual auxiliary product -/

namespace Mumford.AllPowersPairings

open OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.ComplexMultiplication.CMAbelianVariety.CM
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open OAI.AlgebraicGeometry.HodgeConjecture.CMReduction.Connected.CM.Construction
open Mumford.AbelianProducts Mumford.GeometricCorrespondences Mumford.SlotInvariants
open Mumford.PairingCycleConstruction Mumford.PairingEndomorphismTwists
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

/-- The first degree of the crossed construction acts on the actual ordered
cup of the five divisor classes by applying the two genuine degree-five
kernels to their explicit middle tensor. -/
theorem exists_first_crossed_pairing_action (A B E : AbelianVariety) (hA : A.variety.complexDimension = 4)
    (F G : Correspondence (auxiliaryProduct B E).variety A.variety 3 1) :
    let S := (auxiliaryProduct B E).variety
    ∃ Γ : Correspondence (pairingSource B E 0).variety (nativeProduct A.variety A.variety) 5 1,
      ∀ (K : Type*) [Field K] [Algebra ℚ K] (σ : SlotPerm (Fin 3) (Fin 1))
        (a : ∀ j : Fin 5, Fin 1 → ScalarH1Pair (K := K) (auxiliaryFactor B E j))
        (D : ∀ j : Fin 5, Fin 1 → K ⊗[ℚ] RationalDimensionCycle (pairingVariety B E j) 1),
      (∀ j k, ((pairingVariety B E j).rationalCycleClass 1).baseChange K (D j k) =
        (mixedExternal (auxiliaryFactor B E j) (auxiliaryFactor B E j)).baseChange K (a j k)) →
      Γ.actionWithCoefficients K ((1 : K) ⊗ₜ[ℚ] Γ.cycle) (pairingClass K B E 0 σ D) =
      ((nativeExternalCup A.variety A.variety 1 1).baseChange K)
        (((TensorProduct.map
          (rationalGradedCycleAction F.first F.second F.codimension 5 1 7
            (by have h := F.degreeEquation; omega) (by omega) F.cycle)
          (rationalGradedCycleAction G.first G.second G.codimension 5 1 7
            (by have h := G.degreeEquation; omega) (by omega) G.cycle)).baseChange K)
            (actualPairingTensor K B E 0 σ a)) := by
  dsimp only
  let : PathConnectedSpace (auxiliaryProduct B E).variety.analyticSpace := abelian_pathConnected (auxiliaryProduct B E)
  let : PathConnectedSpace A.variety.analyticSpace := abelian_pathConnected A
  obtain ⟨Γ, hΓ⟩ := Correspondence.exists_degreeTen_to_degreeTwo_on_middle_tensor F G 7 7 (by omega) (by omega)
  refine ⟨Γ, ?_⟩
  intro K _ _ σ a D hD
  have hc := actualPairingTensor_exterior K B E 0 σ a D hD
  rw [← hc]
  exact DFunLike.congr_fun (hΓ K) (actualPairingTensor K B E 0 σ a)

#print axioms exists_first_crossed_pairing_action

end

end Mumford.AllPowersPairings
