import MumfordUpstream.CubicFirstPairingAction
import MumfordUpstream.NativeDegreeTenProduct
import Mumford.FourSlotCrossing

/-! # The four-slot matching cycle on the actual auxiliary products -/

namespace Mumford.AllPowersPairings

open OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.ComplexMultiplication.CMAbelianVariety.CM
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open OAI.AlgebraicGeometry.HodgeConjecture.CMReduction.Connected.CM.Construction
open Mumford.AbelianProducts Mumford.Contractions Mumford.ExteriorInvariants
open Mumford.GeometricCorrespondences
open Mumford.PairingCycleConstruction Mumford.PairingEndomorphismTwists
open scoped TensorProduct

noncomputable section

set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

/-- A half-kernel realizes the two ordered degree-five maps on their
whole middle tensor, before the independent matchings are combined. -/
def FourSlotHalfRealization (A B E : AbelianVariety) (hA : A.variety.complexDimension = 4)
    (F : Correspondence (auxiliaryProduct B E).variety A.variety 3 1)
    (F₂ : Correspondence (halfProduct B E 1).variety (nativeProduct A.variety A.variety) 5 1) : Prop :=
  let S := (auxiliaryProduct B E).variety
  let Y := nativeProduct A.variety A.variety
  let hY : Y.complexDimension = 8 := by rw [nativeProduct_dim, hA]
  ∀ (K : Type*) [Field K] [Algebra ℚ K],
    ((F₂.realizedDegreeTen hY).baseChange K).comp ((nativeExternalCup S S 5 5).baseChange K) =
      ((nativeExternalCup A.variety A.variety 1 1).baseChange K).comp
        ((TensorProduct.map (F.realizedDegreeFive hA) (F.realizedDegreeFive hA)).baseChange K)

/-- The actual ten-divisor class for each independent crossing is carried
to the exterior cup of the two half-actions on its explicit middle tensor.
The source has four copies of the auxiliary product and the target four
copies of the original abelian fourfold. -/
theorem exists_fourSlot_crossing_action (A B E : AbelianVariety)
    (hA : A.variety.complexDimension = 4)
    (F G : Correspondence (auxiliaryProduct B E).variety A.variety 3 1) :
    let X := (halfProduct B E 1).variety
    let Y := nativeProduct A.variety A.variety
    let hY : Y.complexDimension = 8 := by
      rw [nativeProduct_dim, hA]
    ∃ F₂ G₂ : Correspondence X Y 5 1,
    ∃ Γ : Correspondence (pairingSource B E 1).variety (nativeProduct Y Y) 10 2,
      FourSlotHalfRealization A B E hA F F₂ ∧ FourSlotHalfRealization A B E hA G G₂ ∧
      ∀ (K : Type*) [Field K] [Algebra ℚ K] (p : Profile)
        (a : ∀ j : Fin 5, Fin 2 → ScalarH1Pair (K := K) (auxiliaryFactor B E j))
        (D : ∀ j : Fin 5, Fin 2 → K ⊗[ℚ] RationalDimensionCycle (pairingVariety B E j) 1),
      (∀ j k, ((pairingVariety B E j).rationalCycleClass 1).baseChange K (D j k) =
        (mixedExternal (auxiliaryFactor B E j) (auxiliaryFactor B E j)).baseChange K (a j k)) →
      Γ.actionWithCoefficients K ((1 : K) ⊗ₜ[ℚ] Γ.cycle) (pairingClass K B E 1 (crossingPermutation p) D) =
      ((nativeExternalCup Y Y 2 2).baseChange K)
        (((TensorProduct.map (F₂.realizedDegreeTen hY) (G₂.realizedDegreeTen hY)).baseChange K)
          (actualPairingTensor K B E 1 (crossingPermutation p) a)) := by
  dsimp only
  let S := (auxiliaryProduct B E).variety
  let Y := nativeProduct A.variety A.variety
  have hY : Y.complexDimension = 8 := by
    rw [nativeProduct_dim, hA]
  let : PathConnectedSpace S.analyticSpace := abelian_pathConnected (auxiliaryProduct B E)
  let : PathConnectedSpace A.variety.analyticSpace := abelian_pathConnected A
  let : PathConnectedSpace (nativeProduct S S).analyticSpace :=
    projectiveProduct_pathConnected (nativeProductFst S S) (nativeProductSnd S S) (nativeProductLimit S S)
  let : PathConnectedSpace (nativeProduct A.variety A.variety).analyticSpace :=
    projectiveProduct_pathConnected (nativeProductFst _ _) (nativeProductSnd _ _) (nativeProductLimit _ _)
  obtain ⟨F₂, hF₂⟩ := Correspondence.exists_degreeTen_to_degreeTwo_on_middle_tensor F F 7 7 (by omega) (by omega)
  obtain ⟨G₂, hG₂⟩ := Correspondence.exists_degreeTen_to_degreeTwo_on_middle_tensor G G 7 7 (by omega) (by omega)
  obtain ⟨Γ,hΓ⟩ := Correspondence.exists_degreeTwenty_to_degreeFour_on_middle_tensor F₂ G₂ hY hY
  refine ⟨F₂, G₂, Γ, ?_, ?_, ?_⟩
  · intro K _ _
    rw [F₂.realizedDegreeTen_baseChange]
    exact hF₂ K
  · intro K _ _
    rw [G₂.realizedDegreeTen_baseChange]
    exact hG₂ K
  intro K _ _ p a D hD
  rw [← actualPairingTensor_exterior K B E 1 (crossingPermutation p) a D hD]
  exact DFunLike.congr_fun (hΓ K) (actualPairingTensor K B E 1 (crossingPermutation p) a)

#print axioms exists_fourSlot_crossing_action

end

end Mumford.AllPowersPairings
