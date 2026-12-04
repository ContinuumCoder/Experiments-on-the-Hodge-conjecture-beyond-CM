import MumfordUpstream.FourSlotNormalizedTensor

/-! # The actual crossed classes from the marked auxiliary words -/

namespace Mumford.MumfordSquare

open Module OAI.AlgebraicGeometry OAI.AlgebraicGeometry.ComplexMultiplication.CMAbelianVariety.CM
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open Mumford.AbelianProducts Mumford.AllPowersPairings Mumford.Contractions
open Mumford.ExteriorInvariants Mumford.ExteriorTensor Mumford.GeometricCorrespondences
open Mumford.ExteriorSquare (CupComparison FactorWord HodgeOne)
open Mumford.PairingCycleConstruction Mumford.PairingEndomorphismTwists
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

universe u

/-- Given the geometric normalization of the two ordered cube sectors,
the five labelled divisors produce all eight crossed classes on the
actual square, with any required scalar normalization. -/
theorem crossed_classes_of_normalized_auxiliary (A B E : AbelianVariety)
    (hA : A.variety.complexDimension = 4)
    (F G : Correspondence (auxiliaryProduct B E).variety A.variety 3 1)
    {J : HodgeOne (halfProduct B E 1)} (C : CupComparison (halfProduct B E 1) J)
    (K : Type u) [Field K] [Algebra ℚ K]
    {H : HodgeOne A} (C₀ : CupComparison A H) {ι : Type*} [LinearOrder ι]
    (b₀ : Basis ι ℚ (A.variety.rationalCohomology 1)) (b : Basis FactorWord K (extendedH1 K A))
    (x y : ∀ j : Fin 5, Fin 2 → K ⊗[ℚ] (auxiliaryFactor B E j).variety.rationalCohomology 1)
    (c : Fin 3 → K) (r : Fin 2 → K)
    (s t : K) (hs : s ≠ 0) (ht : t ≠ 0) (hc : ∀ l, c l ≠ 0) (hr : ∀ l, r l ≠ 0)
    (hF : ∀ w : FactorWord, ((F.realizedDegreeFive hA).baseChange K)
      (nativeH1ProductClass K 4 (auxiliaryFactor B E) (fun j => x j (Fin.append w (fun _ : Fin 2 => 0) j))) = s • b w)
    (hG : ∀ w : FactorWord, ((G.realizedDegreeFive hA).baseChange K)
      (nativeH1ProductClass K 4 (auxiliaryFactor B E) (fun j => y j (Fin.append w (fun _ : Fin 2 => 0) j))) = t • b w)
    (hD : ∀ j : Fin 5, ∃ D : K ⊗[ℚ] RationalDimensionCycle (pairingVariety B E j) 1,
      ((pairingVariety B E j).rationalCycleClass 1).baseChange K D =
        (mixedExternal (auxiliaryFactor B E j) (auxiliaryFactor B E j)).baseChange K
          (normalizedSlotTensor K B E x y c r j)) :
    ∀ p : Profile, ∀ d : K,
      d • squareOperatorComparison K A C₀ b₀ b (Contractions.extendCoefficients (crossedEndomorphism p)) ∈
        coefficientCycleClasses K (square A) 2 := by
  obtain ⟨F₂, G₂, hF₂, hG₂, hCycle⟩ := exists_fourSlot_coefficientCycles A B E hA F G
  choose D hD' using hD
  intro p d
  obtain ⟨a, ha, hEval⟩ := fourSlot_repeatedTensor_of_normalized_words K A B E hA F G F₂ G₂ hF₂ hG₂ C p b
    x y c r s t hs ht hc hr hF hG
  exact hCycle K C₀ b₀ b p (fun j _ => normalizedSlotTensor K B E x y c r j) (fun j _ => D j)
    (fun j _ => hD' j) a ha hEval d

#print axioms crossed_classes_of_normalized_auxiliary

end

end Mumford.MumfordSquare
