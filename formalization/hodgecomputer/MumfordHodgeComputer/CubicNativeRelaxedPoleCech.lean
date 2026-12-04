import MumfordHodgeComputer.CubicRelaxedPoleCech
import Mumford.CubicNativeNewtonStrictLogCech

/-! Closed native coefficient Čech data produce the same single
centre-vanishing polynomial representative as the strict log model. -/

namespace MumfordHodgeComputer.CubicRelaxedPoleCech

open Mumford.Cubic Mumford.Cubic.Toric
open OAI.AlgebraicGeometry.DivisorClass.Chern.Abelian.CechCoordinates

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

/-- A closed Čech pair given by native Laurent four-forms and their
simple-top derivatives maps to a single polynomial double pole
whose numerator vanishes at the centre. -/
theorem exists_nativeLogDegreeFive_representative (F : LaurentRing)
    (hF : ∀ u ∈ F.coeff.support, ∀ p, (rayMinimum p : ℤ) ≤ characterPairing u p)
    (Z : SimpleFourCech 1) (W : SimpleFiveCech 0)
    (hZ : ∀ k, abelianCechDelta _ _ 1 (Z k) = 0)
    (hD : ∀ f,
      F • nativeExteriorDerivative LaurentRing 4 (coefficientLaurentFour (commonCechFour 1 Z f)) -
        logNumeratorMap 4 F (coefficientLaurentFour (commonCechFour 1 Z f)) =
        F • intrinsicLaurentTop (commonCechValue simpleTopHeight 1 (abelianCechDelta _ _ 0 W) f)) :
    let B := relaxedPoleCech F hF
    ∃ (z : strictLogCechFour F 1) (a : FiveRow 0) (b : B.totObj 0) (N : NewtonAmbientRing),
      z.val.1 = Z ∧
      actualStrictLogCechDifferential F 1 z = abelianCechDelta _ _ 0 W ∧
      N.coeff 0 = 0 ∧ (∀ f : Fin 1 → Fin 29,
        (a f : LaurentRing) = ambientToLaurent (ambientCharacterMonomial (ordinaryCoefficientBound 5) * N)) ∧
      strictLogDegreeFiveImage F hF z W - B.totD 0 b =
        B.totSingle (n := 1) (p₀ := 0) (q₀ := 1) rfl a := by
  obtain ⟨z,hz,hd⟩ := exists_strictLogCechFour_of_nativeNumerator F 1 Z (abelianCechDelta _ _ 0 W) hD
  have hz' (k : Fin 5) : abelianCechDelta _ _ 1 (z.val.1 k) = 0 := by
    rw [hz]
    exact hZ k
  obtain ⟨a,b,N,hN,hCharts,hCycle⟩ := exists_strictLogDegreeFive_representative F hF z W hz' hd.symm
  exact ⟨z,a,b,N,hz,hd,hN,hCharts,hCycle⟩

#print axioms exists_nativeLogDegreeFive_representative

end
end MumfordHodgeComputer.CubicRelaxedPoleCech
