import Mumford.CubicNativeNewtonCommonRestriction
import Mumford.CubicNewtonStrictLogCech
import Mumford.CubicToricRelaxedPoleDifferential

/-! The actual four-form numerator and its simple-top derivative supply
the strict logarithmic Čech data in the common Laurent coordinates. -/

namespace Mumford.Cubic.Toric

open KaehlerDifferential

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

/-- The numerator identity for the native exterior derivative produces
the strict Čech four-cochain and its explicit simple-top differential. -/
theorem exists_strictLogCechFour_of_nativeNumerator (F : LaurentRing) (n : ℕ)
    (Z : SimpleFourCech n) (D : SimpleFiveCech n)
    (h : ∀ f, F • nativeExteriorDerivative LaurentRing 4 (coefficientLaurentFour (commonCechFour n Z f)) -
      logNumeratorMap 4 F (coefficientLaurentFour (commonCechFour n Z f)) =
        F • intrinsicLaurentTop (commonCechValue simpleTopHeight n D f)) :
    ∃ z : strictLogCechFour F n, z.val.1 = Z ∧ actualStrictLogCechDifferential F n z = D := by
  have hD (f : Fin (n+1) → Fin 29) :
      relaxedPoleDifferentialCoefficient F (commonCechFour n Z f) =
        F * commonCechValue simpleTopHeight n D f := by
    apply intrinsicLaurentTop_injective
    rw [← nativeRelaxedDifferentialNumerator_coefficient, h f]
    simp only [intrinsicLaurentTop, mul_smul]
  have H (f : Fin (n+1) → Fin 29) :
      ∑ k, (F * strictCechEuler k (commonCechFour n Z f k) -
        strictCechEuler k F * commonCechFour n Z f k) =
          F * commonCechValue simpleTopHeight n D f := hD f
  exact ⟨strictLogCechFourOfNativeDifferential F n Z D H, rfl,
    actualStrictLogCechDifferential_ofNativeDifferential F n Z D H⟩

#print axioms exists_strictLogCechFour_of_nativeNumerator

end
end Mumford.Cubic.Toric
