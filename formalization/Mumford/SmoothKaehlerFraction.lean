import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Smooth.Basic

/-! Regular differentials on a smooth integral affine scheme inject into
its meromorphic differentials. -/

namespace Mumford

open scoped KaehlerDifferential

/-- Comparison with the function field detects all regular affine one-forms. -/
theorem smooth_kaehler_map_fraction_injective
    (R A K : Type*) [CommRing R] [CommRing A] [IsDomain A] [Field K]
    [Algebra R A] [Algebra A K] [Algebra R K] [IsScalarTower R A K]
    [IsFractionRing A K] [Algebra.Smooth R A] :
    Function.Injective (KaehlerDifferential.map R R A K) := by
  apply (IsLocalizedModule.injective_iff_isRegular (nonZeroDivisors A) _).mpr
  intro a
  exact (IsRegular.of_ne_zero (mem_nonZeroDivisors_iff_ne_zero.mp a.property)).smul_right_injective (Ω[A⁄R])

#print axioms smooth_kaehler_map_fraction_injective

end Mumford
