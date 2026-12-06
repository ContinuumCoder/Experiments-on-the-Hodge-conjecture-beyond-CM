import MumfordUpstream.CurveLefschetzCoefficientReduction
import OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.AmpleChernPositive

/-! Reduction of ample hard Lefschetz on a fourfold to the actual smooth
Fubini–Study form of a projective embedding. -/

namespace Mumford.Betti

open OAI.AlgebraicGeometry.AbelianModuli
open OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily
open OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Intrinsic.ChernClasses
open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.ProjectiveCurvatureIntegration.CM.Construction
open OAI.AlgebraicTopology.Products.CupCohomology

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

/-- The analytic injectivity needed in degree three. The complex Betti
class here is represented by the actual closed Fubini–Study form. -/
def FubiniStudyCupInjectiveFourfold : Prop :=
  ∀ (X : Variety) (_ : X.complexDimension = 4),
    Function.Injective (fun a : X.complexCohomology 3 =>
      singularCohomologyCup (R := ℂ) (TopCat.of X.analyticSpace) 3 2 a
        ((X.deRhamBettiIso 2).hom (X.deRhamClass 2 (fubiniStudyClosedForm X))))

theorem cupAmple_bijective_of_fubiniStudy_injective (h : FubiniStudyCupInjectiveFourfold)
    (X : Variety) (hX : X.complexDimension = 4)
    (L : HilbertConstruction.Line.Bundles.LineBundle X.carrier) (hL : L.IsAmple) :
    Function.Bijective (cupAmple X (lineBundleChernClass X.presentation L)) := by
  obtain ⟨d, hd, Q, hQ⟩ := AmpleChernPositive.ample_fubiniStudy_multiple X L hL
  let W := AmpleChernPositive.reembeddedVariety X Q
  have hW : W.complexDimension = 4 := hX
  let c := lineBundleChernClass X.presentation L
  have hInj := h W hW
  rw [fubiniStudyClassQ_comparison W] at hInj
  have hC : Function.Bijective (cupAmple X (fubiniStudyClassQ W)) :=
    cupAmple_bijective_of_complex_injective W hW (fubiniStudyClassQ W) hInj
  change fubiniStudyClassQ W = d • c at hQ
  rw [hQ] at hC
  have hs (a : X.rationalCohomology 3) : cupAmple X (d • c) a = d • cupAmple X c a :=
    map_nsmul ((singularCohomologyCup (R := ℚ) (TopCat.of X.analyticSpace) 3 2) a) d c
  refine ⟨?_, ?_⟩
  · intro a b hab
    apply hC.injective
    exact (hs a).trans ((congrArg (d • ·) hab).trans (hs b).symm)
  · intro a
    obtain ⟨b, hb⟩ := hC.surjective (d • a)
    refine ⟨b, ?_⟩
    have hne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
    have he : d • cupAmple X c b = d • a := (hs b).symm.trans hb
    rw [← Nat.cast_smul_eq_nsmul ℚ, ← Nat.cast_smul_eq_nsmul ℚ] at he
    exact smul_right_injective _ hne he

#print axioms cupAmple_bijective_of_fubiniStudy_injective

end
end Mumford.Betti
