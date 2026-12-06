import MumfordUpstream.ProjectiveFubiniStudySquareBetti
import OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.AmpleChernPositive

/-! Rational Hard Lefschetz in degree two of a projective fourfold
with respect to any ample line bundle. -/

namespace Mumford.Betti

open CategoryTheory
open OAI.AlgebraicGeometry.AbelianModuli
open OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily
open OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Intrinsic.ChernClasses
open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.ProjectiveCurvatureIntegration.CM.Construction
open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.RationalCup.CM.Construction
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Kunneth.ProjectiveFinitenessLe.Construction.ProjectiveFiniteness
open OAI.AlgebraicTopology.Kunneth.ProjectiveCupPurity.Constructions
open OAI.AlgebraicTopology.Products.CupCohomology

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

def leftCupSquareDegreeTwo {R : Type} [CommRing R] (M : TopCat.{0})
    (c : Basic.singularCohomology (ModuleCat.of R R) M 2) :
    Basic.singularCohomology (ModuleCat.of R R) M 2 →ₗ[R]
      Basic.singularCohomology (ModuleCat.of R R) M 6 :=
  (singularCohomologyCup (R := R) M 2 4 c).comp (singularCohomologyCup (R := R) M 2 2 c)

theorem fourfold_finrank_two_eq_six (X : Variety) (hX : X.complexDimension = 4) :
    Module.finrank ℚ (X.rationalCohomology 2) = Module.finrank ℚ (X.rationalCohomology 6) := by
  let M := TopCat.of X.analyticSpace
  let H := (Evaluation.singularScalarChains (R := ℚ) M).homology 6
  let pd : X.rationalCohomology 2 ≃ₗ[ℚ] H := (X.poincareDuality 2 6 (by omega)).toLinearEquiv
  let uc : X.rationalCohomology 6 ≃ₗ[ℚ] Module.Dual ℚ H :=
    UniversalCoefficient.singularUniversalCoefficientEquiv M 6
  let : FiniteDimensional ℚ H := manifold_homology_finite_of_le X.complexDimension 6 (by omega)
  exact pd.finrank_eq.trans (Subspace.dual_finrank_eq.symm.trans uc.finrank_eq.symm)

theorem leftCupSquare_bijective_of_complex_injective (X : Variety) (hX : X.complexDimension = 4)
    (c : X.rationalCohomology 2)
    (h : Function.Injective (leftCupSquareDegreeTwo (R := ℂ) (TopCat.of X.analyticSpace)
      (X.rationalCohomologyInclusion 2 c))) :
    Function.Bijective (leftCupSquareDegreeTwo (R := ℚ) (TopCat.of X.analyticSpace) c) := by
  let M := TopCat.of X.analyticSpace
  let L := leftCupSquareDegreeTwo (R := ℚ) M c
  let K := leftCupSquareDegreeTwo (R := ℂ) M (X.rationalCohomologyInclusion 2 c)
  let : FiniteDimensional ℚ (X.rationalCohomology 2) := integralProjective_cohomology_finite X 2
  let : FiniteDimensional ℚ (X.rationalCohomology 6) := integralProjective_cohomology_finite X 6
  have hCup (a : X.rationalCohomology 2) :
      X.rationalCohomologyInclusion 6 (L a) = K (X.rationalCohomologyInclusion 2 a) := by
    have h₁ := rationalToComplexCohomology_cup M 2 2 c a
    have h₂ := rationalToComplexCohomology_cup M 2 4 c (singularCohomologyCup (R := ℚ) M 2 2 c a)
    exact h₂.trans (congrArg ((singularCohomologyCup (R := ℂ) M 2 4) (X.rationalCohomologyInclusion 2 c)) h₁)
  have hinj : Function.Injective L := by
    intro a b hab
    apply X.rationalCohomologyInclusion_injective 2
    apply h
    exact (hCup a).symm.trans ((congrArg (X.rationalCohomologyInclusion 6) hab).trans (hCup b))
  exact ⟨hinj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (fourfold_finrank_two_eq_six X hX)).mp hinj⟩

private theorem leftCupSquareDegreeTwo_smul {R : Type} [CommRing R]
    (M : TopCat.{0}) (r : R) (c a : Basic.singularCohomology (ModuleCat.of R R) M 2) :
    leftCupSquareDegreeTwo M (r • c) a = (r*r) • leftCupSquareDegreeTwo M c a := by
  simp only [leftCupSquareDegreeTwo, LinearMap.comp_apply, map_smul, LinearMap.smul_apply, smul_smul]

theorem hardLefschetzFourfoldDegreeTwo (X : Variety) (hX : X.complexDimension = 4)
    (L : HilbertConstruction.Line.Bundles.LineBundle X.carrier) (hL : L.IsAmple) :
    Function.Bijective (leftCupSquareDegreeTwo (R := ℚ) (TopCat.of X.analyticSpace)
      (lineBundleChernClass X.presentation L)) := by
  obtain ⟨d,hd,Q,hQ⟩ := AmpleChernPositive.ample_fubiniStudy_multiple X L hL
  let W := AmpleChernPositive.reembeddedVariety X Q
  have hW : W.complexDimension = 4 := hX
  let M := TopCat.of X.analyticSpace
  let c := lineBundleChernClass X.presentation L
  have hInj := leftFubiniStudyCupSquare_injective W hW
  change Function.Injective (leftCupSquareDegreeTwo (R := ℂ) (TopCat.of W.analyticSpace)
    ((W.deRhamBettiIso 2).hom (W.deRhamClass 2 (fubiniStudyClosedForm W)))) at hInj
  rw [fubiniStudyClassQ_comparison W] at hInj
  have hC := leftCupSquare_bijective_of_complex_injective W hW (fubiniStudyClassQ W) hInj
  change fubiniStudyClassQ W = d • c at hQ
  rw [hQ] at hC
  have hs (a : X.rationalCohomology 2) :
      leftCupSquareDegreeTwo (R := ℚ) M (d • c) a =
        ((d : ℚ)*(d : ℚ)) • leftCupSquareDegreeTwo (R := ℚ) M c a := by
    rw [← Nat.cast_smul_eq_nsmul ℚ]
    exact leftCupSquareDegreeTwo_smul M (d : ℚ) c a
  refine ⟨?_,?_⟩
  · intro a b hab
    apply hC.injective
    exact (hs a).trans ((congrArg (fun z => ((d : ℚ)*(d : ℚ)) • z) hab).trans (hs b).symm)
  · intro a
    obtain ⟨b,hb⟩ := hC.surjective (((d : ℚ)*(d : ℚ)) • a)
    refine ⟨b,?_⟩
    have hd' : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
    exact smul_right_injective _ (mul_ne_zero hd' hd') ((hs b).symm.trans hb)

#print axioms hardLefschetzFourfoldDegreeTwo

end
end Mumford.Betti
