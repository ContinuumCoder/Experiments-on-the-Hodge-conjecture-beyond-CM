import MumfordUpstream.CurveLefschetzInvariantCorrection
import OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Intrinsic.ChernClasses
import OAI.AlgebraicTopology.Kunneth.ProjectiveFinitenessLe
import OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.RationalCup

/-! In degrees three and five of a smooth projective fourfold, injectivity
of the complex cup map suffices for rational hard Lefschetz. -/

namespace Mumford.Betti

open CategoryTheory
open OAI.AlgebraicGeometry.AbelianModuli
open OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Intrinsic.ChernClasses
open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.RationalCup.CM.Construction
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Kunneth.ProjectiveFinitenessLe.Construction.ProjectiveFiniteness
open OAI.AlgebraicTopology.Products.CupCohomology

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-- Hard Lefschetz in degree three for an ample line bundle on a smooth
projective complex fourfold. -/
def HardLefschetzFourfoldDegreeThree : Prop :=
  ∀ (F : Variety) (_ : F.complexDimension = 4)
    (L : HilbertConstruction.Line.Bundles.LineBundle F.carrier), L.IsAmple →
      Function.Bijective (cupAmple F (lineBundleChernClass F.presentation L))

theorem fourfold_finrank_three_eq_five (X : Variety) (hX : X.complexDimension = 4) :
    Module.finrank ℚ (X.rationalCohomology 3) = Module.finrank ℚ (X.rationalCohomology 5) := by
  let M := TopCat.of X.analyticSpace
  let H := (Evaluation.singularScalarChains (R := ℚ) M).homology 5
  let pd : X.rationalCohomology 3 ≃ₗ[ℚ] H := (X.poincareDuality 3 5 (by omega)).toLinearEquiv
  let uc : X.rationalCohomology 5 ≃ₗ[ℚ] Module.Dual ℚ H :=
    UniversalCoefficient.singularUniversalCoefficientEquiv M 5
  let : FiniteDimensional ℚ H := manifold_homology_finite_of_le X.complexDimension 5 (by omega)
  calc
    Module.finrank ℚ (X.rationalCohomology 3) = Module.finrank ℚ H := pd.finrank_eq
    _ = Module.finrank ℚ (Module.Dual ℚ H) := Subspace.dual_finrank_eq.symm
    _ = Module.finrank ℚ (X.rationalCohomology 5) := uc.finrank_eq.symm

theorem cupAmple_bijective_of_complex_injective (X : Variety) (hX : X.complexDimension = 4)
    (c : X.rationalCohomology 2)
    (h : Function.Injective (fun a : X.complexCohomology 3 =>
      singularCohomologyCup (R := ℂ) (TopCat.of X.analyticSpace) 3 2 a
        (X.rationalCohomologyInclusion 2 c))) :
    Function.Bijective (cupAmple X c) := by
  let : FiniteDimensional ℚ (X.rationalCohomology 3) := integralProjective_cohomology_finite X 3
  let : FiniteDimensional ℚ (X.rationalCohomology 5) := integralProjective_cohomology_finite X 5
  have hCup (a : X.rationalCohomology 3) :
      X.rationalCohomologyInclusion 5 (cupAmple X c a) =
        singularCohomologyCup (R := ℂ) (TopCat.of X.analyticSpace) 3 2
          (X.rationalCohomologyInclusion 3 a) (X.rationalCohomologyInclusion 2 c) :=
    rationalToComplexCohomology_cup (TopCat.of X.analyticSpace) 3 2 a c
  have hinj : Function.Injective (cupAmple X c) := by
    intro a b hab
    apply X.rationalCohomologyInclusion_injective 3
    apply h
    exact (hCup a).symm.trans ((congrArg (X.rationalCohomologyInclusion 5) hab).trans (hCup b))
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (fourfold_finrank_three_eq_five X hX)).mp hinj⟩

#print axioms cupAmple_bijective_of_complex_injective

end
end Mumford.Betti
