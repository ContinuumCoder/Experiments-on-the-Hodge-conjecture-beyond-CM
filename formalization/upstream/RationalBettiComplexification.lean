import Mumford.DualCoefficientExtension
import OAI.AlgebraicGeometry.ComplexMultiplication.CohomologyBaseChange

/-! Naturality and injectivity of complexification on singular cohomology. -/

namespace MumfordUpstream

open CategoryTheory TopologicalSpace
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicGeometry.ComplexMultiplication.CohomologyBaseChange.CM
open Mumford.DualCoefficientExtension
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2100000

private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev C := ModuleCat.of ℂ ℂ

/-- Complexification of rational Betti classes is injective without a
finite-dimensionality assumption on the ordinary cohomology of the open. -/
theorem singularCohomologyComplexification_injective_of_dualEvaluation (X : TopCat.{0}) (n : ℕ) :
    Function.Injective (singularCohomologyComplexification X n) := by
  let H := (Evaluation.singularScalarChains (R := ℚ) X).homology n
  let u := LinearEquiv.baseChange ℚ ℂ _ _ (UniversalCoefficient.singularUniversalCoefficientEquiv (F := ℚ) X n)
  let f := dualCoefficientMap (K := ℂ) (V := H)
  have h (z : ℂ ⊗[ℚ] Basic.singularCohomology Q X n) (w : H) :
      evaluateComplexOnRationalHomology X n (singularCohomologyComplexification X n z) w =
        f (u z) ((1 : ℂ) ⊗ₜ[ℚ] w) := by
    induction z using TensorProduct.inductionOn with
    | add a b ha hb => simp only [map_add,LinearMap.add_apply,ha,hb]
    | tmul a c =>
      rw [singularCohomologyComplexification_tmul,
        evaluateComplexOnRationalHomology_smul_rational]
      change (_ : ℂ) = dualCoefficientMap (K := ℂ) (V := H)
        (LinearEquiv.baseChange ℚ ℂ _ _ (UniversalCoefficient.singularUniversalCoefficientEquiv (F := ℚ) X n)
          (a ⊗ₜ[ℚ] c)) ((1 : ℂ) ⊗ₜ[ℚ] w)
      rw [LinearEquiv.baseChange_tmul,dualCoefficientMap_tmul,one_mul,Algebra.smul_def,mul_comm]
      rfl
  intro a b hab
  apply u.injective
  apply dualCoefficientMap_injective (K := ℂ)
  apply LinearMap.ext
  intro z
  induction z using TensorProduct.inductionOn with
  | add s t hs ht => simp only [map_add,hs,ht]
  | tmul c w =>
    have hc : (c ⊗ₜ[ℚ] w : ℂ ⊗[ℚ] H) = c • ((1 : ℂ) ⊗ₜ[ℚ] w) := by
      rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one]
    change f (u a) (c ⊗ₜ[ℚ] w) = f (u b) (c ⊗ₜ[ℚ] w)
    rw [hc,map_smul,map_smul,← h a,← h b,hab]

/-- The coefficient comparison is natural for the actual continuous
pullbacks on ordinary singular classes. -/
theorem singularCohomologyComplexification_naturality {X Y : TopCat.{0}} (f : X ⟶ Y)
    (n : ℕ) (x : ℂ ⊗[ℚ] Basic.singularCohomology Q Y n) :
    Functor.singularCohomologyPullback C f n (singularCohomologyComplexification Y n x) =
      singularCohomologyComplexification X n ((Functor.singularCohomologyPullback Q f n).hom.baseChange ℂ x) := by
  induction x using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add,ha,hb]
  | tmul a c =>
    rw [LinearMap.baseChange_tmul, singularCohomologyComplexification_tmul,
      singularCohomologyComplexification_tmul,map_smul]
    exact congrArg (a • ·)
      (ConcreteCategory.congr_hom (RationalComplex.rationalToComplexCohomology_naturality f n) c).symm

#print axioms singularCohomologyComplexification_injective_of_dualEvaluation
#print axioms singularCohomologyComplexification_naturality

end
end MumfordUpstream
