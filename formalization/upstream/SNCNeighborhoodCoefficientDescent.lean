import MumfordUpstream.SNCClosedBoundarySets
import MumfordUpstream.CubicWitnessComplexInterior
import OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

/-! A neighborhood detection statement for complex Betti classes
gives the rational detection needed by the Gysin argument. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open AlgebraicGeometry CategoryTheory Set TopologicalSpace
open Mumford.Betti
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.ComplexMultiplication.CohomologyBaseChange.CM
open OAI.AlgebraicTopology.Cohomology.Singular
open MumfordUpstream.SurjectiveComplexPoints
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private abbrev CS := Over OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace.complexBase
private abbrev PT (W : Variety) := schemeComplexPointsFunctor.obj W.toOver
private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev C := ModuleCat.of ℂ ℂ

private theorem faithfullyFlatOfFree {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [Nontrivial M] [Module.Free R M] : Module.FaithfullyFlat R M :=
  inferInstance

abbrev complexifyClass (Y : TopCat.{0}) (n : ℕ) (b : Basic.singularCohomology Q Y n) :
    Basic.singularCohomology C Y n :=
  singularCohomologyComplexification Y n ((1 : ℂ) ⊗ₜ[ℚ] b)

private theorem complexifyClass_pullback {Y Z : TopCat.{0}} (f : Y ⟶ Z) (n : ℕ)
    (b : Basic.singularCohomology Q Z n) :
    Functor.singularCohomologyPullback C f n (complexifyClass Z n b) =
      complexifyClass Y n (Functor.singularCohomologyPullback Q f n b) := by
  unfold complexifyClass
  rw [singularCohomologyComplexification_naturality,LinearMap.baseChange_tmul]

theorem complexifyClass_of_projective (W : Variety) (n : ℕ) (b : W.rationalCohomology n) :
    complexifyClass (PT W) n b = W.rationalCohomologyInclusion n b := by
  unfold complexifyClass
  rw [singularCohomologyComplexification_tmul,one_smul]
  rfl

theorem CompactSNCBoundary.rationalNeighborhood_of_complexified {U : CS} {W : Variety}
    {u : U ⟶ W.toOver} [IsOpenImmersion u.left] (D : CompactSNCBoundary W u)
    (b : W.rationalCohomology 5)
    (h : ∃ O : Opens W.analyticSpace, D.closedUnion ⊆ (O : Set W.analyticSpace) ∧
      RelativeSequence.subspaceCohomologyRestriction C (PT W) (O : Set W.analyticSpace) 5
        (complexifyClass (PT W) 5 b) = 0) :
    ∃ O : Opens W.analyticSpace, (range (schemeComplexPoints.map u))ᶜ ⊆ (O : Set W.analyticSpace) ∧
      RelativeSequence.subspaceCohomologyRestriction Q (PT W) (O : Set W.analyticSpace) 5 b = 0 := by
  obtain ⟨O,hO,haO⟩ := h
  refine ⟨O,D.closedUnion_eq_complement ▸ hO,?_⟩
  let ι := Opens.inclusion' (X := PT W) O
  let Y := (Opens.toTopCat (PT W)).obj O
  change Functor.singularCohomologyPullback Q ι 5 b = 0
  let : Module.Free ℚ ℂ := Module.Free.of_basis (Module.Basis.ofVectorSpace ℚ ℂ)
  let : Module.FaithfullyFlat ℚ ℂ := faithfullyFlatOfFree
  apply (Module.FaithfullyFlat.one_tmul_eq_zero_iff ℚ _ (A := ℂ) _).mp
  apply singularCohomologyComplexification_injective_of_dualEvaluation Y 5
  rw [map_zero]
  change complexifyClass Y 5 (Functor.singularCohomologyPullback Q ι 5 b) = 0
  rw [← complexifyClass_pullback]
  exact haO

#print axioms CompactSNCBoundary.rationalNeighborhood_of_complexified

end
end MumfordUpstream.GaussianWeierstrassGraphComparison
