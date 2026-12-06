import OAI.AlgebraicGeometry.Comparison.Betti.CochainClasses
import OAI.AlgebraicGeometry.Comparison.Betti.HomologyExtNaturality
import OAI.AlgebraicTopology.Cohomology.Singular.GlobalSmoothComparison
import OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
import OAI.AlgebraicTopology.DeRham.Comparison.SimplexIntegrationCochain
import OAI.Analysis.DifferentialForms.Manifold.IntrinsicOpenDeRham

/-! Actual simplex integration and the ordinary-to-smooth comparison
identify a vanishing restriction of differential forms with a vanishing
restriction of their ordinary complex Betti classes. -/

namespace Mumford.SmoothFormBettiNeighborhood

open OAI CategoryTheory Topology TopologicalSpace
open OAI.Analysis.DifferentialForms.Manifold Algebra
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.DeRham.Comparison.SimplexIntegrationCochain
open OAI.AlgebraicGeometry.Comparison.Betti.CochainClasses.Homology
open OAI.AlgebraicGeometry.Comparison.Betti.Module.HomologyClasses
open scoped _root_.Manifold ContDiff

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000

variable (E M : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

def formClass (n : ℕ) (β : SmoothManifoldForm E M n) (hβ : SmoothManifoldForm.d β = 0) :
    ManifoldDeRham.manifoldDeRhamCohomology E M n :=
  cochainClass (ManifoldDeRham.manifoldDeRhamComplex E M) n β
    (by rw [ManifoldDeRham.manifoldDeRhamComplex_d]; exact hβ)

def bettiClass (n : ℕ) (β : SmoothManifoldForm E M n) (hβ : SmoothManifoldForm.d β = 0) :
    Basic.singularCohomology (ModuleCat.of ℂ ℂ) (TopCat.of M) n :=
  (GlobalSmoothComparison.manifoldSmoothCohomologyIso E M n).inv
    (smoothSimplexIntegrationCohomologyMap E M n (formClass E M n β hβ))

theorem smoothComparison_bettiClass (n : ℕ) (β : SmoothManifoldForm E M n)
    (hβ : SmoothManifoldForm.d β = 0) :
    (GlobalSmoothComparison.manifoldSmoothCohomologyIso E M n).hom (bettiClass E M n β hβ) =
      smoothSimplexIntegrationCohomologyMap E M n (formClass E M n β hβ) :=
  (GlobalSmoothComparison.manifoldSmoothCohomologyIso E M n).toLinearEquiv.apply_symm_apply _

theorem bettiClass_restrict_eq_zero (n : ℕ) (β : SmoothManifoldForm E M n)
    (hβ : SmoothManifoldForm.d β = 0) (U : Opens M) (hU : SmoothManifoldForm.onOpen U β = 0) :
    RelativeSequence.subspaceCohomologyRestriction (ModuleCat.of ℂ ℂ) (TopCat.of M)
      (U : Set M) n (bettiClass E M n β hβ) = 0 := by
  let i : U → M := Subtype.val
  let hi : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ i :=
    contMDiff_subtype_val (I := 𝓘(ℝ, E)) (U := U) (n := ∞)
  have hzero : SmoothManifoldForm.pullback i hi β = 0 := by
    rw [← IntrinsicOpenEquivalence.intrinsicOpenFormEquiv_onOpen, hU]
    exact (IntrinsicOpenEquivalence.intrinsicOpenFormEquiv E U n).map_zero
  let f := ManifoldDeRhamPullback.manifoldDeRhamPullback i hi
  have hp : ManifoldDeRhamPullback.manifoldDeRhamCohomologyPullback i hi n
      (formClass E M n β hβ) = 0 := by
    change HomologicalComplex.homologyMap f n (cochainClass _ n β _) = 0
    rw [cochainClass_naturality]
    have hz : f.f n β = 0 := hzero
    simp only [hz]
    unfold cochainClass
    rw [homologyClass_quotient]
    have hz' : (⟨0,Submodule.zero_mem _⟩ : LinearMap.ker
        ((ManifoldDeRham.manifoldDeRhamComplex E U).sc' (n - 1) n (n + 1)).g.hom) = 0 := rfl
    rw [hz', Submodule.Quotient.mk_zero, map_zero, map_zero]
  apply (GlobalSmoothComparison.manifoldSmoothCohomologyIso E U n).toLinearEquiv.injective
  rw [map_zero]
  have hc := ManifoldSmoothFunctor.manifoldSmoothCochainRestriction_naturality
    (ModuleCat.of ℂ ℂ) i hi
  have hs := congrArg (fun g => HomologicalComplex.homologyMap g n) hc
  rw [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp] at hs
  have ha := ConcreteCategory.congr_hom hs (bettiClass E M n β hβ)
  change (GlobalSmoothComparison.manifoldSmoothCohomologyIso E U n).hom
      (RelativeSequence.subspaceCohomologyRestriction (ModuleCat.of ℂ ℂ) (TopCat.of M)
        (U : Set M) n (bettiClass E M n β hβ)) =
    HomologicalComplex.homologyMap
      (ManifoldSmoothFunctor.manifoldSmoothPullback E E (ModuleCat.of ℂ ℂ) i hi) n
      ((GlobalSmoothComparison.manifoldSmoothCohomologyIso E M n).hom (bettiClass E M n β hβ)) at ha
  change (GlobalSmoothComparison.manifoldSmoothCohomologyIso E U n).hom
    (RelativeSequence.subspaceCohomologyRestriction (ModuleCat.of ℂ ℂ) (TopCat.of M)
      (U : Set M) n (bettiClass E M n β hβ)) = 0
  rw [ha, smoothComparison_bettiClass]
  have he := ConcreteCategory.congr_hom
    (smoothSimplexIntegrationCohomologyMap_naturality i hi n) (formClass E M n β hβ)
  simp only [ConcreteCategory.comp_apply, hp, map_zero] at he
  exact he.symm

#print axioms bettiClass_restrict_eq_zero

end
end Mumford.SmoothFormBettiNeighborhood
