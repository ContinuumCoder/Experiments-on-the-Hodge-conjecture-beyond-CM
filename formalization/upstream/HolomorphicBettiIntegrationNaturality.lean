import OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic.HolomorphicPullback
import OAI.AlgebraicTopology.Cohomology.Singular.GlobalSmoothComparison
import OAI.AlgebraicTopology.Cohomology.Singular.RepresentativesNaturality
import OAI.AlgebraicTopology.DeRham.Comparison.SimplexIntegrationCochain

/-! Ordinary Betti integration of global holomorphic de Rham classes
is natural under genuine holomorphic pullback. -/

namespace MumfordUpstream.HolomorphicBettiIntegration

open CategoryTheory HomologicalComplex
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.Analysis.DifferentialForms.Manifold
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.DeRham.Comparison.SimplexIntegrationCochain
open scoped Manifold ContDiff

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] ComplexCharts.complexManifold_isRealSmooth

variable (E M : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

private abbrev C := ModuleCat.of ℂ ℂ

def holomorphicCohomologyToBetti (q : ℕ) :
    (Holomorphic.DeRhamComplex.complex E M).homology q ⟶ Basic.singularCohomology C (TopCat.of M) q :=
  homologyMap (Holomorphic.DeRhamComplex.inclusionCochainMap E M ≫ smoothSimplexIntegrationCochainMap E M) q ≫
    (GlobalSmoothComparison.manifoldSmoothCohomologyIso E M q).inv

variable {E M} {F N : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℂ, F) ∞ N]

theorem holomorphicCohomologyToBetti_pullback (f : M → N)
    (hf : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ f) (q : ℕ) :
    homologyMap (Holomorphic.HolomorphicPullback.pullbackCochainMap f hf) q ≫ holomorphicCohomologyToBetti E M q =
    holomorphicCohomologyToBetti F N q ≫ Functor.singularCohomologyPullback C (TopCat.ofHom ⟨f,hf.continuous⟩) q := by
  let hf' := OAI.Analysis.DifferentialForms.Manifold.Holomorphic.contMDiff_real_of_complex hf
  let r := ManifoldSmoothFunctor.manifoldSmoothPullback E F C f hf'
  let s := Functor.singularCohomologyPullback C (TopCat.ofHom ⟨f,hf.continuous⟩) q
  let a := GlobalSmoothComparison.manifoldSmoothCohomologyIso E M q
  let b := GlobalSmoothComparison.manifoldSmoothCohomologyIso F N q
  let i := Holomorphic.HolomorphicPullback.pullbackCochainMap f hf
  let J := Holomorphic.DeRhamComplex.inclusionCochainMap E M ≫ smoothSimplexIntegrationCochainMap E M
  let K := Holomorphic.DeRhamComplex.inclusionCochainMap F N ≫ smoothSimplexIntegrationCochainMap F N
  have h : i ≫ J = K ≫ r := by
    dsimp only [i,J,K,r,hf']
    rw [← Category.assoc,Holomorphic.HolomorphicPullback.pullbackCochainMap_inclusion,
      Category.assoc,smoothSimplexIntegrationCochainMap_naturality,← Category.assoc]
  have hs : s ≫ a.hom = b.hom ≫ homologyMap r q := by
    change homologyMap (Functor.singularPullback C (TopCat.ofHom ⟨f,hf.continuous⟩)) q ≫
      _ = _ ≫ homologyMap r q
    rw [GlobalSmoothComparison.manifoldSmoothCohomologyIso_hom,
      GlobalSmoothComparison.manifoldSmoothCohomologyIso_hom,← homologyMap_comp,← homologyMap_comp]
    exact congrArg (homologyMap · q) (ManifoldSmoothFunctor.manifoldSmoothCochainRestriction_naturality C f hf')
  change homologyMap i q ≫ (homologyMap J q ≫ a.inv) = (homologyMap K q ≫ b.inv) ≫ s
  apply (cancel_mono a.hom).mp
  simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id]
  rw [hs,Iso.inv_hom_id_assoc,← homologyMap_comp,← homologyMap_comp,h]

#print axioms holomorphicCohomologyToBetti_pullback

theorem holomorphicCocycleToBetti_pullback (f : M → N)
    (hf : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ f) (q : ℕ)
    (c : Representatives.cochainCocycles (Holomorphic.DeRhamComplex.complex F N) q) :
    holomorphicCohomologyToBetti E M q
      (Representatives.cochainClass (Holomorphic.DeRhamComplex.complex E M) q
        (RepresentativesNaturality.cochainCocycleMap (Holomorphic.HolomorphicPullback.pullbackCochainMap f hf) q c)) =
    Functor.singularCohomologyPullback C (TopCat.ofHom ⟨f,hf.continuous⟩) q
      (holomorphicCohomologyToBetti F N q
        (Representatives.cochainClass (Holomorphic.DeRhamComplex.complex F N) q c)) := by
  rw [← RepresentativesNaturality.cochainClass_naturality]
  exact ConcreteCategory.congr_hom (holomorphicCohomologyToBetti_pullback f hf q) _

#print axioms holomorphicCocycleToBetti_pullback

end
end MumfordUpstream.HolomorphicBettiIntegration
