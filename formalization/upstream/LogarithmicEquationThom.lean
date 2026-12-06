import MumfordUpstream.LogarithmicMeridianThom
import OAI.Analysis.DifferentialForms.Manifold.ClosedPullback

/-! The residue of the actual logarithmic differential of a smooth local
equation, compared with the pullback of the normal Thom class. -/

namespace MumfordUpstream.LogarithmicMeridian

open CategoryTheory Set TopologicalSpace
open OAI.AlgebraicGeometry.CycleClass.Geometric.LocalHomology.Cycles
open OAI.AlgebraicGeometry.HodgeConjecture.DegreeTwo
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.DeRham.Comparison
open OAI.Analysis.DifferentialForms.Manifold
open scoped ContDiff Manifold

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev C := ModuleCat.of ℂ ℂ

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

/-- The Betti image of a literal smooth closed differential form, through
actual integration and the native smooth-singular comparison. -/
def smoothClosedFormBettiClass (n : ℕ) (form : ManifoldDeRham.manifoldClosedForms E X n) :
    Basic.singularCohomology C (TopCat.of X) n :=
  (GlobalSmoothComparison.manifoldSmoothCohomologyIso E X n).inv
    (SimplexIntegrationCochain.smoothSimplexIntegrationCohomologyMap E X n
      (ManifoldDeRham.manifoldDeRhamFormClass E X n form))

theorem smoothClosedFormBettiClass_pullback
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Y : Type} [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℝ, F) ∞ Y]
    (f : X → Y) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f) (n : ℕ)
    (form : ManifoldDeRham.manifoldClosedForms F Y n) :
    smoothClosedFormBettiClass n (ClosedPullback.manifoldClosedFormsPullback f hf n form) =
      Functor.singularCohomologyPullback C (TopCat.ofHom ⟨f, hf.continuous⟩) n
        (smoothClosedFormBettiClass n form) := by
  let e := GlobalSmoothComparison.manifoldSmoothCohomologyIso E X n
  let e' := GlobalSmoothComparison.manifoldSmoothCohomologyIso F Y n
  let g := TopCat.ofHom ⟨f,hf.continuous⟩
  let p := ManifoldSmoothFunctor.manifoldSmoothPullback E F C f hf
  let i := ManifoldSmooth.manifoldSmoothCochainRestriction E C X
  let i' := ManifoldSmooth.manifoldSmoothCochainRestriction F C Y
  let ωc := ManifoldDeRham.manifoldDeRhamFormClass F Y n form
  apply e.toLinearEquiv.injective
  change e.hom (e.inv
      (SimplexIntegrationCochain.smoothSimplexIntegrationCohomologyMap E X n
        (ManifoldDeRham.manifoldDeRhamFormClass E X n (ClosedPullback.manifoldClosedFormsPullback f hf n form)))) =
    e.hom (Functor.singularCohomologyPullback C g n
      (e'.inv (SimplexIntegrationCochain.smoothSimplexIntegrationCohomologyMap F Y n ωc)))
  rw [e.inv_hom_id_apply, ← ClosedPullback.manifoldDeRhamFormClass_pullback_apply]
  have hn := ConcreteCategory.congr_hom
    (SimplexIntegrationCochain.smoothSimplexIntegrationCohomologyMap_naturality f hf n) ωc
  change (SimplexIntegrationCochain.smoothSimplexIntegrationCohomologyMap E X n)
    (ManifoldDeRhamPullback.manifoldDeRhamCohomologyPullback f hf n ωc) =
      HomologicalComplex.homologyMap p n
        (SimplexIntegrationCochain.smoothSimplexIntegrationCohomologyMap F Y n ωc) at hn
  rw [hn]
  let ψ := SimplexIntegrationCochain.smoothSimplexIntegrationCohomologyMap F Y n ωc
  have hcomm := ConcreteCategory.congr_hom
    (congrArg (fun v => HomologicalComplex.homologyMap v n)
      (ManifoldSmoothFunctor.manifoldSmoothCochainRestriction_naturality C f hf)) (e'.inv ψ)
  change HomologicalComplex.homologyMap (Functor.singularPullback C g ≫ i) n (e'.inv ψ) =
    HomologicalComplex.homologyMap (i' ≫ p) n (e'.inv ψ) at hcomm
  rw [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp] at hcomm
  change e.hom (Functor.singularCohomologyPullback C g n (e'.inv ψ)) =
    HomologicalComplex.homologyMap p n (e'.hom (e'.inv ψ)) at hcomm
  rw [e'.inv_hom_id_apply] at hcomm
  exact hcomm.symm

theorem smoothClosedFormBettiClass_normalizedLogarithmicForm :
    smoothClosedFormBettiClass 1 normalizedLogarithmicForm = normalizedMeridianBettiClass := by
  unfold smoothClosedFormBettiClass normalizedMeridianBettiClass
  rw [SmoothSimplexClass.smoothSimplexIntegrationCohomologyMap_formClass]
  rfl

/-- A function whose restriction avoids zero, with the actual open
manifold structures on domain and codomain. -/
def logarithmicEquationRestriction (h : TopCat.of X ⟶ TopCat.of ℂ) (U : Opens X)
    (hU : Set.MapsTo h (U : Set X) ({0}ᶜ : Set ℂ)) : U → puncturedPlane :=
  fun x => ⟨h x.val, hU x.property⟩

/-- Whenever an actual smooth defining function maps a chosen open
complement into the punctured normal plane, its normalized logarithmic
differential has a rational Betti lift. Its boundary is the pullback of
the normal Thom class with the meridian normalization. -/
theorem normalizedLogarithmicEquation_has_Thom_boundary
    (h : TopCat.of X ⟶ TopCat.of ℂ) (U : Opens X)
    (hU : Set.MapsTo h (U : Set X) ({0}ᶜ : Set ℂ))
    (hSmooth : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (logarithmicEquationRestriction h U hU)) :
    ∃ u : Basic.singularCohomology Q (TopCat.of U) 1,
      RationalComplex.rationalToComplexCohomology (TopCat.of U) 1 u =
        smoothClosedFormBettiClass 1 (ClosedPullback.manifoldClosedFormsPullback
          (logarithmicEquationRestriction h U hU) hSmooth 1 normalizedLogarithmicForm) ∧
      RelativeSequence.relativeCohomologyConnecting Q (TopCat.of X) (U : Set X) 1 u =
        (-WindingResidue.Constructions.ExponentialCocycle.windingNormalCoefficient) •
          RelativeSequence.relativeSingularCohomologyMap Q h hU 2
            WindingResidue.Constructions.ExponentialCocycle.planeNormalClass := by
  obtain ⟨u,hu,hb,_⟩ := normalizedMeridianBettiClass_has_Thom_boundary
  let g := subspaceMap h hU
  refine ⟨Functor.singularCohomologyPullback Q g 1 u,?_,?_⟩
  · have hn := ConcreteCategory.congr_hom (RationalComplex.rationalToComplexCohomology_naturality g 1) u
    change RationalComplex.rationalToComplexCohomology (TopCat.of puncturedPlane) 1 u =
      normalizedMeridianBettiClass at hu
    change RationalComplex.rationalToComplexCohomology (TopCat.of U) 1
      (Functor.singularCohomologyPullback Q g 1 u) =
      Functor.singularCohomologyPullback C g 1
        (RationalComplex.rationalToComplexCohomology (TopCat.of puncturedPlane) 1 u) at hn
    rw [hn,hu,smoothClosedFormBettiClass_pullback _ hSmooth,
      smoothClosedFormBettiClass_normalizedLogarithmicForm]
    rfl
  · have hn := ConcreteCategory.congr_hom
      (RelativeSequence.relativeCohomologyConnecting_naturality Q h hU 1) u
    change RelativeSequence.relativeSingularCohomologyMap Q h hU 2
        (RelativeSequence.relativeCohomologyConnecting Q (TopCat.of ℂ) ({0}ᶜ : Set ℂ) 1 u) =
      RelativeSequence.relativeCohomologyConnecting Q (TopCat.of X) (U : Set X) 1
        (Functor.singularCohomologyPullback Q g 1 u) at hn
    rw [← hn,hb,map_smul]

#print axioms normalizedLogarithmicEquation_has_Thom_boundary

end
end MumfordUpstream.LogarithmicMeridian
