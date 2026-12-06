import MumfordUpstream.CyclicPeriodRationalCup
import MumfordUpstream.CyclicPeriodCompactBettiDeck
import OAI.AlgebraicGeometry.ComplexPoints.Analytic.IntrinsicSchemeDiffeomorph
import OAI.AlgebraicTopology.Duality.Poincare.ComplexCapDiffeomorphism
import OAI.AlgebraicTopology.Kunneth.CupPullbackSingular

/-! The algebraic deck automorphisms preserve the ordinary orientation class. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open AlgebraicGeometry CategoryTheory TopologicalSpace Mumford.Cubic Mumford.CyclicPeriodField
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicGeometry.ComplexPoints.Analytic
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.CycleClass.Geometric.CompactManifoldFundamental.Cycles
open OAI.AlgebraicGeometry.CycleClass.Geometric.LocalHomology.Cycles
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.EvaluationNaturality
open OAI.AlgebraicTopology.Duality.Poincare
open OAI.AlgebraicTopology.Products.CupCohomology
open OAI.AlgebraicTopology.Kunneth.CupPullbackSingular.Construction.CupPullback
open scoped Manifold

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

private theorem ordinaryFundamental_map {d : ℕ} {M : Type}
    [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace (Fin d → ℂ) M]
    [IsManifold 𝓘(ℂ, Fin d → ℂ) 1 M]
    (e : Diffeomorph 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) M M 1)
    (n : ℕ) (hn : n = 2 * d) :
    HomologicalComplex.homologyMap (integralSingularChainFunctor.map
      (TopCat.isoOfHomeo e.toHomeomorph).hom) n
      (CompactMeaning.complexFundamentalClassInDegree d n hn) =
      CompactMeaning.complexFundamentalClassInDegree d n hn := by
  let X := TopCat.of M
  let U : Set X := Set.univ
  let f : X ⟶ X := (TopCat.isoOfHomeo e.toHomeomorph).hom
  let h : ∀ x : X, x ∈ U ↔ f x ∈ U := fun _ => Iff.rfl
  let hm : Set.MapsTo f Uᶜ Uᶜ := fun x hx => (not_congr (h x)).mp hx
  let j := wholeSpaceSupportHomologyIso X n
  let z := CompactMeaning.complexFundamentalClassInDegree d (M := M) n hn
  have hRel := ComplexCapDiffeomorphism.complexCompactClassInDegree_diffeomorph
    d e n hn ⊤ ⊤ h
  rw [← CompactMeaning.complexFundamentalClassInDegree_projection d n hn] at hRel
  change relativeSingularHomologyMap f hm n
    (HomologicalComplex.homologyMap (relativeChainProjection X Uᶜ) n z) =
      HomologicalComplex.homologyMap (relativeChainProjection X Uᶜ) n z at hRel
  apply (ConcreteCategory.bijective_of_isIso j.inv).injective
  rw [show j.inv = HomologicalComplex.homologyMap (relativeChainProjection X Uᶜ) n from
    wholeSpaceSupportHomologyIso_inv X n]
  change HomologicalComplex.homologyMap (relativeChainProjection X Uᶜ) n
    (HomologicalComplex.homologyMap (integralSingularChainFunctor.map f) n z) = _
  rw [← ConcreteCategory.comp_apply, ← HomologicalComplex.homologyMap_comp,
    ← relativeChainProjection_naturality f hm,
    HomologicalComplex.homologyMap_comp, ConcreteCategory.comp_apply]
  exact hRel

variable (b : CoverType) (p : IncidenceIndex → ℂ) (hp : Function.Injective p)
variable (ζ : ℂ) (hζ : ζ ^ b.coverDegree = 1)

private abbrev V := compactPeriodVariety b p hp
private abbrev f := schemeComplexPointsFunctor.map (compactPeriodDeckOver b p hp ζ hζ).hom

private def deckDiffeomorph :
    Diffeomorph (𝓘(ℂ, (V b p hp).analyticModel)) (𝓘(ℂ, (V b p hp).analyticModel))
      (V b p hp).analyticSpace (V b p hp).analyticSpace 1 := by
  let C := V b p hp
  let : IsIntegral C.toOver.left := C.property
  let : Smooth C.toOver.hom := C.presentation.smooth
  let g : C.toOver ≅ C.toOver := compactPeriodDeckOver b p hp ζ hζ
  exact IntrinsicSchemeDiffeomorph.nativeSchemeDiffeomorph g 1

/-- The genuine deck map fixes the ordinary rational fundamental class. -/
theorem compactPeriodRationalFundamental_deck (n : ℕ)
    (hn : n = 2 * (V b p hp).complexDimension) :
    singularHomologyPushforward (R := ℚ) (f b p hp ζ hζ) n
      (Mumford.Betti.rationalFundamental (V b p hp) n hn) =
      Mumford.Betti.rationalFundamental (V b p hp) n hn := by
  let X := TopCat.of (V b p hp).analyticSpace
  let f : X ⟶ X := f b p hp ζ hζ
  let e := deckDiffeomorph b p hp ζ hζ
  have hf : (TopCat.isoOfHomeo e.toHomeomorph).hom = f := by
    ext x
    rfl
  have hInt := ordinaryFundamental_map e n hn
  rw [hf] at hInt
  unfold Mumford.Betti.rationalFundamental
  change HomologicalComplex.homologyMap (singularScalarChainMap (R := ℚ) f) n
    (IntegralHomologyCoefficients.integralToScalarSingularHomology (R := ℚ) X n _) = _
  rw [IntegralHomologyCoefficients.integralToScalarSingularHomology_naturality]
  exact congrArg (IntegralHomologyCoefficients.integralToScalarSingularHomology (R := ℚ) X n) hInt

theorem compactPeriodRationalCup_deck_pullback (x y : (V b p hp).rationalCohomology 1) :
    compactPeriodRationalCup b p hp
      (Functor.singularCohomologyPullback (ModuleCat.of ℚ ℚ) (f b p hp ζ hζ) 1 x)
      (Functor.singularCohomologyPullback (ModuleCat.of ℚ ℚ) (f b p hp ζ hζ) 1 y) =
      compactPeriodRationalCup b p hp x y := by
  let C := V b p hp
  let X := schemePointSpace C.toOver
  let g : X ⟶ X := f b p hp ζ hζ
  let F := Functor.singularCohomologyPullback (ModuleCat.of ℚ ℚ) g 1
  let U := singularCohomologyCup (R := ℚ) X 1 1
  let z := Mumford.Betti.rationalFundamental C 2 (by rw [compactPeriod_complexDimension])
  have hCup := singularCohomologyCup_pullback (R := ℚ) g 1 1 x y
  have h := singularEvaluation_naturality (ModuleCat.of ℚ ℚ) g 2 (U x y) z
  have hz : singularHomologyPushforward (R := ℚ) g 2 z = z :=
    compactPeriodRationalFundamental_deck b p hp ζ hζ 2 _
  rw [hz] at h
  change Evaluation.singularEvaluation (ModuleCat.of ℚ ℚ) X 2 (U (F x) (F y)) z =
    Evaluation.singularEvaluation (ModuleCat.of ℚ ℚ) X 2 (U x y) z
  rw [← hCup]
  exact h

#print axioms compactPeriodRationalFundamental_deck
#print axioms compactPeriodRationalCup_deck_pullback

end

end MumfordUpstream.CyclicPeriodCompactCurve
