import MumfordUpstream.CyclicPeriodRotatedPrimitive
import MumfordUpstream.CyclicPeriodCanonicalPeriods

/-! The character of the first form on native singular cochains of the
unbranched curve, established on all continuous paths by subdivision. -/

namespace Mumford.CyclicPeriodField

open CategoryTheory Mumford.Cubic
open MumfordUpstream.CyclicPeriodCompactCurve
open OAI.AlgebraicTopology.Cohomology.Singular
open scoped Simplicial

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {b : CoverType} {p : IncidenceIndex → ℂ} {X : TopCat.{0}}
variable {R : Type} [CommRing R] [Module R ℂ]

/-- Evaluating a cocycle on a continuous path respects subdivision into native
singular edges. -/
theorem periodPathCocycleValue_finite_subdivide
    (j : unbranchedPeriodSpace b p ⟶ X)
    (c : Representatives.singularCocycles (ModuleCat.of R ℂ) X 1)
    (γ : TopCat.I ⟶ unbranchedPeriodSpace b p)
    (t : ℕ → unitInterval) (n : ℕ) (hzero : t 0 = 0) (hone : t (n+1) = 1) (ht : Monotone t) :
    periodPathCocycleValue j c γ =
      ∑ k ∈ Finset.range (n+1), periodPathCocycleValue j c (affineTimePath (t k) (t (k+1)) ≫ γ) := by
  obtain ⟨z,hz⟩ := singularPathEdge_finite_subdivide (R := R) (γ ≫ j) t n hzero hone ht
  let L := ChainDual.singularDegreewiseChainDualEquiv (ModuleCat.of R ℂ) X 1 c.val
  have hKill := Evaluation.cocycle_evaluation_boundary (TopCat.toSSet.obj X) (ModuleCat.of R ℂ) 1 2 c z
  change L ((Evaluation.singularScalarChains (R := R) X).d 2 1 z) = 0 at hKill
  rw [hz,map_sub,map_sum,sub_eq_zero] at hKill
  simpa only [periodPathCocycleValue, singularPathEdge, Category.assoc, L] using hKill.symm

/-- The inverse deck character holds on every continuous singular edge of the
actual unbranched curve. -/
theorem periodPathCocycleValue_deckRotate
    (ζ : ℂ) (hζ : ζ ^ b.coverDegree = 1)
    (j : unbranchedPeriodSpace b p ⟶ X)
    (c : Representatives.singularCocycles (ModuleCat.of R ℂ) X 1)
    (q : ℂ → ℂ) (hq : ∀ z ∉ Set.range p, DifferentiableAt ℂ q z)
    (hLocal : RestrictsToPeriodPrimitives j c q)
    (γ : TopCat.I ⟶ unbranchedPeriodSpace b p) :
    periodPathCocycleValue j c (γ ≫ unbranchedPeriodRotate b p ζ hζ) =
      ζ⁻¹ * periodPathCocycleValue j c γ := by
  have hCover (s : TopCat.I) : ∃ D : UnbranchedAnalyticDisk b p, γ s ∈ D.sheet := by
    obtain ⟨D,hD⟩ := exists_unbranchedAnalyticDisk_through b p (γ s)
    refine ⟨D,?_⟩
    rw [← hD]
    exact ⟨Metric.mem_ball_self D.radius_pos,rfl⟩
  obtain ⟨t,n,hZero,hOne,hMono,hSub⟩ :=
    exists_topPath_finite_subdivision_subordinate γ _ UnbranchedAnalyticDisk.isOpen_sheet hCover
  rw [periodPathCocycleValue_finite_subdivide j c (γ ≫ unbranchedPeriodRotate b p ζ hζ)
    t n hZero hOne hMono, periodPathCocycleValue_finite_subdivide j c γ t n hZero hOne hMono,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  obtain ⟨D,hD⟩ := hSub k (Finset.mem_range.mp hk)
  have hQ : DifferentiableOn ℂ q (Metric.ball D.center D.radius) := fun z hz =>
    (hq z (D.avoids_branches z hz)).differentiableWithinAt
  have hRoot : DifferentiableOn ℂ D.root (Metric.ball D.center D.radius) := fun z hz =>
    (D.root_analytic z hz).differentiableAt.differentiableWithinAt
  obtain ⟨F,hF⟩ := (hQ.div hRoot (fun z hz => D.root_ne_zero hz)).isExactOn_ball
  rw [← Category.assoc]
  exact periodPathCocycleValue_deckRotate_of_primitive ζ hζ j c q hLocal D F hF _ hD

private abbrev C := ModuleCat.of ℂ ℂ

private theorem evaluation_eq_pathValue (j : unbranchedPeriodSpace b p ⟶ X)
    (c : Representatives.singularCocycles C X 1) (γ : TopCat.I ⟶ unbranchedPeriodSpace b p) :
    Coefficients.simplicialEvaluation (TopCat.toSSet.obj (unbranchedPeriodSpace b p)) C
      (TopCat.toSSetObj₁Equiv.symm γ) ((Functor.singularPullback C j).f 1 c.val) =
      periodPathCocycleValue j c γ := by
  change Coefficients.simplicialEvaluation _ C (TopCat.toSSetObj₁Equiv.symm γ)
    ((Functor.simplicialPullback C (TopCat.toSSet.map j)).f 1 c.val) = _
  rw [Formulas.evaluation_pullback_apply C (TopCat.toSSet.map j)]
  change _ = ChainDual.degreewiseChainDualEquiv _ _ 1 c.val (ChainDual.simplexChain _ _)
  rw [ChainDual.degreewiseChainDualEquiv_simplex]
  rfl

/-- Pullback of the restricted cochain by the actual analytic deck
transformation is multiplication by the inverse character. -/
theorem periodPrimitives_restrictedCocycle_deckRotate
    (ζ : ℂ) (hζ : ζ ^ b.coverDegree = 1)
    (j : unbranchedPeriodSpace b p ⟶ X)
    (c : Representatives.singularCocycles C X 1)
    (q : ℂ → ℂ) (hq : ∀ z ∉ Set.range p, DifferentiableAt ℂ q z)
    (hLocal : RestrictsToPeriodPrimitives j c q) :
    RepresentativesNaturality.cochainCocycleMap
        (Functor.singularPullback C (unbranchedPeriodRotate b p ζ hζ ≫ j)) 1 c =
      ζ⁻¹ • RepresentativesNaturality.cochainCocycleMap (Functor.singularPullback C j) 1 c := by
  apply Subtype.ext
  apply (Coefficients.degreewiseFunctionIso (TopCat.toSSet.obj (unbranchedPeriodSpace b p))
    C 1).toLinearEquiv.injective
  funext σ
  obtain ⟨γ,rfl⟩ := TopCat.toSSetObj₁Equiv.symm.surjective σ
  let U := TopCat.toSSet.obj (unbranchedPeriodSpace b p)
  let s := TopCat.toSSetObj₁Equiv.symm γ
  change (Coefficients.degreewiseFunctionIso U C 1).hom
      ((Functor.singularPullback C (unbranchedPeriodRotate b p ζ hζ ≫ j)).f 1 c.val) s =
    (Coefficients.degreewiseFunctionIso U C 1).hom
      (ζ⁻¹ • (Functor.singularPullback C j).f 1 c.val) s
  rw [map_smul]
  change (Coefficients.degreewiseFunctionIso U C 1).hom
      ((Functor.singularPullback C (unbranchedPeriodRotate b p ζ hζ ≫ j)).f 1 c.val) s =
    ζ⁻¹ • (Coefficients.degreewiseFunctionIso U C 1).hom ((Functor.singularPullback C j).f 1 c.val) s
  have coordinate (f : unbranchedPeriodSpace b p ⟶ X) :
      (Coefficients.degreewiseFunctionIso U C 1).hom ((Functor.singularPullback C f).f 1 c.val) s =
        periodPathCocycleValue f c γ :=
    (Coefficients.degreewiseFunctionIso_hom_apply U C _ s).trans (evaluation_eq_pathValue f c γ)
  calc
    _ = periodPathCocycleValue (unbranchedPeriodRotate b p ζ hζ ≫ j) c γ := coordinate _
    _ = periodPathCocycleValue j c (γ ≫ unbranchedPeriodRotate b p ζ hζ) := by
      unfold periodPathCocycleValue
      rw [Category.assoc]
    _ = ζ⁻¹ • periodPathCocycleValue j c γ :=
      periodPathCocycleValue_deckRotate ζ hζ j c q hq hLocal γ
    _ = _ := congrArg (fun v : ℂ => ζ⁻¹ • v) (coordinate j).symm

#print axioms periodPathCocycleValue_deckRotate
#print axioms periodPrimitives_restrictedCocycle_deckRotate

end

end Mumford.CyclicPeriodField

namespace MumfordUpstream.CyclicPeriodCompactCurve

open CategoryTheory Mumford.Cubic Mumford.CyclicPeriodField
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicTopology.Cohomology.Singular

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable (b : CoverType) (p : IncidenceIndex → ℂ) (hp : Function.Injective p)

theorem compactPeriodVarietyPathInclusion_eq_unbranchedPeriodInclusion :
    compactPeriodVarietyPathInclusion b p hp = unbranchedPeriodInclusion b p hp := by
  apply TopCat.ext
  intro x
  exact compactPeriodPathInclusion_eq_pointMap b p hp x

/-- The native Betti class of a first-form cocycle transforms by the inverse
character after restriction to the actual unbranched covering curve. -/
theorem compactFirstCocycle_deck_restricts
    (c : Representatives.singularCocycles (ModuleCat.of ℂ ℂ)
      (schemePointSpace (compactPeriodVariety b p hp).toOver) 1)
    (hc : RestrictsToPeriodPrimitives (compactPeriodVarietyPathInclusion b p hp) c (fun _ => 1))
    (ζ : ℂ) (hζ : ζ^b.coverDegree = 1) :
    let α : compactPeriodBettiH1 b p hp := Representatives.singularClass (ModuleCat.of ℂ ℂ) _ 1 c
    compactPeriodBettiH1RestrictAnalytic b p hp ((compactPeriodBettiH1Deck b p hp ζ hζ).hom α) =
      ζ⁻¹ • compactPeriodBettiH1RestrictAnalytic b p hp α := by
  let C := ModuleCat.of ℂ ℂ
  let P := schemePointSpace (compactPeriodOver b p hp)
  let c' : Representatives.singularCocycles C P 1 := c
  let α : compactPeriodBettiH1 b p hp := Representatives.singularClass C P 1 c'
  have hc' : RestrictsToPeriodPrimitives (unbranchedPeriodInclusion b p hp) c' (fun _ => 1) := by
    rw [← compactPeriodVarietyPathInclusion_eq_unbranchedPeriodInclusion]
    exact hc
  change compactPeriodBettiH1RestrictAnalytic b p hp ((compactPeriodBettiH1Deck b p hp ζ hζ).hom α) = _
  have hNatural := ConcreteCategory.congr_hom (compactPeriodBettiH1Deck_restricts_analytic b p hp ζ hζ) α
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hNatural
  rw [hNatural]
  change Functor.singularCohomologyPullback C (unbranchedPeriodRotate b p ζ hζ) 1
      (Functor.singularCohomologyPullback C (unbranchedPeriodInclusion b p hp) 1 α) =
    ζ⁻¹ • Functor.singularCohomologyPullback C (unbranchedPeriodInclusion b p hp) 1 α
  rw [← ConcreteCategory.comp_apply, ← Functor.singularCohomologyPullback_comp]
  dsimp only [Functor.singularCohomologyPullback, α]
  rw [RepresentativesNaturality.cochainClass_naturality,
    RepresentativesNaturality.cochainClass_naturality,
    periodPrimitives_restrictedCocycle_deckRotate ζ hζ _ c' (fun _ => 1)
      (fun _ _ => differentiableAt_const _) hc', map_smul]

#print axioms compactPeriodVarietyPathInclusion_eq_unbranchedPeriodInclusion
#print axioms compactFirstCocycle_deck_restricts

end

end MumfordUpstream.CyclicPeriodCompactCurve
