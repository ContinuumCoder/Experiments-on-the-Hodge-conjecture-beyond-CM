import MumfordUpstream.LogarithmicEquationThom
import MumfordUpstream.RelativeConnectingCup
import MumfordUpstream.RelativeRationalComplex
import OAI.AlgebraicTopology.Kunneth.ProjectiveCupPurity
import OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.RationalCup

/-! The analytic logarithmic wedge with an extending differential form and
its relative cup-product residue. -/

namespace MumfordUpstream.LogarithmicMeridian

open CategoryTheory Set TopologicalSpace
open OAI.AlgebraicGeometry.HodgeConjecture.DegreeTwo
open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.RationalCup.CM.Construction
open OAI.AlgebraicGeometry.CycleClass.Geometric
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.DeRham.Comparison
open OAI.AlgebraicTopology.Kunneth
open OAI.AlgebraicTopology.Products
open OAI.Analysis.DifferentialForms.Manifold
open scoped ContDiff Manifold

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1350000

private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev C := ModuleCat.of ℂ ℂ

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

theorem smoothClosedFormBettiClass_wedge {p q : ℕ}
    (a : ManifoldDeRham.manifoldClosedForms E X p)
    (b : ManifoldDeRham.manifoldClosedForms E X q) :
    smoothClosedFormBettiClass (p + q) (ClosedManifoldWedge.Constructions.closedManifoldWedge a b) =
      CupCohomology.singularCohomologyCup (TopCat.of X) p q
        (smoothClosedFormBettiClass p a) (smoothClosedFormBettiClass q b) := by
  let e := GlobalSmoothComparison.manifoldSmoothCohomologyIso E X (p + q)
  let i := ManifoldSmooth.manifoldSmoothInclusion E X
  have hClass (n : ℕ) (a₀ : ManifoldDeRham.manifoldClosedForms E X n) :
      HomologicalComplex.homologyMap (Functor.simplicialPullback C i) n
        (smoothClosedFormBettiClass n a₀) =
      Representatives.cochainClass (ManifoldSmooth.manifoldSmoothCochains E C X) n
        (SmoothSimplexClass.smoothSimplexIntegrationCocycle E X n a₀) := by
    let e₀ := GlobalSmoothComparison.manifoldSmoothCohomologyIso E X n
    change e₀.hom (e₀.inv (SimplexIntegrationCochain.smoothSimplexIntegrationCohomologyMap E X n
      (ManifoldDeRham.manifoldDeRhamFormClass E X n a₀))) = _
    rw [e₀.inv_hom_id_apply, SmoothSimplexClass.smoothSimplexIntegrationCohomologyMap_formClass]
  apply e.toLinearEquiv.injective
  change HomologicalComplex.homologyMap (Functor.simplicialPullback C i) (p + q)
    (smoothClosedFormBettiClass (p + q) (ClosedManifoldWedge.Constructions.closedManifoldWedge a b)) =
    HomologicalComplex.homologyMap (Functor.simplicialPullback C i) (p + q)
      (CupCohomology.cohomologyCup (TopCat.toSSet.obj (TopCat.of X)) p q
        (smoothClosedFormBettiClass p a) (smoothClosedFormBettiClass q b))
  rw [ProjectiveCupPurity.Constructions.simplicialCohomologyCup_pullback, hClass, hClass, hClass]
  exact ManifoldIntegrationCup.Constructions.smoothSimplexIntegrationClass_wedge a b

theorem smoothClosedFormBettiClass_add {n : ℕ}
    (a b : ManifoldDeRham.manifoldClosedForms E X n) :
    smoothClosedFormBettiClass n (a+b) =
      smoothClosedFormBettiClass n a + smoothClosedFormBettiClass n b := by
  unfold smoothClosedFormBettiClass
  rw [map_add,map_add,map_add]

/-- An actual regular extending correction contributes zero to the
relative residue. This applies in particular to the regular term in
the decomposition along a smooth normal section. -/
theorem complexConnecting_smoothClosedFormBettiClass_add_regular (U : Opens X) (n : ℕ)
    (form : ManifoldDeRham.manifoldClosedForms E U n)
    (regular : ManifoldDeRham.manifoldClosedForms E X n) :
    RelativeSequence.relativeCohomologyConnecting C (TopCat.of X) (U : Set X) n
      (smoothClosedFormBettiClass (E := E) (X := ↥U) n (form + ClosedPullback.manifoldClosedFormsPullback
        (Subtype.val : U → X) (contMDiff_subtype_val (U := U)) n regular)) =
      RelativeSequence.relativeCohomologyConnecting C (TopCat.of X) (U : Set X) n
        (smoothClosedFormBettiClass (E := E) (X := ↥U) n form) := by
  rw [smoothClosedFormBettiClass_add, map_add, smoothClosedFormBettiClass_pullback]
  have h := ConcreteCategory.congr_hom
    (RelativeSequence.subspaceCohomologyRestriction_connecting C (TopCat.of X) (U : Set X) n)
    (smoothClosedFormBettiClass n regular)
  change RelativeSequence.relativeCohomologyConnecting C (TopCat.of X) (U : Set X) n
    (RelativeSequence.subspaceCohomologyRestriction C (TopCat.of X) (U : Set X) n
      (smoothClosedFormBettiClass n regular)) = 0 at h
  let j := LocalHomology.Cycles.subspaceInclusion (TopCat.of X) (U : Set X)
  change _ + RelativeSequence.relativeCohomologyConnecting C (TopCat.of X) (U : Set X) n
    (Functor.singularCohomologyPullback C j n (smoothClosedFormBettiClass n regular)) = _
  rw [h,add_zero]

/-- On the open complement of a local equation, the logarithmic wedge
with an ambient closed form with rational Betti class has a rational
Betti lift. Its boundary is the normal Thom class cupped on the right
with the original ambient class. -/
theorem normalizedLogarithmicWedge_has_Thom_boundary
    (h : TopCat.of X ⟶ TopCat.of ℂ) (U : Opens X)
    (hU : Set.MapsTo h (U : Set X) ({0}ᶜ : Set ℂ))
    (hSmooth : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (logarithmicEquationRestriction h U hU))
    (q : ℕ) (form : ManifoldDeRham.manifoldClosedForms E X q)
    (v : Basic.singularCohomology Q (TopCat.of X) q)
    (hv : RationalComplex.rationalToComplexCohomology (TopCat.of X) q v =
      smoothClosedFormBettiClass q form) :
    ∃ u : Basic.singularCohomology Q (TopCat.of U) (1 + q),
      RationalComplex.rationalToComplexCohomology (TopCat.of U) (1 + q) u =
        smoothClosedFormBettiClass (1 + q) (ClosedManifoldWedge.Constructions.closedManifoldWedge
          (ClosedPullback.manifoldClosedFormsPullback
            (logarithmicEquationRestriction h U hU) hSmooth 1 normalizedLogarithmicForm)
          (ClosedPullback.manifoldClosedFormsPullback
            (Subtype.val : U → X) contMDiff_subtype_val q form)) ∧
      RelativeSequence.relativeCohomologyConnecting Q (TopCat.of X) (U : Set X) (1 + q) u =
        RelativeCupCohomology.Cycles.relativeCohomologyCast Q (TopCat.of X) (U : Set X)
          (by omega : (1 + 1) + q = 1 + q + 1)
          (RelativeCupCohomology.Cycles.relativeAbsoluteCohomologyCup (TopCat.of X) (U : Set X) 2 q
            ((-WindingResidue.Constructions.ExponentialCocycle.windingNormalCoefficient) •
              RelativeSequence.relativeSingularCohomologyMap Q h hU 2
                WindingResidue.Constructions.ExponentialCocycle.planeNormalClass) v) := by
  obtain ⟨u,hu,hd⟩ := normalizedLogarithmicEquation_has_Thom_boundary h U hU hSmooth
  let j := LocalHomology.Cycles.subspaceInclusion (TopCat.of X) (U : Set X)
  let v' := RelativeSequence.subspaceCohomologyRestriction Q (TopCat.of X) (U : Set X) q v
  refine ⟨CupCohomology.singularCohomologyCup (TopCat.of U) 1 q u v',?_,?_⟩
  · have hRes := ConcreteCategory.congr_hom (RationalComplex.rationalToComplexCohomology_naturality j q) v
    change RationalComplex.rationalToComplexCohomology (TopCat.of U) q v' =
      Functor.singularCohomologyPullback C j q
        (RationalComplex.rationalToComplexCohomology (TopCat.of X) q v) at hRes
    rw [rationalToComplexCohomology_cup,hu,hRes,hv,smoothClosedFormBettiClass_wedge,
      smoothClosedFormBettiClass_pullback (Subtype.val : U → X) contMDiff_subtype_val]
    rfl
  · refine (relativeConnecting_cup_restrict (TopCat.of X) (U : Set X) 1 q u v).trans ?_
    change RelativeSequence.relativeCohomologyConnecting Q (TopCat.of X) (U : Set X) 1 u =
      (-WindingResidue.Constructions.ExponentialCocycle.windingNormalCoefficient) •
        RelativeSequence.relativeSingularCohomologyMap Q h hU 2
          WindingResidue.Constructions.ExponentialCocycle.planeNormalClass at hd
    rw [hd]

#print axioms normalizedLogarithmicWedge_has_Thom_boundary

/-- The complex residue formula holds for every extending closed form.
Only the normalized normal factor is obtained by changing rational
coefficients. -/
theorem normalizedLogarithmicWedge_complex_Thom_boundary
    (h : TopCat.of X ⟶ TopCat.of ℂ) (U : Opens X)
    (hU : Set.MapsTo h (U : Set X) ({0}ᶜ : Set ℂ))
    (hSmooth : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (logarithmicEquationRestriction h U hU))
    (q : ℕ) (form : ManifoldDeRham.manifoldClosedForms E X q) :
    RelativeSequence.relativeCohomologyConnecting C (TopCat.of X) (U : Set X) (1 + q)
      (smoothClosedFormBettiClass (E := E) (X := ↥U) (1 + q) (ClosedManifoldWedge.Constructions.closedManifoldWedge
        (ClosedPullback.manifoldClosedFormsPullback
          (logarithmicEquationRestriction h U hU) hSmooth 1 normalizedLogarithmicForm)
        (ClosedPullback.manifoldClosedFormsPullback
          (Subtype.val : U → X) (contMDiff_subtype_val (U := U)) q form))) =
      RelativeCupCohomology.Cycles.relativeCohomologyCast C (TopCat.of X) (U : Set X)
        (by omega : (1 + 1) + q = 1 + q + 1)
        (RelativeCupCohomology.Cycles.relativeAbsoluteCohomologyCup (R := ℂ) (TopCat.of X) (U : Set X) 2 q
          (rationalToComplexRelativeCohomology (TopCat.of X) (U : Set X) 2
            ((-WindingResidue.Constructions.ExponentialCocycle.windingNormalCoefficient) •
              RelativeSequence.relativeSingularCohomologyMap Q h hU 2
                WindingResidue.Constructions.ExponentialCocycle.planeNormalClass))
          (smoothClosedFormBettiClass q form)) := by
  obtain ⟨u,hu,hd⟩ := normalizedLogarithmicEquation_has_Thom_boundary h U hU hSmooth
  let r := RelativeSequence.subspaceCohomologyRestriction C (TopCat.of X) (U : Set X) q
  have hRestrict :
      smoothClosedFormBettiClass q (ClosedPullback.manifoldClosedFormsPullback
        (Subtype.val : U → X) (contMDiff_subtype_val (U := U)) q form) = r (smoothClosedFormBettiClass q form) :=
    smoothClosedFormBettiClass_pullback (Subtype.val : U → X) (contMDiff_subtype_val (U := U)) q form
  rw [smoothClosedFormBettiClass_wedge,← hu,hRestrict]
  refine (relativeConnecting_cup_restrict (F := ℂ) (TopCat.of X) (U : Set X) 1 q
    (RationalComplex.rationalToComplexCohomology (TopCat.of U) 1 u) (smoothClosedFormBettiClass q form)).trans ?_
  change RelativeSequence.relativeCohomologyConnecting Q (TopCat.of X) (U : Set X) 1 u =
    (-WindingResidue.Constructions.ExponentialCocycle.windingNormalCoefficient) •
      RelativeSequence.relativeSingularCohomologyMap Q h hU 2
        WindingResidue.Constructions.ExponentialCocycle.planeNormalClass at hd
  have hc : rationalToComplexRelativeCohomology (TopCat.of X) (U : Set X) 2
      (RelativeSequence.relativeCohomologyConnecting Q (TopCat.of X) (U : Set X) 1 u) =
    RelativeSequence.relativeCohomologyConnecting C (TopCat.of X) (U : Set X) 1
      (RationalComplex.rationalToComplexCohomology (TopCat.of U) 1 u) :=
    rationalToComplexRelativeCohomology_connecting (TopCat.of X) (U : Set X) 1 u
  rw [← hc,hd]

#print axioms normalizedLogarithmicWedge_complex_Thom_boundary
#print axioms complexConnecting_smoothClosedFormBettiClass_add_regular

end
end MumfordUpstream.LogarithmicMeridian
