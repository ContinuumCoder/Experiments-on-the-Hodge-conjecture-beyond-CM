import MumfordUpstream.CyclicPeriodPrimitiveDeckField
import MumfordUpstream.CyclicPeriodPrimitiveNormClass
import MumfordUpstream.CyclicPeriodCupNaturality
import MumfordUpstream.CyclicPeriodDeckOrientation
import MumfordUpstream.CyclicPeriodConnected
import OAI.AlgebraicGeometry.HodgeConjecture.TopTrace

/-! The literal rational cup pairing of the compact curve, restricted to
the primitive projector image, and the adjoint of its deck generator. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open CategoryTheory Module Mumford.Cubic Mumford.CyclicPeriodField
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicGeometry.Albanese.HodgeComparisonIs.CM.Construction
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.HodgeConjecture.TopTrace.CM.SurfaceConstruction
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.EvaluationNaturality
open OAI.AlgebraicTopology.Products.CupCohomology
open OAI.AlgebraicTopology.Products.CupCohomologyAlgebra
open OAI.AlgebraicTopology.Kunneth.CupPullbackSingular.Construction.CupPullback

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

variable (b : CoverType) (p : IncidenceIndex → ℂ) (hp : Function.Injective p)

private abbrev V := compactPeriodVariety b p hp
private abbrev X := schemePointSpace (V b p hp).toOver

theorem compactPeriodRationalH2_finrank (b : CoverType) (p : IncidenceIndex → ℂ) (hp : Function.Injective p) :
    finrank ℚ ((V b p hp).rationalCohomology 2) = 1 := by
  let C := V b p hp
  let : PathConnectedSpace C.analyticSpace := compactPeriodPoints_pathConnectedSpace b p hp
  have h := rationalTop_finrank C
  rw [show C.complexDimension = 1 from compactPeriod_complexDimension b p hp] at h
  exact h

theorem compactPeriodRationalTopTrace_injective (b : CoverType) (p : IncidenceIndex → ℂ)
    (hp : Function.Injective p) : Function.Injective (compactPeriodRationalTopTrace b p hp) := by
  let C := V b p hp
  let : PathConnectedSpace C.analyticSpace := compactPeriodPoints_pathConnectedSpace b p hp
  let hd : 2 = 2 * C.complexDimension := by rw [show C.complexDimension = 1 from compactPeriod_complexDimension b p hp]
  have evaluate_eq (n : ℕ) (h : n = 2 * C.complexDimension) (u : C.rationalCohomology n) :
      Evaluation.singularEvaluation (ModuleCat.of ℚ ℚ) (X b p hp) n u
        (Mumford.Betti.rationalFundamental C n h) =
      rationalTopEvaluation C
        (cohomologyCast (TopCat.toSSet.obj (X b p hp)) (ModuleCat.of ℚ ℚ) h u) := by
    subst n
    rfl
  have hTop : compactPeriodRationalTopTrace b p hp = (rationalTopEvaluation C).comp
      (cohomologyCast (TopCat.toSSet.obj (X b p hp)) (ModuleCat.of ℚ ℚ) hd) :=
    LinearMap.ext (evaluate_eq 2 hd)
  rw [hTop]
  apply (rationalTopEvaluation_injective C).comp
  have hCast {d : ℕ} (he : 2 = d) : Function.Injective
      (cohomologyCast (TopCat.toSSet.obj (X b p hp)) (ModuleCat.of ℚ ℚ) he) := by
    subst d
    exact Function.injective_id
  exact hCast hd

variable (ζ : ℂ) (hζ : ζ ^ b.coverDegree = 1)

private abbrev f := schemeComplexPointsFunctor.map (compactPeriodDeckOver b p hp ζ hζ).hom
private abbrev P := compactPeriodRationalPrimitiveProjector b p hp ζ hζ
private abbrev D := compactPeriodPrimitiveDeck b p hp ζ hζ

/-- Pullback by the deck transformation fixes the rational top Betti group by
naturality of evaluation on the complex orientation class. -/
theorem compactPeriodRationalH2_deck_id (v : (V b p hp).rationalCohomology 2) :
    Functor.singularCohomologyPullback (ModuleCat.of ℚ ℚ) (f b p hp ζ hζ) 2 v = v := by
  apply compactPeriodRationalTopTrace_injective b p hp
  let C := V b p hp
  let z := Mumford.Betti.rationalFundamental C 2 (by rw [compactPeriod_complexDimension])
  have h := singularEvaluation_naturality (ModuleCat.of ℚ ℚ) (f b p hp ζ hζ) 2 v z
  rw [compactPeriodRationalFundamental_deck b p hp ζ hζ 2 _] at h
  exact h

/-- The deck action on complex top cohomology is the coefficient extension
of its action on rational top cohomology. -/
theorem compactPeriodComplexH2_deck_id (v : (V b p hp).complexCohomology 2) :
    Functor.singularCohomologyPullback (ModuleCat.of ℂ ℂ) (f b p hp ζ hζ) 2 v = v := by
  let C := V b p hp
  let e := bettiComplexificationEquiv C 2
  let g := (compactPeriodDeckOver b p hp ζ hζ).hom
  let T := (schemeBettiMap (ModuleCat.of ℚ ℚ) 2 g).hom
  have hT : T = LinearMap.id :=
    LinearMap.ext (compactPeriodRationalH2_deck_id b p hp ζ hζ)
  obtain ⟨w, rfl⟩ := e.surjective v
  have h := complexification_pullback (V := C) (W := C) g 2 w
  change e (T.baseChange ℂ w) =
    Functor.singularCohomologyPullback (ModuleCat.of ℂ ℂ) (f b p hp ζ hζ) 2 (e w) at h
  rw [hT, LinearMap.baseChange_id, LinearMap.id_apply] at h
  exact h.symm

/-- Poincaré evaluation of the ordinary cup product of two classes in
the very same rational primitive projector image. -/
def compactPrimitiveRationalCup : LinearMap.BilinForm ℚ (P b p hp ζ hζ).range :=
  (compactPeriodRationalCup b p hp).compl₁₂
    (P b p hp ζ hζ).range.subtype (P b p hp ζ hζ).range.subtype

theorem compactPeriodRationalCup_deck (x y : (V b p hp).rationalCohomology 1) :
    compactPeriodRationalCup b p hp (compactPeriodRationalDeck b p hp ζ hζ x)
      (compactPeriodRationalDeck b p hp ζ hζ y) = compactPeriodRationalCup b p hp x y :=
  compactPeriodRationalCup_deck_pullback b p hp ζ hζ x y

theorem compactPrimitiveRationalCup_deck (x y : (P b p hp ζ hζ).range) :
    compactPrimitiveRationalCup b p hp ζ hζ (D b p hp ζ hζ x) (D b p hp ζ hζ y) =
      compactPrimitiveRationalCup b p hp ζ hζ x y :=
  compactPeriodRationalCup_deck b p hp ζ hζ x.val y.val

#print axioms compactPeriodComplexH2_deck_id
#print axioms compactPeriodRationalH2_deck_id
#print axioms compactPrimitiveRationalCup_deck

end

end MumfordUpstream.CyclicPeriodCompactCurve
