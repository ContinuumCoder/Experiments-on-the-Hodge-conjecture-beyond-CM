import MumfordUpstream.CyclicPeriodCupSignature
import OAI.AlgebraicTopology.Kunneth.CupPullbackSingular

/-! For a compact curve the degree-one pairing uses only its ordinary
cup product and coefficient conjugation. Both commute with a marking. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open CategoryTheory Mumford.Cubic Mumford.CyclicPeriodField
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.IntegralProjective
open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison
open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.KahlerTopTrace.CM.Construction
open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.BettiConjugation.CM.Construction
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Products.CupCohomology
open OAI.AlgebraicTopology.Products.CupCohomologyAlgebra
open OAI.AlgebraicTopology.Kunneth.CupPullbackSingular.Construction.CupPullback

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

private abbrev C := ModuleCat.of ℂ ℂ

theorem complexH1TopCup_at_zero (V : IntegralProjectiveVariety) (x y : V.complexCohomology 1) :
    TopCup.CM.Construction.complexH1TopCup V 0 x y =
      singularCohomologyCup (R := ℂ) (schemePointSpace V.toOver) 1 1 x y := by
  let T := schemePointSpace V.toOver
  have hUnit := RationalCupUnit.CM.Construction.rationalToComplexCohomology_unit T
  change V.rationalCohomologyInclusion 0 (Powers.CM.Construction.fubiniStudyPowerQ V 0) =
    cohomologyCupUnit (R := ℂ) (TopCat.toSSet.obj T) at hUnit
  let z := singularCohomologyCup (R := ℂ) T 1 1 x y
  change singularCohomologyCup (R := ℂ) T 2 0 z
    (V.rationalCohomologyInclusion 0 (Powers.CM.Construction.fubiniStudyPowerQ V 0)) = z
  rw [hUnit]
  exact cohomologyCup_cupUnit (TopCat.toSSet.obj T) z

theorem conjugateBettiH1_of_continuous_pullback (V W : IntegralProjectiveVariety)
    (f : schemePointSpace V.toOver ⟶ schemePointSpace W.toOver) (x : W.complexCohomology 1) :
    conjugateBettiH1 V (Functor.singularCohomologyPullback C f 1 x) =
      Functor.singularCohomologyPullback C f 1 (conjugateBettiH1 W x) :=
  CochainConjugation.CM.Construction.conjugateSimplicialH1_pullback (TopCat.toSSet.map f) x

theorem compactPeriodCupForm_pullback_scaled (b : CoverType)
    {p q : IncidenceIndex → ℂ} (hp : Function.Injective p) (hq : Function.Injective q)
    (f : schemePointSpace (compactPeriodOver b p hp) ⟶ schemePointSpace (compactPeriodOver b q hq))
    (r : ℝ)
    (hTrace : ∀ y : (compactPeriodVariety b q hq).complexCohomology 2,
      fubiniStudyTopTrace (compactPeriodVariety b p hp) 0 (Functor.singularCohomologyPullback C f 2 y) =
        (r : ℂ) * fubiniStudyTopTrace (compactPeriodVariety b q hq) 0 y)
    (x y : compactPeriodBettiH1 b q hq) :
    compactPeriodCupForm b p hp (Functor.singularCohomologyPullback C f 1 x)
      (Functor.singularCohomologyPullback C f 1 y) =
        (r : ℂ) * compactPeriodCupForm b q hq x y := by
  let V := compactPeriodVariety b p hp
  let W := compactPeriodVariety b q hq
  let F := Functor.singularCohomologyPullback C f 1
  change Complex.I * fubiniStudyTopTrace V 0
      (TopCup.CM.Construction.complexH1TopCup V 0 (F x) (conjugateBettiH1 V (F y))) =
    (r : ℂ) * (Complex.I * fubiniStudyTopTrace W 0
      (TopCup.CM.Construction.complexH1TopCup W 0 x (conjugateBettiH1 W y)))
  have hJ : conjugateBettiH1 V (F y) = F (conjugateBettiH1 W y) :=
    conjugateBettiH1_of_continuous_pullback V W f y
  have hCup : singularCohomologyCup (R := ℂ) (schemePointSpace V.toOver) 1 1 (F x) (F (conjugateBettiH1 W y)) =
      Functor.singularCohomologyPullback C f 2
        (singularCohomologyCup (R := ℂ) (schemePointSpace W.toOver) 1 1 x (conjugateBettiH1 W y)) :=
    (singularCohomologyCup_pullback (R := ℂ) f 1 1 x (conjugateBettiH1 W y)).symm
  rw [hJ, complexH1TopCup_at_zero, complexH1TopCup_at_zero, hCup, hTrace]
  ring

#print axioms compactPeriodCupForm_pullback_scaled

end

end MumfordUpstream.CyclicPeriodCompactCurve
