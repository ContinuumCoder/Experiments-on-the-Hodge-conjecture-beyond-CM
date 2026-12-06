import MumfordUpstream.BettiPushforwardOpen
import MumfordUpstream.CurveCorrespondenceSupport
import OAI.AlgebraicTopology.Kunneth.CupPullbackSingular

/-! # The actual compact curve correspondence on the smooth open -/

namespace MumfordUpstream.CurveCorrespondenceOpen

open CategoryTheory TopologicalSpace
open Mumford.Betti MumfordUpstream.BettiPushforwardOpen
open OAI.AlgebraicTopology
open OAI.AlgebraicTopology.Cohomology.Singular OAI.AlgebraicTopology.Products.CupCohomology
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000

private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev top (X : Variety) := TopCat.of X.analyticSpace
private abbrev H (X : TopCat.{0}) (n : ℕ) := Basic.singularCohomology Q X n

variable {C X : Variety} (Z : CurveCorrespondence C X) (V : Opens (top X))

private abbrev W := (Opens.map (pointsMap Z.second)).obj V

/-- The actual kernel class restricted to the inverse image of the open. -/
def openCurveKernel : H (TopCat.of (W Z V)) 6 :=
  Functor.singularCohomologyPullback Q (W Z V).inclusion' 6 (Z.product.rationalCycleClass 3 Z.cycle)

/-- The actual action on the open is cup with the restricted kernel,
followed by the proper second projection of the compact curve product. -/
def openCurveAction (a : C.rationalCohomology 1) : H (TopCat.of V) 5 :=
  openPushforward Z.second V (inverseImageOpenMap_isProperMap_of_compact (pointsMap Z.second) V)
    7 5 5 (by simp [Z.productDimension]) (by simp [Z.targetDimension])
    (singularCohomologyCup (R := ℚ) (TopCat.of (W Z V)) 1 6
      (Functor.singularCohomologyPullback Q ((W Z V).inclusion' ≫ pointsMap Z.first) 1 a)
      (openCurveKernel Z V))

/-- The compact algebraic correspondence's action restricts exactly to
the ordinary cup-and-proper-pushforward action on the smooth open. -/
theorem curveForward_restrict_eq_openAction (a : C.rationalCohomology 1) :
    Functor.singularCohomologyPullback Q V.inclusion' 5 (Z.forward a) = openCurveAction Z V a := by
  let T := top Z.product
  let P := pointsMap Z.second
  let j := (W Z V).inclusion'
  let z := Z.product.rationalCycleClass 3 Z.cycle
  let x := pullback Z.first 1 a
  let u := singularCohomologyCup (R := ℚ) T 1 6 x z
  let hp : 7 + 5 = 2 * Z.product.complexDimension := by simp [Z.productDimension]
  let hq : 5 + 5 = 2 * X.complexDimension := by simp [Z.targetDimension]
  let hP : IsProperMap P := P.hom.continuous.isProperMap
  let hV := inverseImageOpenMap_isProperMap_of_compact P V
  have hc := restrict_pushforward_eq_openPushforward Z.second V hP hV 7 5 5 hp hq u
  change Functor.singularCohomologyPullback Q V.inclusion' 5 (pushforward Z.second 7 5 5 hp hq u) = _
  rw [hc]
  have hc := Kunneth.CupPullbackSingular.Construction.CupPullback.singularCohomologyCup_pullback j 1 6 x z
  change Functor.singularCohomologyPullback Q j 7 u =
    singularCohomologyCup (R := ℚ) (TopCat.of (W Z V)) 1 6
      (Functor.singularCohomologyPullback Q j 1 x) (openCurveKernel Z V) at hc
  rw [hc]
  have hd : Functor.singularCohomologyPullback Q j 1 x =
      Functor.singularCohomologyPullback Q (j ≫ pointsMap Z.first) 1 a := by
    have c := Functor.singularCohomologyPullback_comp Q j (pointsMap Z.first) 1
    exact ConcreteCategory.congr_hom c.symm a
  rw [hd]
  rfl

#print axioms curveForward_restrict_eq_openAction

end

end MumfordUpstream.CurveCorrespondenceOpen
