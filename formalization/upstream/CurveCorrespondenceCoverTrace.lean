import MumfordUpstream.CurveCorrespondenceCompactification
import MumfordUpstream.FiniteCoverProjectivePushforward
import OAI.AlgebraicTopology.Kunneth.CupPullbackSingular

/-! # The literal compact curve correspondence on the smooth covering locus -/

namespace MumfordUpstream.CurveCorrespondenceCoverTrace

open CategoryTheory TopologicalSpace AlgebraicGeometry
open Mumford.Betti MumfordUpstream.RelativeSupportPullback
open MumfordUpstream.CurveCorrespondenceCompactification
open MumfordUpstream.FiniteCoverCochainTrace MumfordUpstream.FiniteCoverProjectivePushforward
open MumfordUpstream.BettiPushforwardOpen
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open OAI.AlgebraicGeometry.Cycles.Functoriality
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Products.CupCohomology
open scoped Manifold ContDiff

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000

private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev top (T : Variety) := TopCat.of T.analyticSpace

variable {C X R : Variety} (Z : CurveCorrespondence C X) (f : R.toOver ⟶ Z.product.toOver)
  (V : Opens (top X))

private abbrev u := (Opens.map (pointsMap (f ≫ Z.second))).obj V
private abbrev p := inverseImageOpenMap (pointsMap (f ≫ Z.second)) V
private abbrev hp := inverseImageOpenMap_isProperMap_of_compact (pointsMap (f ≫ Z.second)) V

/-- Restriction of the compact horizontal correspondence to the smooth locus
is exactly pullback from its curve, cup with the restricted surface cycle,
and the actual trace on the finite covering. -/
theorem compact_action_restrict_eq_cover_trace [PathConnectedSpace (u Z f V)]
    (hR : R.complexDimension = 5) (hf : IsProper f.left)
    (hl : IsLocalDiffeomorph 𝓘(ℂ, Fin R.complexDimension → ℂ) 𝓘(ℂ, Fin X.complexDimension → ℂ) ω (p Z f V))
    (D : RationalDimensionCycle R 2)
    (hD : Z.cycle = UnitCap.cyclePushforward f hf 2 3 (by simp [Z.productDimension, hR]) D)
    (a : C.rationalCohomology 1) :
    Functor.singularCohomologyPullback Q V.inclusion' 5 (Z.forward a) =
      HomologicalComplex.homologyMap (trace (coverOfProperAnalytic (p Z f V) (hp Z f V) hl)) 5
        (singularCohomologyCup (R := ℚ) (TopCat.of (u Z f V)) 1 4
          (Functor.singularCohomologyPullback Q ((u Z f V).inclusion' ≫ pointsMap (f ≫ Z.first)) 1 a)
          (Functor.singularCohomologyPullback Q (u Z f V).inclusion' 4 (R.rationalCycleClass 2 D))) := by
  let j := (u Z f V).inclusion'
  let c := R.rationalCycleClass 2 D
  let x := pullback (f ≫ Z.first) 1 a
  rw [compact_action_of_proper_cycle_push Z hR f hf D hD,
    restrict_pushforward_eq_coverTrace (f ≫ Z.second) V (hR.trans Z.targetDimension.symm) hl]
  have hcup := OAI.AlgebraicTopology.Kunneth.CupPullbackSingular.Construction.CupPullback.singularCohomologyCup_pullback
    j 1 4 x c
  rw [hcup]
  have hx : Functor.singularCohomologyPullback Q j 1 x =
      Functor.singularCohomologyPullback Q (j ≫ pointsMap (f ≫ Z.first)) 1 a :=
    ConcreteCategory.congr_hom (Functor.singularCohomologyPullback_comp Q j (pointsMap (f ≫ Z.first)) 1).symm a
  rw [hx]
  rfl

#print axioms compact_action_restrict_eq_cover_trace

end

end MumfordUpstream.CurveCorrespondenceCoverTrace
