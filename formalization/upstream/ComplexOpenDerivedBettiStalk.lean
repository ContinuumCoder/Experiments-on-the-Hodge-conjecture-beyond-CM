import MumfordUpstream.ComplexOpenDerivedBettiSheaf
import MumfordUpstream.NormalChartOpenBettiGerm
import OAI.AlgebraicTopology.Cohomology.Singular.StalkExactnessAt

/-! A Betti germ on a punctured chart gives the same class in the stalk
of the open cohomology sheaf under the ordinary direct-image comparison. -/

namespace MumfordUpstream.ComplexOpenBettiCohomologySheaf

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite TopCat.Presheaf
open MumfordUpstream.ComplexSupportInjective
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicGeometry.Comparison.Betti.Complex.SheafForget.Flasque

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

attribute [local instance] StalkExactnessAt.stalkModulesForget₂PreservesFilteredColimits

private abbrev Ab := AddCommGrpCat.{0}
private abbrev C := ModuleCat.{0} ℂ
private abbrev F : C ⥤ Ab := forget₂ _ _
private abbrev J (X : TopCat.{0}) := Opens.grothendieckTopology X
local instance (X : TopCat.{0}) : HasDerivedCategory (X.Sheaf Ab) := HasDerivedCategory.standard _
local instance (X : TopCat.{0}) : HasSheafify (J X) C := by
  let : PreservesFilteredColimitsOfSize.{0, 0} (forget C) :=
    preservesFilteredColimitsOfSize_of_univLE.{0, 0, 0, 0} _
  exact HasSheafify.mk' _ _ (plusPlusAdjunction _ _)

private def underlyingStalkIso {X : TopCat.{0}} (S : X.Presheaf C) (x : X) :
    (stalkFunctor Ab x).obj (S ⋙ F) ≅ F.obj (S.stalk x) :=
  (preservesColimitIso F ((OpenNhds.inclusion x).op ⋙ S)).symm

private def sheafificationStalkIso {X : TopCat.{0}} (P : X.Presheaf C) (x : X) :
    P.stalk x ≅ (stalkFunctor C x).obj
      ((sheafToPresheaf (J X) C).obj ((presheafToSheaf (J X) C).obj P)) :=
  @asIso _ _ _ _ ((stalkFunctor C x).map (toSheafify (J X) P))
    (stalkFunctor_map_unit_toSheafify_isIso (X := X) x C P)

private abbrev H (X : TopCat.{0}) (U : Opens X) (n : ℕ) :=
  (DerivedCategory.Plus.homologyFunctor (X.Sheaf Ab) (n : ℤ)).obj (ordinaryLocalizationTriangle X U).obj₂

/-- Actual ordinary open Betti classes in the stalk of the additive
derived complement. -/
def ordinaryOpenBettiStalkIso (X : TopCat.{0}) (U : Opens X)
    [MetrizableSpace (U : Type)] [StronglyLocallyContractibleSpace (U : Type)] (n : ℕ) (x : X) :
    F.obj ((openBettiCohomologyPresheaf U.inclusion' n).stalk x) ≅ (H X U n).presheaf.stalk x := by
  let P := openBettiCohomologyPresheaf U.inclusion' n
  let S := (presheafToSheaf (J X) C).obj P
  let e := ordinaryOpenBettiCohomologySheafIso X U n
  let T := TopCat.Sheaf.forget Ab X ⋙ stalkFunctor Ab x
  exact F.mapIso (sheafificationStalkIso P x) ≪≫
    (underlyingStalkIso ((sheafToPresheaf (J X) C).obj S) x).symm ≪≫ T.mapIso e

open MumfordUpstream.ComplexNormalChartCohomology
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.NormalPairRecenter

/-- A nonzero class on the punctured normal chart remains nonzero
in the actual degree-one stalk of the derived complement. -/
theorem ordinaryOpenBettiStalk_normalChart_ne_zero
    {M N E : Type} [TopologicalSpace N] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : M → N} {x : M} (P : ImmersionNormalPair E ℂ f x) (U : Opens (TopCat.of N))
    (hU : (U : Set N) = (Set.range f)ᶜ)
    [MetrizableSpace (U : Type)] [StronglyLocallyContractibleSpace (U : Type)]
    (a : (openBettiCohomologyPresheaf U.inclusion' 1).obj (op P.openNeighborhood)) (ha : a ≠ 0) :
    (ordinaryOpenBettiStalkIso (TopCat.of N) U 1 (f x)).hom
      ((openBettiCohomologyPresheaf U.inclusion' 1).germ P.openNeighborhood (f x) P.point_mem_neighborhood a) ≠ 0 := by
  let R := openBettiCohomologyPresheaf U.inclusion' 1
  let g := R.germ P.openNeighborhood (f x) P.point_mem_neighborhood
  let e := ordinaryOpenBettiStalkIso (TopCat.of N) U 1 (f x)
  let : IsIso g := normalChartOpenBettiGerm_isIso P U hU
  intro hz
  apply ha
  apply (ConcreteCategory.bijective_of_isIso g).1
  change g a = g 0
  have hy : (F.map g) a = (F.map g) 0 := (ConcreteCategory.bijective_of_isIso e.hom).1 (by
    exact hz.trans (((congrArg e.hom ((F.map g).hom.map_zero)).trans e.hom.hom.map_zero).symm))
  exact hy

#print axioms ordinaryOpenBettiStalk_normalChart_ne_zero

end
end MumfordUpstream.ComplexOpenBettiCohomologySheaf
