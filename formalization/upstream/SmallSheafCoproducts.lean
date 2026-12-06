import OAI.AlgebraicGeometry.Comparison.Betti.Complex.SheafForget
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.CategoryTheory.Sites.Limits

/-! Small coproducts of complex-module sheaves and abelian sheaves. -/

namespace Mumford.SmallSheafCoproducts

open CategoryTheory Limits TopologicalSpace

theorem complex (X : TopCat.{0}) : HasCoproducts.{0} (X.Sheaf (ModuleCat.{0} ℂ)) := by
  let R := ModuleCat.{0} ℂ
  let J := Opens.grothendieckTopology X
  let : PreservesFilteredColimitsOfSize.{0,0} (forget R) :=
    preservesFilteredColimitsOfSize_of_univLE.{0,0,0,0} _
  let : HasSheafify J R := HasSheafify.mk' _ _ (plusPlusAdjunction _ _)
  exact fun _ => Sheaf.instHasColimitsOfShape

theorem abelianGroups : HasCoproducts.{0} AddCommGrpCat.{0} :=
  fun _ => AddCommGrpCat.hasColimitsOfShape

theorem abelian (X : TopCat.{0}) : HasCoproducts.{0} (X.Sheaf AddCommGrpCat.{0}) := by
  let R := AddCommGrpCat.{0}
  let J := Opens.grothendieckTopology X
  let : PreservesFilteredColimitsOfSize.{0,0} (forget R) :=
    preservesFilteredColimitsOfSize_of_univLE.{0,0,0,0} _
  let : HasSheafify J R := HasSheafify.mk' _ _ (plusPlusAdjunction _ _)
  let : HasCoproducts.{0} R := abelianGroups
  exact fun _ => Sheaf.instHasColimitsOfShape

end Mumford.SmallSheafCoproducts
