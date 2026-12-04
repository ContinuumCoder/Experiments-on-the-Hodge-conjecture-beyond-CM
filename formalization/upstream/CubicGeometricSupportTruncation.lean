import MumfordUpstream.CubicAdditiveSupportDeck
import MumfordUpstream.DerivedExactTruncationNaturality

/-! # The geometric support pullback commutes with the actual lower truncation -/

namespace MumfordUpstream.CubicGeometricSupportTruncation

open CategoryTheory CategoryTheory.Limits TopologicalSpace HomologicalComplex
open MumfordUpstream.CubicAmbientTopology MumfordUpstream.CubicAdditiveSupportDeck
open MumfordUpstream.SupportedInjectiveCohomologyDeck
open MumfordUpstream.DerivedExactTruncation MumfordUpstream.DerivedExactTruncationNaturality

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev A (X : TopCat.{0}) := X.Sheaf Ab
private abbrev X := ambientTop
private abbrev O := ambientComplement
private abbrev E : X ≅ X := TopCat.isoOfHomeo ambientSignHomeomorphism
private abbrev P := TopCat.Sheaf.pushforward Ab E.hom

local instance derived (T : TopCat.{0}) : HasDerivedCategory (A T) := HasDerivedCategory.standard _
local instance P_additive : P.Additive where map_add := by intros; rfl
private def equiv : A X ≌ A X :=
  CategoryTheory.Equivalence.mk P (TopCat.Sheaf.pushforward Ab E.inv)
    (eqToIso (congrArg (TopCat.Sheaf.pushforward Ab) E.hom_inv_id.symm))
    (eqToIso (congrArg (TopCat.Sheaf.pushforward Ab) E.inv_hom_id))
local instance : P.IsEquivalence := equiv.isEquivalence_functor

private abbrev K : CochainComplex.Plus (A X) := ⟨supportedInjectiveComplex X O, ⟨0, inferInstance⟩⟩
private abbrev L := (DerivedCategory.Plus.Q (C := A X)).obj K
private abbrev t := DerivedCategory.Plus.TStructure.t (C := A X)
private abbrev R := P.rightDerivedFunctorPlus

/-- The lower truncation of the actual supported injective model inherits its
geometric deck action by exactness of homeomorphic direct image. -/
def compactGeometricSupportTruncationDeck (n : ℤ) :
    (t.truncLE n).obj L ≅ R.obj ((t.truncLE n).obj L) :=
  (t.truncLE n).mapIso compactAdditiveSupportedDeckIso ≪≫ (rightDerivedExactTruncLEIso P L n).symm

/-- The geometric deck pullback commutes with the lower truncation inclusion. -/
theorem compactGeometricSupportTruncationDeck_square (n : ℤ) :
    (compactGeometricSupportTruncationDeck n).hom ≫ R.map ((t.truncLEι n).app L) =
      (t.truncLEι n).app L ≫ compactAdditiveSupportedDeckIso.hom := by
  let a := rightDerivedExactTruncLEIso P L n
  let d := compactAdditiveSupportedDeckIso.hom
  let l := t.truncLE n
  let i := (t.truncLEι n).app L
  let j := (t.truncLEι n).app (R.obj L)
  have h₁ : a.inv ≫ R.map i = j := by
    rw [← rightDerivedExactTruncLEIso_hom_comp_ι P L n, Iso.inv_hom_id_assoc]
  have h₂ : l.map d ≫ j = i ≫ d := (t.truncLEι n).naturality d
  change (l.map d ≫ a.inv) ≫ R.map i = i ≫ d
  exact (Category.assoc _ _ _).trans ((congrArg (l.map d ≫ ·) h₁).trans h₂)

#print axioms compactGeometricSupportTruncationDeck_square

end

end MumfordUpstream.CubicGeometricSupportTruncation
