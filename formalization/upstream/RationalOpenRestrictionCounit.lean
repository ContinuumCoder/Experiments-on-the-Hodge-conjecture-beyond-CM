import MumfordUpstream.RationalDirectImageOpenBaseChange

/-! # The actual rational open restriction counit -/

namespace MumfordUpstream.RationalOpenRestrictionCounit

open CategoryTheory Limits TopologicalSpace Opposite
open Mumford.DeligneIntersectionComplex MumfordUpstream.RationalDirectImageOpenBaseChange

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

private theorem image_open_preimage (X : TopCat.{0}) (U : Opens X) (V : Opens (TopCat.of U)) :
    (Opens.map U.inclusion').obj (U.isOpenEmbedding.functor.obj V) = V := by
  ext x
  constructor
  · rintro ⟨y, hy, hxy⟩
    exact (Subtype.ext hxy : y = x) ▸ hy
  · intro hx
    exact ⟨x, hx, rfl⟩

/-- Restricting the rational direct image from an actual open recovers
the original sheaf by the specified adjunction counit. -/
theorem rationalOpenRestrictionCounit_isIso {X : TopCat.{0}} (U : Opens X) :
    IsIso (openRestrictionAdjunction U).counit := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro F
  let C := ModuleCat.{0} ℚ
  let A := sheafToPresheaf (Opens.grothendieckTopology (TopCat.of U)) C
  let : IsIso (A.map ((openRestrictionAdjunction U).counit.app F)) := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro V
    let m := U.isOpenEmbedding.isOpenMap.adjunction.unit.app V.unop
    have hm : m = eqToHom (image_open_preimage X U V.unop).symm := Subsingleton.elim _ _
    change IsIso (F.obj.map m.op)
    rw [hm]
    infer_instance
  let : A.Full := inferInstanceAs ((sheafToPresheaf (Opens.grothendieckTopology (TopCat.of U)) C).Full)
  let : A.Faithful := inferInstanceAs ((sheafToPresheaf (Opens.grothendieckTopology (TopCat.of U)) C).Faithful)
  let : A.ReflectsIsomorphisms := reflectsIsomorphisms_of_full_and_faithful A
  exact isIso_of_reflects_iso _ A

#print axioms rationalOpenRestrictionCounit_isIso

end

end MumfordUpstream.RationalOpenRestrictionCounit
