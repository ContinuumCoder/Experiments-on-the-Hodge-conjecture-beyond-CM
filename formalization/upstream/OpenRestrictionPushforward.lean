import MumfordUpstream.RelativeSupportPullback

/-! # Restriction of the actual sheaf direct image to an inverse-image open -/

namespace MumfordUpstream.OpenRestrictionPushforward

open CategoryTheory TopologicalSpace Opposite Set
open MumfordUpstream.RelativeSupportPullback

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev ASh (X : TopCat.{0}) := X.Sheaf Ab

variable {X Y : TopCat.{0}} (f : X ⟶ Y) (U : Opens Y)

private abbrev V := (Opens.map f).obj U
private abbrev P := TopCat.Sheaf.pushforward Ab f
private abbrev RY := U.isOpenEmbedding.sheafPullback Ab
private abbrev RX := (V f U).isOpenEmbedding.sheafPullback Ab
private abbrev J := TopCat.Sheaf.pushforward Ab (inverseImageOpenMap f U)

private theorem preimage_open_image (W : Opens (TopCat.of U)) :
    (Opens.map f).obj (U.isOpenEmbedding.functor.obj W) =
      (V f U).isOpenEmbedding.functor.obj ((Opens.map (inverseImageOpenMap f U)).obj W) := by
  ext x
  constructor
  · rintro ⟨y, hy, hxy⟩
    have hx : f x ∈ U := hxy ▸ y.property
    refine ⟨⟨x, hx⟩, ?_, rfl⟩
    change (⟨f x, hx⟩ : U) ∈ W
    have he : (⟨f x, hx⟩ : U) = y := Subtype.ext hxy.symm
    exact he.symm ▸ hy
  · rintro ⟨y, hy, rfl⟩
    exact ⟨inverseImageOpenMap f U y, hy, rfl⟩

/-- Restricting the pushforward to an open is naturally the pushforward of
the restriction to its inverse image. The comparison is the equality of
the two actual opens used for evaluating sections. -/
def openRestrictionPushforwardIso : P f ⋙ RY U ≅ RX f U ⋙ J f U :=
  NatIso.ofComponents (fun G => by
    let h : ((RY U).obj ((P f).obj G)).presheaf ≅
        ((J f U).obj ((RX f U).obj G)).presheaf :=
      NatIso.ofComponents (fun W => G.presheaf.mapIso
        (eqToIso (congrArg op (preimage_open_image f U W.unop)))) (by
          intro W W' a
          change G.presheaf.map _ ≫ G.presheaf.map _ = G.presheaf.map _ ≫ G.presheaf.map _
          rw [← G.presheaf.map_comp, ← G.presheaf.map_comp]
          congr 1)
    exact ⟨⟨h.hom⟩, ⟨h.inv⟩, CategoryTheory.Sheaf.hom_ext_iff.mpr h.hom_inv_id,
      CategoryTheory.Sheaf.hom_ext_iff.mpr h.inv_hom_id⟩)
  (by
    intro G H m
    apply CategoryTheory.Sheaf.hom_ext_iff.mpr
    ext W : 2
    exact (m.hom.naturality _).symm)

#print axioms openRestrictionPushforwardIso

end

end MumfordUpstream.OpenRestrictionPushforward
