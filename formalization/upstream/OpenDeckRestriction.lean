import Mathlib.Topology.Sheaves.Functors
import Mumford.RationalCoefficientSheaves

/-! # Restriction commutes with a geometric deck relabelling of the open subspace -/

namespace MumfordUpstream.OpenDeckRestriction

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Set

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000

variable {X : TopCat.{0}} (U : Opens X) (e : X ≅ X)
  (u : TopCat.of U ≅ TopCat.of U) (h : U.inclusion' ≫ e.hom = u.hom ≫ U.inclusion')
include h

private theorem deck_preimage_open_image (W : Opens (TopCat.of U)) :
    (Opens.map e.hom).obj (U.isOpenEmbedding.functor.obj W) =
      U.isOpenEmbedding.functor.obj ((Opens.map u.hom).obj W) := by
  have he (z : U) : e.hom z.val = (u.hom z).val := ConcreteCategory.congr_hom h z
  have hu (z : U) : u.hom (u.inv z) = z := ConcreteCategory.congr_hom u.inv_hom_id z
  have hinj : Function.Injective e.hom :=
    (show Function.LeftInverse (fun x => e.inv x) (fun x => e.hom x) from
      fun x => ConcreteCategory.congr_hom e.hom_inv_id x).injective
  ext x
  constructor
  · rintro ⟨y, hy, hxy⟩
    refine ⟨u.inv y, ?_, ?_⟩
    · change u.hom (u.inv y) ∈ W
      rw [hu]
      exact hy
    · apply hinj
      calc
        e.hom (u.inv y).val = (u.hom (u.inv y)).val := he (u.inv y)
        _ = y.val := congrArg Subtype.val (hu y)
        _ = e.hom x := hxy
  · rintro ⟨y, hy, rfl⟩
    exact ⟨u.hom y, hy, (he y).symm⟩

/-- Restriction to a geometrically fixed open commutes with the actual
homeomorphic direct images as a natural isomorphism of sheaf functors. -/
def openDeckRestrictionIso (C : Type*) [Category C] :
    TopCat.Sheaf.pushforward C e.hom ⋙ U.isOpenEmbedding.sheafPullback C ≅
      U.isOpenEmbedding.sheafPullback C ⋙ TopCat.Sheaf.pushforward C u.hom :=
  NatIso.ofComponents (fun F => by
    let R := U.isOpenEmbedding.sheafPullback C
    let P := TopCat.Sheaf.pushforward C e.hom
    let E := TopCat.Sheaf.pushforward C u.hom
    let a : (R.obj (P.obj F)).presheaf ≅ (E.obj (R.obj F)).presheaf :=
      NatIso.ofComponents (fun W => F.presheaf.mapIso
        (eqToIso (congrArg op (deck_preimage_open_image U e u h W.unop)))) (by
          intro V W m
          change F.presheaf.map _ ≫ F.presheaf.map _ = F.presheaf.map _ ≫ F.presheaf.map _
          rw [← F.presheaf.map_comp, ← F.presheaf.map_comp]
          congr 1)
    exact ⟨⟨a.hom⟩, ⟨a.inv⟩, Sheaf.hom_ext_iff.mpr a.hom_inv_id, Sheaf.hom_ext_iff.mpr a.inv_hom_id⟩)
  (by
    intro F G m
    apply Sheaf.hom_ext_iff.mpr
    ext V : 2
    exact (m.hom.naturality _).symm)

private abbrev C := ModuleCat.{0} ℚ
local instance rationalHasSheafify (T : TopCat.{0}) : HasSheafify (Opens.grothendieckTopology T) C := by
  have : PreservesFilteredColimitsOfSize.{0, 0} (forget C) :=
    preservesFilteredColimitsOfSize_of_univLE.{0, 0, 0, 0} _
  exact HasSheafify.mk' _ _ (plusPlusAdjunction _ _)
local instance rationalPreservesFilteredColimits : PreservesFilteredColimitsOfSize.{0, 0} (forget C) :=
  preservesFilteredColimitsOfSize_of_univLE.{0, 0, 0, 0} _

/-- The corresponding comparison for the usual sheaf inverse-image functor. -/
def openDeckTopologicalPullbackIso :
    TopCat.Sheaf.pushforward C e.hom ⋙ TopCat.Sheaf.pullback C U.inclusion' ≅
      TopCat.Sheaf.pullback C U.inclusion' ⋙ TopCat.Sheaf.pushforward C u.hom :=
  Functor.isoWhiskerLeft _ (U.isOpenEmbedding.sheafPullbackIso C) ≪≫
    openDeckRestrictionIso U e u h C ≪≫
    Functor.isoWhiskerRight (U.isOpenEmbedding.sheafPullbackIso C).symm _

#print axioms openDeckRestrictionIso

end

end MumfordUpstream.OpenDeckRestriction
