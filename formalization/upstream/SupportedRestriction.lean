import OAI.AlgebraicTopology.Support.NestedLocalization
import OAI.AlgebraicTopology.Sheaf.OpenRestriction

/-! # Restriction of a support sheaf to a larger open -/

namespace MumfordUpstream.SupportedRestriction

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open OAI.AlgebraicTopology.Support
open OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf
open OAI.AlgebraicTopology.Support.DerivedSectionsNaturality.TopCat.Sheaf
open OAI.AlgebraicTopology.Support.NestedLocalization.TopCat.Sheaf

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private abbrev ASh (X : TopCat.{u}) := X.Sheaf AddCommGrpCat.{u}

variable (X : TopCat.{u}) {U V : Opens X} (h : V ≤ U)

include h in
private theorem restrictionImage_twice (W : Opens X) :
    openRestrictionImage X V (openRestrictionImage X U W) = openRestrictionImage X V W := by
  simp only [openRestrictionImage, Opens.functor_map_eq_inf, inf_assoc, inf_of_le_right h]

private def restrictionCompositeIso (F : ASh X) :
    (openRestrictionPushforward X U).obj ((openRestrictionPushforward X V).obj F) ≅
      (openRestrictionPushforward X V).obj F := by
  let e : ((openRestrictionPushforward X U).obj ((openRestrictionPushforward X V).obj F)).presheaf ≅
      ((openRestrictionPushforward X V).obj F).presheaf :=
    NatIso.ofComponents (fun W => F.presheaf.mapIso (eqToIso (congrArg op
      (restrictionImage_twice X h W.unop)))) (by
      intro W W' f
      change F.presheaf.map _ ≫ F.presheaf.map _ = F.presheaf.map _ ≫ F.presheaf.map _
      rw [← F.presheaf.map_comp, ← F.presheaf.map_comp]
      congr 1)
  exact ⟨⟨e.hom⟩, ⟨e.inv⟩, CategoryTheory.Sheaf.hom_ext_iff.mpr e.hom_inv_id,
    CategoryTheory.Sheaf.hom_ext_iff.mpr e.inv_hom_id⟩

private theorem restrictionCompositeIso_square (F : ASh X) :
    (openRestrictionPushforward X U).map ((toOpenRestrictionPushforward X V).app F) ≫
        (restrictionCompositeIso X h F).hom = (openRestrictionPushforwardMap X h).app F := by
  apply CategoryTheory.Sheaf.hom_ext_iff.mpr
  ext W : 2
  change F.presheaf.map _ ≫ F.presheaf.map _ = F.presheaf.map _
  rw [← F.presheaf.map_comp]
  congr 1

private instance openRestrictionPushforward_preservesFiniteLimits :
    PreservesFiniteLimits (openRestrictionPushforward X U) := by
  dsimp [openRestrictionPushforward]
  infer_instance

/-- Direct image after restriction to `U` of sections supported outside `V` identifies
with the nested-support kernel. On each ambient open both compute the kernel of
restriction from its intersection with `U` to its intersection with `V`. -/
def supportRestrictionToNestedIso (F : ASh X) :
    (openRestrictionPushforward X U).obj ((sheafSectionsSupportedOutside X V).obj F) ≅
      (sheafSectionsBetweenOpens X h).obj F :=
  PreservesKernel.iso (openRestrictionPushforward X U) ((toOpenRestrictionPushforward X V).app F) ≪≫
    kernel.mapIso _ _ (Iso.refl _) (restrictionCompositeIso X h F)
      (by simpa using restrictionCompositeIso_square X h F)

@[reassoc]
theorem supportRestrictionToNestedIso_inclusion (F : ASh X) :
    (supportRestrictionToNestedIso X h F).hom ≫ kernel.ι ((openRestrictionPushforwardMap X h).app F) =
      (openRestrictionPushforward X U).map ((sheafSectionsSupportedOutsideInclusion X V).app F) := by
  simp only [supportRestrictionToNestedIso, Iso.trans_hom, Category.assoc, kernel.mapIso_hom,
    kernel.map, kernel.lift_ι, Iso.refl_hom, Category.comp_id]
  exact kernelComparison_comp_ι _ _

@[reassoc]
theorem supportRestrictionToNestedIso_square (F : ASh X) :
    (toOpenRestrictionPushforward X U).app ((sheafSectionsSupportedOutside X V).obj F) ≫
        (supportRestrictionToNestedIso X h F).hom = (toSheafSectionsBetweenOpens X h).app F := by
  apply (cancel_mono (kernel.ι ((openRestrictionPushforwardMap X h).app F))).1
  rw [Category.assoc, supportRestrictionToNestedIso_inclusion]
  rw [← (toOpenRestrictionPushforward X U).naturality ((sheafSectionsSupportedOutsideInclusion X V).app F)]
  simp [toSheafSectionsBetweenOpens, sheafSectionsSupportedOutsideInclusion, kernel.map]

/-- The nested-support comparison is functorial in the coefficient sheaf. -/
def supportRestrictionToNestedNatIso :
    sheafSectionsSupportedOutside X V ⋙ openRestrictionPushforward X U ≅
      sheafSectionsBetweenOpens X h :=
  NatIso.ofComponents (supportRestrictionToNestedIso X h) (by
    intro F G f
    apply (cancel_mono (kernel.ι ((openRestrictionPushforwardMap X h).app G))).1
    rw [Category.assoc, supportRestrictionToNestedIso_inclusion]
    change (openRestrictionPushforward X U).map _ ≫ (openRestrictionPushforward X U).map _ = _
    rw [← (openRestrictionPushforward X U).map_comp]
    rw [(sheafSectionsSupportedOutsideInclusion X V).naturality f]
    rw [(openRestrictionPushforward X U).map_comp, Category.assoc, ← supportRestrictionToNestedIso_inclusion X h F]
    simp [sheafSectionsBetweenOpens, kernel.map])

#print axioms supportRestrictionToNestedIso_square
#print axioms supportRestrictionToNestedNatIso

end

end MumfordUpstream.SupportedRestriction
