import OAI.AlgebraicTopology.Support.DerivedSectionsNaturality

/-! # Supported sheaves and exact pushforward along a homeomorphism -/

namespace MumfordUpstream.SupportPushforwardNaturality

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf
open OAI.AlgebraicTopology.Support.DerivedSectionsNaturality.TopCat.Sheaf

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev ASh (X : TopCat.{0}) := X.Sheaf Ab

variable {X Y : TopCat.{0}} (f : X ⟶ Y) (V : Opens Y)
private abbrev P := TopCat.Sheaf.pushforward Ab f
private abbrev U := (Opens.map f).obj V

private theorem inverseImage_restrictionImage (W : Opens Y) :
    (Opens.map f).obj (openRestrictionImage Y V W) = openRestrictionImage X (U f V) ((Opens.map f).obj W) := by
  simp only [openRestrictionImage, Opens.functor_map_eq_inf]
  rfl

private def restrictPushforwardIso (G : ASh X) :
    (openRestrictionPushforward Y V).obj ((P f).obj G) ≅
      (P f).obj ((openRestrictionPushforward X (U f V)).obj G) := by
  let h : ((openRestrictionPushforward Y V).obj ((P f).obj G)).presheaf ≅
      ((P f).obj ((openRestrictionPushforward X (U f V)).obj G)).presheaf :=
    NatIso.ofComponents (fun W => G.presheaf.mapIso (eqToIso (congrArg op
      (inverseImage_restrictionImage f V W.unop)))) (by
      intro W W' a
      change G.presheaf.map _ ≫ G.presheaf.map _ = G.presheaf.map _ ≫ G.presheaf.map _
      rw [← G.presheaf.map_comp, ← G.presheaf.map_comp]
      congr 1)
  exact ⟨⟨h.hom⟩, ⟨h.inv⟩, CategoryTheory.Sheaf.hom_ext_iff.mpr h.hom_inv_id,
    CategoryTheory.Sheaf.hom_ext_iff.mpr h.inv_hom_id⟩

private theorem restrictPushforwardIso_unit (G : ASh X) :
    (toOpenRestrictionPushforward Y V).app ((P f).obj G) ≫ (restrictPushforwardIso f V G).hom =
      (P f).map ((toOpenRestrictionPushforward X (U f V)).app G) := by
  apply CategoryTheory.Sheaf.hom_ext_iff.mpr
  ext W : 2
  change G.presheaf.map _ ≫ G.presheaf.map _ = G.presheaf.map _
  rw [← G.presheaf.map_comp]
  congr 1

private theorem restrictPushforwardIso_naturality {G H : ASh X} (g : G ⟶ H) :
    (openRestrictionPushforward Y V).map ((P f).map g) ≫ (restrictPushforwardIso f V H).hom =
      (restrictPushforwardIso f V G).hom ≫ (P f).map ((openRestrictionPushforward X (U f V)).map g) := by
  apply CategoryTheory.Sheaf.hom_ext_iff.mpr
  ext W : 2
  exact (g.hom.naturality _).symm

/-- Pushing forward a sheaf of sections supported in the inverse image of a
closed set agrees with taking supported sections of the pushed-forward sheaf. -/
def supportPushforwardIso (G : ASh X) :
    (sheafSectionsSupportedOutside Y V).obj ((P f).obj G) ≅
      (P f).obj ((sheafSectionsSupportedOutside X (U f V)).obj G) :=
  kernel.mapIso _ _ (Iso.refl _) (restrictPushforwardIso f V G)
    (by simpa using restrictPushforwardIso_unit f V G) ≪≫
    (PreservesKernel.iso (P f) ((toOpenRestrictionPushforward X (U f V)).app G)).symm

/-- The support comparison commutes with forgetting support. -/
@[reassoc]
theorem supportPushforwardIso_inclusion (G : ASh X) :
    (supportPushforwardIso f V G).hom ≫ (P f).map ((sheafSectionsSupportedOutsideInclusion X (U f V)).app G) =
      (sheafSectionsSupportedOutsideInclusion Y V).app ((P f).obj G) := by
  let a := (toOpenRestrictionPushforward X (U f V)).app G
  let k := PreservesKernel.iso (P f) a
  have h := kernelComparison_comp_ι a (P f)
  change k.hom ≫ kernel.ι ((P f).map a) = (P f).map (kernel.ι a) at h
  let b := kernel.mapIso ((toOpenRestrictionPushforward Y V).app ((P f).obj G)) ((P f).map a)
    (Iso.refl _) (restrictPushforwardIso f V G) (by simpa using restrictPushforwardIso_unit f V G)
  change (b.hom ≫ k.inv) ≫ (P f).map (kernel.ι a) = _
  rw [← h, Category.assoc]
  rw [Iso.inv_hom_id_assoc]
  simp only [b, kernel.mapIso_hom, kernel.map, kernel.lift_ι, Iso.refl_hom, Category.comp_id]
  rfl

/-- The support comparison is natural in the ambient coefficient sheaf. -/
def supportPushforwardNatIso :
    P f ⋙ sheafSectionsSupportedOutside Y V ≅ sheafSectionsSupportedOutside X (U f V) ⋙ P f :=
  NatIso.ofComponents (supportPushforwardIso f V) (by
    intro G H g
    let a := (sheafSectionsSupportedOutsideInclusion X (U f V)).app H
    have : Mono ((P f).map a) := by dsimp [a, sheafSectionsSupportedOutsideInclusion]; infer_instance
    apply (cancel_mono ((P f).map a)).1
    rw [Category.assoc, supportPushforwardIso_inclusion]
    change _ = (supportPushforwardIso f V G).hom ≫ (P f).map ((sheafSectionsSupportedOutside X (U f V)).map g) ≫ (P f).map a
    rw [← (P f).map_comp, (sheafSectionsSupportedOutsideInclusion X (U f V)).naturality g,
      (P f).map_comp, ← Category.assoc, supportPushforwardIso_inclusion]
    exact (sheafSectionsSupportedOutsideInclusion Y V).naturality ((P f).map g))

#print axioms supportPushforwardNatIso

end

end MumfordUpstream.SupportPushforwardNaturality
