import OAI.AlgebraicTopology.Sheaf.OpenRestriction
import MumfordUpstream.DerivedRestrictionTruncation

/-! # The open restriction counit and the unique extension between lower images -/

namespace MumfordUpstream.OpenRestrictionCounit

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open OAI.AlgebraicTopology.Sheaf.OpenRestriction.TopCat
open MumfordUpstream.DerivedRestrictionTruncation

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (X : TopCat.{0}) (U : Opens X)

private theorem image_open_preimage (V : Opens (TopCat.of U)) :
    (Opens.map U.inclusion').obj (U.isOpenEmbedding.functor.obj V) = V := by
  ext x
  constructor
  · rintro ⟨y, hy, hxy⟩
    exact (Subtype.ext hxy : y = x) ▸ hy
  · intro hx
    exact ⟨x, hx, rfl⟩

/-- The counit of the actual open restriction is invertible on every sheaf. -/
theorem openSheafRestrictionCounit_isIso : IsIso (openSheafRestrictionAdjunction X U).counit := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro F
  let a := sheafToPresheaf (Opens.grothendieckTopology (TopCat.of U)) AddCommGrpCat.{0}
  let : IsIso (a.map ((openSheafRestrictionAdjunction X U).counit.app F)) := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro V
    let m := U.isOpenEmbedding.isOpenMap.adjunction.unit.app V.unop
    have hm : m = eqToHom (image_open_preimage X U V.unop).symm := Subsingleton.elim _ _
    change IsIso (F.obj.map m.op)
    rw [hm]
    infer_instance
  let : a.Full := inferInstanceAs ((sheafToPresheaf (Opens.grothendieckTopology (TopCat.of U)) AddCommGrpCat.{0}).Full)
  let : a.Faithful := inferInstanceAs ((sheafToPresheaf (Opens.grothendieckTopology (TopCat.of U)) AddCommGrpCat.{0}).Faithful)
  let : a.ReflectsIsomorphisms := reflectsIsomorphisms_of_full_and_faithful a
  exact isIso_of_reflects_iso _ a

section Extension

variable {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C] [EnoughInjectives D]
  (R : C ⥤ D) (J : D ⥤ C) [R.Additive] [J.Additive]
  [PreservesFiniteLimits R] [PreservesFiniteColimits R] (a : R ⊣ J) (h : IsIso a.counit)

private abbrev DR := R.rightDerivedFunctorPlus
private abbrev Ext (n : ℤ) := J.rightDerivedFunctorPlus ⋙ (DerivedCategory.Plus.TStructure.t (C := C)).truncLE n

/-- An isomorphism of the exact restrictions has a lift between lower direct
images whenever both objects admit those lower direct-image presentations. -/
def liftLowerRestrictionIso (n : ℤ) {A B : DerivedCategory.Plus D} [A.IsLE n] [B.IsLE n]
    {P Q : DerivedCategory.Plus C} (p : P ≅ (Ext J n).obj A) (q : Q ≅ (Ext J n).obj B)
    (e : (DR R).obj P ≅ (DR R).obj Q) : P ≅ Q :=
  let u := restrictLowerDerivedImageIso R J a h n A
  let v := restrictLowerDerivedImageIso R J a h n B
  let k := u.symm ≪≫ (DR R).mapIso p.symm ≪≫ e ≪≫ (DR R).mapIso q ≪≫ v
  p ≪≫ (Ext J n).mapIso k ≪≫ q.symm

/-- The lift uses the prescribed isomorphism, with exact derived restriction. -/
theorem liftLowerRestrictionIso_restriction (n : ℤ) {A B : DerivedCategory.Plus D} [A.IsLE n] [B.IsLE n]
    {P Q : DerivedCategory.Plus C} (p : P ≅ (Ext J n).obj A) (q : Q ≅ (Ext J n).obj B)
    (e : (DR R).obj P ≅ (DR R).obj Q) :
    (DR R).map (liftLowerRestrictionIso R J a h n p q e).hom = e.hom := by
  let F := DR R
  let T := Ext J n
  let u := restrictLowerDerivedImageIso R J a h n A
  let v := restrictLowerDerivedImageIso R J a h n B
  let k := u.symm ≪≫ F.mapIso p.symm ≪≫ e ≪≫ F.mapIso q ≪≫ v
  have hn : F.map (T.map k.hom) ≫ v.hom = u.hom ≫ k.hom :=
    restrictLowerDerivedImageIso_naturality R J a h n k.hom
  have hv : F.map (T.map k.hom) = u.hom ≫ k.hom ≫ v.inv := by
    apply (cancel_mono v.hom).mp
    rw [hn]
    simp only [Category.assoc, v.inv_hom_id, Category.comp_id]
  change F.map (p.hom ≫ T.map k.hom ≫ q.inv) = e.hom
  rw [F.map_comp, F.map_comp, hv]
  change F.map p.hom ≫ (u.hom ≫ (u.inv ≫ F.map p.inv ≫ e.hom ≫ F.map q.hom ≫ v.hom) ≫ v.inv) ≫
    F.map q.inv = e.hom
  simp only [Category.assoc, u.hom_inv_id_assoc, v.hom_inv_id_assoc, Iso.map_hom_inv_id_assoc,
    ← F.map_comp, q.hom_inv_id, F.map_id]
  exact Category.comp_id _

end Extension

#print axioms openSheafRestrictionCounit_isIso
#print axioms liftLowerRestrictionIso_restriction

end

end MumfordUpstream.OpenRestrictionCounit
