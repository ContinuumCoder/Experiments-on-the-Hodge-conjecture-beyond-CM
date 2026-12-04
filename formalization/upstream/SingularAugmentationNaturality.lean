import OAI.AlgebraicTopology.Singular.SheafCochainRestriction
import OAI.AlgebraicTopology.Support.SheafCohomology

/-! # The singular cochain sheaf comparison fixes the actual constant augmentation -/

namespace MumfordUpstream.SingularAugmentationNaturality

open CategoryTheory TopologicalSpace Opposite HomologicalComplex
open OAI.AlgebraicTopology.Singular
open OAI.AlgebraicTopology.Support.SheafCohomology.TopCat.Sheaf

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev C (X : TopCat.{0}) := SheafCochain.constantsToSingularCochainZero ℚ X
private abbrev A (X : TopCat.{0}) := SheafCochain.constantsToSingularCochainZeroSheaf ℚ X
private abbrev Cst (X : TopCat.{0}) :=
  (constantSheaf (Opens.grothendieckTopology X) Ab).obj (AddCommGrpCat.of ℚ)

private theorem constantCochain_presheaf_square {X Y : TopCat.{0}} (e : X ⟶ Y) :
    C Y ≫ SheafCochainRestriction.singularRestrictionToRawPushforward ℚ e 0 =
      Functor.whiskerLeft (Opens.map e).op (C X) := by
  apply NatTrans.ext
  funext U
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro r
  change ℚ at r
  apply LinearMap.ext
  intro c
  let V := (Opens.map e).obj U.unop
  let g := SheafCochainRestriction.preimageOpenToOpen e U.unop
  let K := SheafCochainRestriction.preimageOpenChainMap ℚ e U.unop
  change r * (SheafCochain.openZeroAugmentation ℚ Y U).hom ((K.f 0).hom c) =
    r * (SheafCochain.openZeroAugmentation ℚ X (op V)).hom c
  apply congrArg (r * ·)
  have h := SheafCochain.simplicialZeroAugmentation_naturality (R := ℚ) (TopCat.toSSet.map g)
  exact ConcreteCategory.congr_hom h c

/-- Pulling back singular-cochain sheaves commutes with the prescribed constant-sheaf
augmentations. This uses the actual degree-zero singular chain augmentation. -/
theorem singularZeroAugmentation_pullback {X Y : TopCat.{0}} (e : X ⟶ Y) :
    A Y ≫ SheafCochainRestriction.singularRestrictionSheaf ℚ e 0 =
      constantRestriction e (AddCommGrpCat.of ℚ) ≫ (TopCat.Sheaf.pushforward Ab e).map (A X) := by
  let J := Opens.grothendieckTopology Y
  let J' := Opens.grothendieckTopology X
  let P := (Opens.map e).op
  let W := (TopCat.Sheaf.pushforward Ab e).obj (SheafCochain.singularCochainSheaf ℚ X 0)
  let r := (SheafCochainRestriction.singularRestrictionSheaf ℚ e 0).hom
  let k := (constantRestriction e (AddCommGrpCat.of ℚ)).hom
  let T {F G : TopCat.Presheaf Ab X} (f : F ⟶ G) := Functor.whiskerLeft P f
  let uY := toSheafify J (SheafCochain.singularCochainPresheaf ℚ Y 0)
  let uX := toSheafify J' (SheafCochain.singularCochainPresheaf ℚ X 0)
  have ha := (toSheafify_naturality J (C Y)).symm
  have hb := (toSheafify_naturality J' (C X)).symm
  have hc := SheafCochainRestriction.toSheafify_comp_singularRestrictionSheaf ℚ e 0
  have hd := toSheafify_constantRestriction e (AddCommGrpCat.of ℚ)
  apply CategoryTheory.Sheaf.hom_ext_iff.mpr
  apply sheafify_hom_ext
  · exact W.property
  let v := toSheafify J ((Functor.const (Opens Y)ᵒᵖ).obj (AddCommGrpCat.of ℚ))
  let v' := toSheafify J' ((Functor.const (Opens X)ᵒᵖ).obj (AddCommGrpCat.of ℚ))
  let p := SheafCochainRestriction.singularRestrictionToRawPushforward ℚ e 0
  change v ≫ ((A Y).hom ≫ r) = v ≫ (k ≫ T (A X).hom)
  calc
    _ = (v ≫ (A Y).hom) ≫ r := (Category.assoc _ _ _).symm
    _ = (C Y ≫ uY) ≫ r := congrArg (· ≫ r) ha
    _ = C Y ≫ (uY ≫ r) := Category.assoc _ _ _
    _ = C Y ≫ p ≫ T uX := congrArg (C Y ≫ ·) hc
    _ = T (C X) ≫ T uX := (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ T uX) (constantCochain_presheaf_square e))
    _ = T (C X ≫ uX) := (Functor.whiskerLeft_comp _ _ _).symm
    _ = T (v' ≫ (A X).hom) := congrArg T hb.symm
    _ = T v' ≫ T (A X).hom := Functor.whiskerLeft_comp _ _ _
    _ = (v ≫ k) ≫ T (A X).hom := congrArg (· ≫ T (A X).hom) hd.symm
    _ = _ := Category.assoc _ _ _

/-- The same normalization holds for the augmented singular cochain complexes. -/
theorem singularCochainAugmentation_pullback {X Y : TopCat.{0}} (e : X ⟶ Y) :
    let P := TopCat.Sheaf.pushforward Ab e
    let a := SheafCochain.constantsToSingularCochainSheafComplex ℚ X
    let b := SheafCochain.constantsToSingularCochainSheafComplex ℚ Y
    let c := (singleMapHomologicalComplex P (.up ℕ) 0).app (Cst X)
    b ≫ SheafCochainRestriction.singularRestrictionSheafComplex ℚ e =
      (CochainComplex.single₀ _).map (constantRestriction e (AddCommGrpCat.of ℚ)) ≫ c.inv ≫
        (P.mapHomologicalComplex (.up ℕ)).map a := by
  dsimp only
  let P := TopCat.Sheaf.pushforward Ab e
  let a := SheafCochain.constantsToSingularCochainSheafComplex ℚ X
  let b := SheafCochain.constantsToSingularCochainSheafComplex ℚ Y
  let r := SheafCochainRestriction.singularRestrictionSheafComplex ℚ e
  let c := (singleMapHomologicalComplex P (.up ℕ) 0).app (Cst X)
  let m := (CochainComplex.single₀ _).map (constantRestriction e (AddCommGrpCat.of ℚ))
  apply (CochainComplex.fromSingle₀Equiv _ (Cst Y)).injective
  apply Subtype.ext
  change (b ≫ r).f 0 = (m ≫ c.inv ≫ (P.mapHomologicalComplex (.up ℕ)).map a).f 0
  dsimp only [b, c, m, a]
  simp only [HomologicalComplex.comp_f, SheafCochain.constantsToSingularCochainSheafComplex,
    CochainComplex.fromSingle₀Equiv_symm_apply_f_zero, CochainComplex.single₀_map_f_zero, Iso.app_inv,
    singleMapHomologicalComplex_inv_app_self, CochainComplex.single₀ObjXSelf, Iso.refl_hom, Iso.refl_inv,
    Category.id_comp, Category.comp_id, Functor.map_id, Functor.mapHomologicalComplex_map_f]
  exact singularZeroAugmentation_pullback e

#print axioms singularZeroAugmentation_pullback
#print axioms singularCochainAugmentation_pullback

end

end MumfordUpstream.SingularAugmentationNaturality
