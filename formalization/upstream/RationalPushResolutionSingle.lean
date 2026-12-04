import MumfordUpstream.RationalPushResolutionPlus

/-! Transport of an injective resolution in the derived category is
compatible with the exact single-degree transport used by Deligne
intersection cohomology. -/

namespace MumfordUpstream.RationalPushResolutionSingle

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open Mumford.DeligneIntersectionComplex
open MumfordUpstream.RationalInjectiveHomeomorphism MumfordUpstream.RationalResolutionDerivedGlobal
open MumfordUpstream.RationalPushResolutionPlus

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

private abbrev S := RationalSheaves

local instance (X : TopCat.{0}) : HasDerivedCategory (S X) := HasDerivedCategory.standard _

private abbrev Q (X : TopCat.{0}) := DerivedCategory.Plus.Q (C := S X)

variable {X Y : TopCat.{0}} (e : X ≅ Y)

private abbrev F := rationalSheafPushforward e.hom
private abbrev R := derivedRationalPushforward e.hom
local instance : (F e).Additive where map_add := rfl
local instance : (F e).IsEquivalence := (rationalSheafPushforwardEquivalence e).isEquivalence_functor

private abbrev u := (F e).rightDerivedFunctorPlusUnit
private abbrev G := (F e).mapCochainComplexPlus

private theorem singleIso_unit {A : S X} : (u e).app (one A) ≫
    (rightDerivedSingleTransport (F e) (Iso.refl ((F e).obj A)) 0).hom =
    (Q Y).map (pushSinglePlusIso e (A := A)).hom := by
  let QY := Q Y
  let w := (u e).app (one A)
  have : IsIso w := isIso_rightDerivedUnit_of_exact (F e) (one A)
  let J := CochainComplex.Plus.ι (S Y)
  let q : J.obj ((G e).obj (one A)) ≅ J.obj (one ((F e).obj A)) :=
    (singleMapHomologicalComplex (F e) (.up ℤ) 0).app A ≪≫
      (CochainComplex.singleFunctor (S Y) 0).mapIso (Iso.refl ((F e).obj A))
  let t : (G e).obj (one A) ≅ one ((F e).obj A) := (CochainComplex.Plus.fullyFaithfulι (S Y)).preimageIso q
  change w ≫ (inv w ≫ QY.map t.hom) = _
  rw [IsIso.hom_inv_id_assoc]
  congr 1
  apply (CochainComplex.Plus.ι (S Y)).map_injective
  let p := CochainComplex.Plus.fullyFaithfulι (S Y)
  rw [show J.map t.hom =
      ((singleMapHomologicalComplex (F e) (.up ℤ) 0).app A).hom ≫
      (CochainComplex.singleFunctor (S Y) 0).map (𝟙 _) from p.map_preimage _,
    show (CochainComplex.Plus.ι (S Y)).map (pushSinglePlusIso e (A := A)).hom =
      ((singleMapHomologicalComplex (F e) (.up ℤ) 0).app A).hom from p.map_preimage _]
  exact (congrArg (((singleMapHomologicalComplex (F e) (.up ℤ) 0).app A).hom ≫ ·)
    ((CochainComplex.singleFunctor (S Y) 0).map_id _)).trans (Category.comp_id _)

set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
/-- The comparison induced by a homeomorphism and by the actual
augmented resolution agrees with exact transport of the single sheaf. -/
theorem pushResolutionToSingle_normalized {A : S X} (I : InjectiveResolution A) :
    (Q Y).map (pushResolutionPlusIso e I).hom ≫ (injectiveResolutionToSingle (pushforwardInjectiveResolution e I)).hom =
    (u e).app (injectiveResolutionPlus I) ≫ (R e).map (injectiveResolutionToSingle I).hom ≫
      (rightDerivedSingleTransport (F e) (Iso.refl ((F e).obj A)) 0).hom := by
  let QX := Q X
  let QY := Q Y
  let J := pushforwardInjectiveResolution e I
  let U := u e
  let z := intAug I
  let f := QY.map ((G e).map z)
  let t : (R e).obj (QX.obj (one A)) ⟶ QY.obj (one ((F e).obj A)) :=
    (rightDerivedSingleTransport (F e) (Iso.refl ((F e).obj A)) 0).hom
  let l : (G e).obj (injectiveResolutionPlus I) ⟶ injectiveResolutionPlus J :=
    (pushResolutionPlusIso e I).hom
  let b : (G e).obj (one A) ⟶ one ((F e).obj A) := (pushSinglePlusIso e (A := A)).hom
  let i : QX.obj (injectiveResolutionPlus I) ⟶ QX.obj (one A) := (injectiveResolutionToSingle I).hom
  let j : QY.obj (injectiveResolutionPlus J) ⟶ QY.obj (one ((F e).obj A)) :=
    (injectiveResolutionToSingle J).hom
  have hu : f ≫ U.app (injectiveResolutionPlus I) = U.app (one A) ≫ (R e).map (QX.map z) := U.naturality z
  have : IsIso (U.app (injectiveResolutionPlus I)) := isIso_rightDerivedUnit_of_exact (F e) _
  have : IsIso (U.app (one A)) := isIso_rightDerivedUnit_of_exact (F e) _
  have : IsIso (f ≫ U.app (injectiveResolutionPlus I)) := hu.symm ▸
    inferInstanceAs (IsIso (U.app (one A) ≫ (R e).map (QX.map z)))
  have hIsoF : IsIso f := IsIso.of_isIso_comp_right f (U.app (injectiveResolutionPlus I))
  have hf : f ≫ QY.map l = QY.map b ≫ QY.map (intAug J) := by
    rw [← QY.map_comp, ← QY.map_comp]
    exact congrArg QY.map (pushResolutionPlusIso_augmentation e I)
  have hX : QX.map z ≫ i = 𝟙 (QX.obj (one A)) := injectiveResolutionToSingle_augmentation I
  have hY : QY.map (intAug J) ≫ j = 𝟙 (QY.obj (one ((F e).obj A))) := injectiveResolutionToSingle_augmentation J
  let lhs := QY.map l ≫ j
  let rhs := U.app (injectiveResolutionPlus I) ≫ (R e).map i ≫ t
  have hCompose : f ≫ lhs = f ≫ rhs := by
    change f ≫ QY.map l ≫ j = f ≫ U.app (injectiveResolutionPlus I) ≫ (R e).map i ≫ t
    calc
      f ≫ QY.map l ≫ j = (QY.map b ≫ QY.map (intAug J)) ≫ j := by
        rw [← Category.assoc, hf]
      _ = QY.map b := by
        rw [Category.assoc, hY]
        exact Category.comp_id (QY.map b)
      _ = U.app (one A) ≫ t := (singleIso_unit e).symm
      _ = U.app (one A) ≫ (R e).map (QX.map z ≫ i) ≫ t := by
        rw [hX, (R e).map_id]
        exact (congrArg (U.app (one A) ≫ ·) (Category.id_comp t)).symm
      _ = (U.app (one A) ≫ (R e).map (QX.map z)) ≫ (R e).map i ≫ t := by
        rw [(R e).map_comp]; simp only [Category.assoc]
      _ = f ≫ U.app (injectiveResolutionPlus I) ≫ (R e).map i ≫ t := by
        rw [← hu, Category.assoc]
  let fIso := @asIso _ _ _ _ f hIsoF
  calc
    lhs = fIso.inv ≫ fIso.hom ≫ lhs := (fIso.inv_hom_id_assoc lhs).symm
    _ = fIso.inv ≫ fIso.hom ≫ rhs := congrArg (fIso.inv ≫ ·) hCompose
    _ = rhs := fIso.inv_hom_id_assoc rhs

#print axioms pushResolutionToSingle_normalized

/-- Changing the identified target sheaf acts by its ordinary map in
degree zero. -/
theorem rightDerivedSingleTransport_inv_change {A : S X} {B : S Y} (b : (F e).obj A ≅ B) :
    (rightDerivedSingleTransport (F e) b 0).inv =
      (DerivedCategory.Plus.singleFunctor (S Y) 0).map b.inv ≫
        (rightDerivedSingleTransport (F e) (Iso.refl ((F e).obj A)) 0).inv := by
  let QY := Q Y
  let w := (u e).app (one A)
  have : IsIso w := isIso_rightDerivedUnit_of_exact (F e) (one A)
  let J := CochainComplex.Plus.ι (S Y)
  let s := CochainComplex.singleFunctor (S Y) 0
  let t : J.obj ((G e).obj (one A)) ≅ J.obj (one ((F e).obj A)) :=
    (singleMapHomologicalComplex (F e) (.up ℤ) 0).app A
  let z : (G e).obj (one A) ≅ one B :=
    (CochainComplex.Plus.fullyFaithfulι (S Y)).preimageIso (t ≪≫ s.mapIso b)
  let z₀ : (G e).obj (one A) ≅ one ((F e).obj A) :=
    (CochainComplex.Plus.fullyFaithfulι (S Y)).preimageIso (t ≪≫ s.mapIso (Iso.refl _))
  let k : one B ⟶ one ((F e).obj A) := ⟨s.map b.inv⟩
  have h : z.inv = k ≫ z₀.inv := by
    apply J.map_injective
    let J₀ := CochainComplex.Plus.fullyFaithfulι (S Y)
    rw [J.map_comp, show J.map z.inv = s.map b.inv ≫ t.inv from J₀.map_preimage _,
      show J.map z₀.inv = s.map (𝟙 _) ≫ t.inv from J₀.map_preimage _]
    change s.map b.inv ≫ t.inv = s.map b.inv ≫ s.map (𝟙 _) ≫ t.inv
    rw [s.map_id, Category.id_comp]
  change QY.map z.inv ≫ w = QY.map k ≫ (QY.map z₀.inv ≫ w)
  rw [h, QY.map_comp, Category.assoc]

end
end MumfordUpstream.RationalPushResolutionSingle
