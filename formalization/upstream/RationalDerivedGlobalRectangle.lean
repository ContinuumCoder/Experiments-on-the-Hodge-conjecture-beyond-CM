import Mumford.DeligneIntersectionNaturality
import Mumford.CurveDerivedPushforward

/-! # Derived global sections of a commutative rectangle of direct images -/

namespace MumfordUpstream.RationalDerivedGlobalRectangle

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Mumford.DeligneIntersectionComplex Mumford.DerivedOpenSupport Mumford.CurveDerivedPushforward

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000

private abbrev M := ModuleCat.{0} ℚ
private abbrev S := RationalSheaves
private abbrev Γ := rationalGlobalSections
private abbrev P := @rationalSheafPushforward
private abbrev G := derivedRationalGlobalSections
private abbrev I := @derivedRationalPushforward

local instance sheafDerived (X : TopCat.{0}) : HasDerivedCategory (S X) := HasDerivedCategory.standard _
local instance moduleDerived : HasDerivedCategory M := HasDerivedCategory.standard _
local instance globalSectionsRightAdjoint (X : TopCat.{0}) : (Γ X).IsRightAdjoint :=
  (constantSheafΓAdj (Opens.grothendieckTopology X) M).isRightAdjoint
local instance globalSectionsAdditive (X : TopCat.{0}) : (Γ X).Additive :=
  Functor.additive_of_preserves_binary_products _
local instance pushforwardAdditive {X Y : TopCat.{0}} (f : X ⟶ Y) : (P f).Additive where
  map_add := by intros; apply Sheaf.hom_ext; rfl
local instance pushforwardPreservesInjectives {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (P f).PreservesInjectiveObjects := rationalPushforward_preservesInjectives f
local instance pushforwardEquivalence {X Y : TopCat.{0}} (e : X ≅ Y) : (P e.hom).IsEquivalence :=
  (rationalSheafPushforwardEquivalence e).isEquivalence_functor

variable {X Y : TopCat.{0}} (f : X ⟶ Y) (e : X ≅ X) (g : Y ≅ Y)
  (h : f ≫ g.hom = e.hom ≫ f)

/-- Derived global sections of a direct image agree with derived global
sections on its source, with the usual comparison of whole-space sections. -/
def rationalDerivedSectionsImageIso : I f ⋙ G Y ≅ G X :=
  (rightDerivedCompositionIsoOfPreservesInjectives (P f) (Γ Y)).symm ≪≫
    rightDerivedNatIso (rationalGlobalSections_pushforwardIso f)

private abbrev comp {U V W : TopCat.{0}} (a : U ⟶ V) (b : V ⟶ W) :=
  rationalSheafPushforwardCompIso a b
private abbrev θ {U V : TopCat.{0}} (a : U ⟶ V) := rationalDerivedSectionsImageIso a
private abbrev η := comp f g.hom ≪≫ eqToIso (congrArg rationalSheafPushforward h) ≪≫ (comp e.hom f).symm
private abbrev σ := derivedRationalPushforwardSquareIso f f e g h

private theorem equalPushforward_comp_sections {U V : TopCat.{0}} {a b : U ⟶ V}
    (h : a = b) (A : S U) : (rationalGlobalSections_pushforwardIso a).hom.app A =
      (Γ V).map ((eqToIso (congrArg rationalSheafPushforward h)).hom.app A) ≫
        (rationalGlobalSections_pushforwardIso b).hom.app A := by
  subst b
  change _ = (Γ V).map (𝟙 _) ≫ _
  rw [(Γ V).map_id, Category.id_comp]

private theorem underivedGlobalRectangle (A : S X) :
    (rationalGlobalSections_pushforwardIso g.hom).hom.app ((P f).obj A) ≫
        (rationalGlobalSections_pushforwardIso f).hom.app A =
      (Γ Y).map ((η f e g h).hom.app A) ≫
        (rationalGlobalSections_pushforwardIso f).hom.app ((P e.hom).obj A) ≫
        (rationalGlobalSections_pushforwardIso e.hom).hom.app A := by
  let a := (comp f g.hom).hom.app A
  let b := (eqToIso (congrArg rationalSheafPushforward h)).hom.app A
  let c := (comp e.hom f).app A
  let η₀ := (η f e g h).hom.app A
  have h₁ := rationalGlobalSections_pushforwardIso_hom_app_comp f g.hom A
  have h₂ := rationalGlobalSections_pushforwardIso_hom_app_comp e.hom f A
  have h₃ : (rationalGlobalSections_pushforwardIso (f ≫ g.hom)).hom.app A =
      (Γ Y).map b ≫ (rationalGlobalSections_pushforwardIso (e.hom ≫ f)).hom.app A :=
    equalPushforward_comp_sections h A
  have h₄ : η₀ ≫ c.hom = a ≫ b := by
    change (a ≫ b ≫ c.inv) ≫ c.hom = a ≫ b
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  let z := (rationalGlobalSections_pushforwardIso (e.hom ≫ f)).hom.app A
  rw [h₁, h₂, h₃]
  change (Γ Y).map a ≫ (Γ Y).map b ≫ z = (Γ Y).map η₀ ≫ (Γ Y).map c.hom ≫ z
  rw [← (Γ Y).map_comp_assoc, ← (Γ Y).map_comp_assoc, h₄]

private abbrev Q (T : TopCat.{0}) := DerivedCategory.Plus.Q (C := S T)
private abbrev QM := DerivedCategory.Plus.Q (C := M)
private abbrev pc {U V : TopCat.{0}} (a : U ⟶ V) := (P a).mapCochainComplexPlus
private abbrev α {U V : TopCat.{0}} (a : U ⟶ V) :=
  mapCochainComplexPlusCompNatIso (P a) (Γ V) (rationalGlobalSections_pushforwardIso a)
private abbrev γ (T : TopCat.{0}) := (Γ T).rightDerivedFunctorPlusUnit
private abbrev β {U V : TopCat.{0}} (a : U ⟶ V) := (P a).rightDerivedFunctorPlusUnit

private theorem cochainGlobalRectangle (K : CochainComplex.Plus (S X)) :
    (α g.hom).hom.app ((pc f).obj K) ≫ (α f).hom.app K =
      (Γ Y).mapCochainComplexPlus.map ((mapCochainComplexPlusCompNatIso (P f) (P g.hom)
        (η f e g h)).hom.app K) ≫
        (α f).hom.app ((pc e.hom).obj K) ≫ (α e.hom).hom.app K := by
  apply (CochainComplex.Plus.ι M).map_injective
  apply HomologicalComplex.Hom.ext
  funext n
  change ((α g.hom).hom.app ((pc f).obj K)).hom.f n ≫ ((α f).hom.app K).hom.f n =
    (Γ Y).map (((mapCochainComplexPlusCompNatIso (P f) (P g.hom) (η f e g h)).hom.app K).hom.f n) ≫
      ((α f).hom.app ((pc e.hom).obj K)).hom.f n ≫ ((α e.hom).hom.app K).hom.f n
  simp only [mapCochainComplexPlusCompNatIso_hom_f]
  exact underivedGlobalRectangle f e g h (K.obj.X n)

private theorem derivedSectionsImageIso_unit {U V : TopCat.{0}} (a : U ⟶ V)
    (K : CochainComplex.Plus (S U)) :
    (γ V).app ((pc a).obj K) ≫ (G V).map ((β a).app K) ≫ (θ a).hom.app ((Q U).obj K) =
      QM.map ((α a).hom.app K) ≫ (γ U).app K :=
  rightDerivedCompNatIso_normalized (P a) (Γ V) (rationalGlobalSections_pushforwardIso a)
    (fun L => by
      have (n : ℤ) : Injective (((pc a).obj ((InjectiveObject.ι (S U)).mapCochainComplexPlus.obj L)).obj.X n) := by
        change Injective ((P a).obj (L.obj.X n).obj)
        infer_instance
      exact isIso_rightDerivedUnit_of_injective (Γ V) _) K

private theorem atInjectiveComplex (K : CochainComplex.Plus (S X)) [∀ n, Injective (K.obj.X n)] :
    (derivedRationalGlobalSectionsPushforwardIso g).hom.app ((I f).obj ((Q X).obj K)) ≫
        (θ f).hom.app ((Q X).obj K) =
      (G Y).map ((σ f e g h).hom.app ((Q X).obj K)) ≫
        (θ f).hom.app ((I e.hom).obj ((Q X).obj K)) ≫
        (derivedRationalGlobalSectionsPushforwardIso e).hom.app ((Q X).obj K) := by
  let S₀ := G X
  let S₁ := G Y
  let A := I f
  let E := I e.hom
  let B := I g.hom
  let L := (pc f).obj K
  let N := (pc e.hom).obj K
  let W := (pc g.hom).obj L
  let T := (pc f).obj N
  let p := (Q X).obj K
  let a := (β f).app K
  let b := (β g.hom).app L
  let c := (β e.hom).app K
  let d := (β f).app N
  let ζ := (mapCochainComplexPlusCompNatIso (P f) (P g.hom) (η f e g h)).hom.app K
  let r := (σ f e g h).hom.app p
  have hL (n : ℤ) : Injective (L.obj.X n) := by change Injective ((P f).obj (K.obj.X n)); infer_instance
  have hW (n : ℤ) : Injective (W.obj.X n) := by change Injective ((P g.hom).obj (L.obj.X n)); infer_instance
  have : IsIso a := isIso_rightDerivedUnit_of_injective (P f) K
  have : IsIso b := isIso_rightDerivedUnit_of_injective (P g.hom) L
  have : IsIso ((γ Y).app W) := isIso_rightDerivedUnit_of_injective (Γ Y) W
  let q := (γ Y).app W ≫ S₁.map b ≫ S₁.map (B.map a)
  have hr : b ≫ B.map a ≫ r = (Q Y).map ζ ≫ d ≫ A.map c :=
    derivedRectangleNormalization (P e.hom) (P g.hom) (P f) (η f e g h) K
  have ha : S₁.map (B.map a) ≫ (θ g.hom).hom.app (A.obj p) =
      (θ g.hom).hom.app ((Q Y).obj L) ≫ S₁.map a := (θ g.hom).hom.naturality a
  have hc : S₁.map (A.map c) ≫ (θ f).hom.app (E.obj p) =
      (θ f).hom.app ((Q X).obj N) ≫ S₀.map c := (θ f).hom.naturality c
  have hv : (γ Y).app W ≫ S₁.map ((Q Y).map ζ) =
      QM.map ((Γ Y).mapCochainComplexPlus.map ζ) ≫ (γ Y).app T := ((γ Y).naturality ζ).symm
  have h₁ : q ≫ (θ g.hom).hom.app (A.obj p) ≫ (θ f).hom.app p =
      QM.map ((α g.hom).hom.app L ≫ (α f).hom.app K) ≫ (γ X).app K := by
    dsimp only [q]
    calc
      _ = ((γ Y).app W ≫ S₁.map b ≫ (θ g.hom).hom.app ((Q Y).obj L)) ≫
          S₁.map a ≫ (θ f).hom.app p := by
        simpa only [Category.assoc] using congrArg
          (fun z => (γ Y).app W ≫ S₁.map b ≫ z ≫ (θ f).hom.app p) ha
      _ = QM.map ((α g.hom).hom.app L) ≫ (γ Y).app L ≫ S₁.map a ≫ (θ f).hom.app p := by
        rw [derivedSectionsImageIso_unit]; simp only [Category.assoc]
      _ = _ := by rw [QM.map_comp, Category.assoc, derivedSectionsImageIso_unit]
  have h₂ : q ≫ S₁.map r ≫ (θ f).hom.app (E.obj p) ≫ (θ e.hom).hom.app p =
      QM.map ((Γ Y).mapCochainComplexPlus.map ζ ≫ (α f).hom.app N ≫ (α e.hom).hom.app K) ≫ (γ X).app K := by
    dsimp only [q]
    calc
      _ = (γ Y).app W ≫ S₁.map (b ≫ B.map a ≫ r) ≫
          (θ f).hom.app (E.obj p) ≫ (θ e.hom).hom.app p := by simp only [S₁.map_comp, Category.assoc]
      _ = ((γ Y).app W ≫ S₁.map ((Q Y).map ζ)) ≫ S₁.map d ≫
          (S₁.map (A.map c) ≫ (θ f).hom.app (E.obj p)) ≫ (θ e.hom).hom.app p := by
        rw [hr]; simp only [S₁.map_comp, Category.assoc]
      _ = QM.map ((Γ Y).mapCochainComplexPlus.map ζ) ≫
          ((γ Y).app T ≫ S₁.map d ≫ (θ f).hom.app ((Q X).obj N)) ≫ S₀.map c ≫ (θ e.hom).hom.app p := by
        rw [hv, hc]; simp only [Category.assoc]
      _ = QM.map ((Γ Y).mapCochainComplexPlus.map ζ) ≫ QM.map ((α f).hom.app N) ≫
          ((γ X).app N ≫ S₀.map c ≫ (θ e.hom).hom.app p) := by
        rw [derivedSectionsImageIso_unit]; simp only [Category.assoc]
      _ = _ := by rw [derivedSectionsImageIso_unit]; simp only [QM.map_comp, Category.assoc]
  let : Epi q := by dsimp only [q]; infer_instance
  apply (cancel_epi q).mp
  change q ≫ (θ g.hom).hom.app (A.obj p) ≫ (θ f).hom.app p =
    q ≫ S₁.map r ≫ (θ f).hom.app (E.obj p) ≫ (θ e.hom).hom.app p
  rw [h₁, h₂, cochainGlobalRectangle f e g h K]

/-- The genuine action induced by a homeomorphism on global sections commutes
with the canonical comparison along the other sides of a topological rectangle. -/
theorem rationalDerivedSectionsImageIso_deck (A : DerivedCategory.Plus (S X)) :
    (derivedRationalGlobalSectionsPushforwardIso g).hom.app ((I f).obj A) ≫ (θ f).hom.app A =
      (G Y).map ((σ f e g h).hom.app A) ≫ (θ f).hom.app ((I e.hom).obj A) ≫
        (derivedRationalGlobalSectionsPushforwardIso e).hom.app A := by
  let J := (InjectiveObject.ι (S X)).mapCochainComplexPlus
  have : (J ⋙ Q X).EssSurj := (CochainComplex.Plus.localizerMorphism (S X)).essSurj_of_hasRightResolutions (Q X)
  let K := (J ⋙ Q X).objPreimage A
  let ε := (J ⋙ Q X).objObjPreimageIso A
  let l : (I f ⋙ I g.hom) ⋙ G Y ⟶ G X := (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft (I f) (derivedRationalGlobalSectionsPushforwardIso g).hom ≫ (θ f).hom
  let r : (I f ⋙ I g.hom) ⋙ G Y ⟶ G X := Functor.whiskerRight (σ f e g h).hom _ ≫
    (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft (I e.hom) (θ f).hom ≫
    (derivedRationalGlobalSectionsPushforwardIso e).hom
  have hl (B : DerivedCategory.Plus (S X)) : l.app B =
      (derivedRationalGlobalSectionsPushforwardIso g).hom.app ((I f).obj B) ≫ (θ f).hom.app B := by
    change 𝟙 _ ≫ _ = _
    exact Category.id_comp _
  have hr (B : DerivedCategory.Plus (S X)) : r.app B =
      (G Y).map ((σ f e g h).hom.app B) ≫ (θ f).hom.app ((I e.hom).obj B) ≫
        (derivedRationalGlobalSectionsPushforwardIso e).hom.app B := by
    simp only [r, NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
      Functor.associator_hom_app, Category.id_comp]
  have hK : l.app ((J ⋙ Q X).obj K) = r.app ((J ⋙ Q X).obj K) := by
    have (n : ℤ) : Injective ((J.obj K).obj.X n) := (K.obj.X n).2
    rw [hl, hr]
    exact atInjectiveComplex f e g h (J.obj K)
  have hA : l.app A = r.app A := by
    let F := (I f ⋙ I g.hom) ⋙ G Y
    let v := F.mapIso ε
    apply (cancel_epi v.hom).mp
    exact (l.naturality ε.hom).trans ((congrArg (· ≫ (G X).map ε.hom) hK).trans (r.naturality ε.hom).symm)
  exact (hl A).symm.trans (hA.trans (hr A))

#print axioms rationalDerivedSectionsImageIso_deck

end

end MumfordUpstream.RationalDerivedGlobalRectangle
