import MumfordUpstream.AdditiveDerivedConstantHomeomorphism
import MumfordUpstream.DerivedSectionsComposition
import MumfordUpstream.DerivedExactCoefficientGlobalSquare
import MumfordUpstream.OpenPushforwardGlobalReadout
import MumfordUpstream.AdditiveOpenGlobalRectangle

/-! Coherence of the global sections comparisons for actual continuous
direct images. The open localization uses this same comparison. -/

namespace MumfordUpstream.ComplexSupportInjective

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Mumford.DeligneIntersectionComplex MumfordUpstream.ZariskiLowDegreeLeray
open MumfordUpstream.DerivedPushforwardCoefficient
open MumfordUpstream.DerivedExactCoefficientGlobalSquare
open MumfordUpstream.AdditiveOpenGlobalRectangle
open MumfordUpstream.OpenPushforwardGlobalReadout
open OAI.AlgebraicTopology.Sheaf

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2800000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev A (X : TopCat.{0}) := X.Sheaf Ab
private abbrev Γ (X : TopCat.{0}) := FlasqueBoundedBelow.TopCat.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X
local instance globalCompositionDerived (X : TopCat.{0}) : HasDerivedCategory (A X) := HasDerivedCategory.standard _
local instance globalCompositionCoefficientDerived : HasDerivedCategory Ab := HasDerivedCategory.standard _
local instance globalCompositionSectionsAdditive (X : TopCat.{0}) : (Γ X).Additive := ⟨by intros; rfl⟩
private abbrev G (X : TopCat.{0}) := (Γ X).rightDerivedFunctorPlus
private abbrev P {X Y : TopCat.{0}} (f : X ⟶ Y) := TopCat.Sheaf.pushforward Ab f
local instance globalCompositionPushAdditive {X Y : TopCat.{0}} (f : X ⟶ Y) : (P f).Additive := ⟨by intros; rfl⟩
local instance globalCompositionPushInjective {X Y : TopCat.{0}} (f : X ⟶ Y) : (P f).PreservesInjectiveObjects :=
  sheafPushforward_preservesInjectiveObjects f
private abbrev R {X Y : TopCat.{0}} (f : X ⟶ Y) := (P f).rightDerivedFunctorPlus
private abbrev Q (X : TopCat.{0}) := DerivedCategory.Plus.Q (C := A X)
private abbrev K (X : TopCat.{0}) := (Q X).obj
  (MumfordUpstream.PositiveCochainDerivedDirectImage.positiveComplex
    ((CochainComplex.single₀ (A X)).obj (complexSupportConstant X)))

private abbrev additiveGlobalPushforwardIso := @additiveDerivedSections_pushforwardIso

theorem additiveGlobalPushforwardIso_composition {X Y Z : TopCat.{0}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (M : DerivedCategory.Plus (A X)) :
    (G Z).map ((additiveDerivedPushforwardComposition f g).hom.app M) ≫
      (additiveGlobalPushforwardIso g).hom.app ((R f).obj M) ≫
      (additiveGlobalPushforwardIso f).hom.app M =
      (additiveGlobalPushforwardIso (f ≫ g)).hom.app M := by
  let a : P f ⋙ P g ≅ P (f ≫ g) := Iso.refl _
  let b : P g ⋙ Γ Z ≅ Γ Y := Iso.refl _
  let c : P f ⋙ Γ Y ≅ Γ X := Iso.refl _
  let d : P (f ≫ g) ⋙ Γ Z ≅ Γ X := Iso.refl _
  have ha : (derivedPushSectionsIso (P f) (P g) (P (f ≫ g)) a).hom =
      (additiveDerivedPushforwardComposition f g).inv := by
    simp only [a,derivedPushSectionsIso,Iso.trans_hom,Iso.symm_hom,
      rightDerivedNatIso_refl_hom,Category.comp_id,additiveDerivedPushforwardComposition]
  have hb : (derivedPushSectionsIso (P g) (Γ Z) (Γ Y) b).hom = (additiveGlobalPushforwardIso g).hom := by
    simp only [b,derivedPushSectionsIso,Iso.trans_hom,Iso.symm_hom,
      rightDerivedNatIso_refl_hom,Category.comp_id,additiveGlobalPushforwardIso,additiveDerivedSections_pushforwardIso]
  have hc : (derivedPushSectionsIso (P f) (Γ Y) (Γ X) c).hom = (additiveGlobalPushforwardIso f).hom := by
    simp only [c,derivedPushSectionsIso,Iso.trans_hom,Iso.symm_hom,
      rightDerivedNatIso_refl_hom,Category.comp_id,additiveGlobalPushforwardIso,additiveDerivedSections_pushforwardIso]
  have hd : (derivedPushSectionsIso (P (f ≫ g)) (Γ Z) (Γ X) d).hom =
      (additiveGlobalPushforwardIso (f ≫ g)).hom := by
    simp only [d,derivedPushSectionsIso,Iso.trans_hom,Iso.symm_hom,
      rightDerivedNatIso_refl_hom,Category.comp_id,additiveGlobalPushforwardIso,additiveDerivedSections_pushforwardIso]
  have h := derivedPushSectionsIso_composition (P f) (P g) (P (f ≫ g)) (Γ Z) (Γ Y) (Γ X) a b c d
    (fun N => by simp [a,b,c,d]) M
  rw [ha,hb,hc,hd] at h
  let e := (G Z).mapIso ((additiveDerivedPushforwardComposition f g).app M)
  change e.inv ≫ _ = _ at h
  change e.hom ≫ _ = _
  rw [← h,e.hom_inv_id_assoc]

/-- Global sections pull back along a homeomorphism through the same
map of standard constants as ordinary derived restriction. -/
def additiveGlobalConstantPullback {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (G Y).obj (K Y) ⟶ (G X).obj (K X) :=
  (G Y).map (derivedComplexConstantRestriction f) ≫
    (additiveGlobalPushforwardIso f).hom.app (K X)

theorem additiveGlobalConstantPullback_isIso {X Y : TopCat.{0}} (e : X ≅ Y) :
    IsIso (additiveGlobalConstantPullback e.hom) := by
  let : IsIso (derivedComplexConstantRestriction e.hom) := derivedComplexConstantRestriction_isIso e
  dsimp only [additiveGlobalConstantPullback]
  infer_instance

theorem globalRestrictionThroughHomeomorphism {X Y : TopCat.{0}} (U : Opens Y)
    (e : X ≅ (Opens.toTopCat Y).obj U) (j : X ⟶ Y) (h : j = e.hom ≫ U.inclusion') :
    let S := (Opens.toTopCat Y).obj U
    let U₀ := additiveConstantInDerived S
    (G Y).map (derivedRestrictionThroughHomeomorphism U e j h).hom ≫
      (openPushforwardDerivedGlobalIso U).hom.app U₀ =
      (additiveGlobalPushforwardIso j).hom.app (K X) ≫
        (@asIso _ _ _ _ (additiveGlobalConstantPullback e.hom) (additiveGlobalConstantPullback_isIso e)).inv ≫
        (G S).map (constantEmbeddingChange S).hom := by
  subst j
  let S := (Opens.toTopCat Y).obj U
  let J := U.inclusion'
  let r := R J
  let c := @asIso _ _ _ _ (derivedComplexConstantRestriction e.hom) (derivedComplexConstantRestriction_isIso e)
  let b := constantEmbeddingChange S
  let d := (additiveDerivedPushforwardComposition e.hom J).hom.app (K X)
  let v := (additiveGlobalPushforwardIso J).hom
  let l := @asIso _ _ _ _ (additiveGlobalConstantPullback e.hom) (additiveGlobalConstantPullback_isIso e)
  have hl : l.inv = (additiveGlobalPushforwardIso e.hom).inv.app (K X) ≫ (G S).map c.inv := by
    apply (cancel_epi l.hom).mp
    change l.hom ≫ l.inv = ((G S).map c.hom ≫ (additiveGlobalPushforwardIso e.hom).hom.app (K X)) ≫ _
    simp only [Category.assoc,Iso.hom_inv_id_app_assoc,l.hom_inv_id,← Functor.map_comp,c.hom_inv_id]
    exact ((G S).map_id _).symm
  have ho : (derivedRestrictionThroughHomeomorphism U e (e.hom ≫ J) rfl).hom =
      d ≫ r.map (c.inv ≫ b.hom) := by
    simp [derivedRestrictionThroughHomeomorphism,derivedRestrictionViaHomeomorphism,d,c,b,r]
    rfl
  have hn : (G Y).map (r.map (c.inv ≫ b.hom)) ≫ v.app (additiveConstantInDerived S) =
      v.app ((R e.hom).obj (K X)) ≫ (G S).map (c.inv ≫ b.hom) :=
    v.naturality (c.inv ≫ b.hom)
  change (G Y).map (derivedRestrictionThroughHomeomorphism U e (e.hom ≫ J) rfl).hom ≫
      v.app (additiveConstantInDerived S) =
    (additiveGlobalPushforwardIso (e.hom ≫ J)).hom.app (K X) ≫ l.inv ≫ (G S).map b.hom
  rw [ho,(G Y).map_comp,Category.assoc,hn,(G S).map_comp,hl]
  have hc := additiveGlobalPushforwardIso_composition e.hom J (K X)
  rw [← hc]
  simp only [Category.assoc,Iso.hom_inv_id_app_assoc]
  rfl

#print axioms additiveGlobalPushforwardIso_composition
#print axioms globalRestrictionThroughHomeomorphism

end
end MumfordUpstream.ComplexSupportInjective
