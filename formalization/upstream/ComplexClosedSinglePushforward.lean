import MumfordUpstream.ComplexSheafPushforwardComparison
import MumfordUpstream.ClosedZariskiHypercohomology
import MumfordUpstream.AdditiveClosedSingleReadout
import MumfordUpstream.ComplexClosedGlobalNormalization

/-! The forgetful comparison on a closed single sheaf is the
ordinary cochain comparison, before removing the normal degree. -/

namespace MumfordUpstream.ComplexClosedSinglePushforward

open CategoryTheory CategoryTheory.Limits TopologicalSpace HomologicalComplex
open Mumford.DeligneIntersectionComplex
open MumfordUpstream.ComplexSheafPushforwardComparison
open MumfordUpstream.ComplexClosedGlobalNormalization
open MumfordUpstream.ClosedZariskiHypercohomology
open MumfordUpstream.AdditiveClosedSingleReadout
open OAI.AlgebraicGeometry.Comparison.Betti

noncomputable section
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000
set_option maxRecDepth 12500

private abbrev C := ModuleCat.{0} ℂ
private abbrev B := AddCommGrpCat.{0}
private abbrev S (X : TopCat.{0}) := X.Sheaf C
private abbrev A (X : TopCat.{0}) := X.Sheaf B
private abbrev U := complexSheafUnderlying
private abbrev Pc {X Y : TopCat.{0}} (i : X ⟶ Y) := TopCat.Sheaf.pushforward C i
private abbrev Pa {X Y : TopCat.{0}} (i : X ⟶ Y) := TopCat.Sheaf.pushforward B i
private abbrev Chr := ComplexShape.up ℤ

set_option allowUnsafeReducibility true in
attribute [local reducible] complexSheafUnderlying TopCat.Sheaf

local instance complexClosedSingleCAdd {X Y : TopCat.{0}} (i : X ⟶ Y) : (Pc i).Additive := ⟨by intros; rfl⟩
local instance complexClosedSingleAAdd {X Y : TopCat.{0}} (i : X ⟶ Y) : (Pa i).Additive := ⟨by intros; rfl⟩
local instance complexClosedSingleUAdd (X : TopCat.{0}) : (U X).Additive := complexSheafUnderlying_additive X

abbrev boundedSingle {D : Type*} [Category D] [Abelian D] (L : D) (n : ℤ) :
    CochainComplex.Plus D := ⟨(CochainComplex.singleFunctor D n).obj L, ⟨n,inferInstance⟩⟩

def boundedSingleMapIso {D E : Type*} [Category D] [Abelian D] [Category E] [Abelian E]
    (F : D ⥤ E) [F.Additive] (L : D) (n : ℤ) :
    F.mapCochainComplexPlus.obj (boundedSingle L n) ≅ boundedSingle (F.obj L) n :=
  (CochainComplex.Plus.fullyFaithfulι E).preimageIso ((singleMapHomologicalComplex F Chr n).app L)

theorem boundedSingleMapIso_hom_f {D E : Type*} [Category D] [Abelian D] [Category E] [Abelian E]
    (F : D ⥤ E) [F.Additive] (L : D) (n : ℤ) :
    (boundedSingleMapIso F L n).hom.hom.f n =
      F.map (singleObjXSelf Chr n L).hom ≫ (singleObjXSelf Chr n (F.obj L)).inv := by
  let v : (F.mapCochainComplexPlus.obj (boundedSingle L n)).obj ⟶ (boundedSingle (F.obj L) n).obj :=
    (singleMapHomologicalComplex F Chr n).hom.app L
  have h : (CochainComplex.Plus.ι E).map (boundedSingleMapIso F L n).hom = v :=
    (CochainComplex.Plus.fullyFaithfulι E).map_preimage
      (X := F.mapCochainComplexPlus.obj (boundedSingle L n)) (Y := boundedSingle (F.obj L) n) v
  exact (congrArg (fun t => t.f n) h).trans (singleMapHomologicalComplex_hom_app_self F Chr n L)

theorem boundedSingleMapIso_inv_f {D E : Type*} [Category D] [Abelian D] [Category E] [Abelian E]
    (F : D ⥤ E) [F.Additive] (L : D) (n : ℤ) :
    (boundedSingleMapIso F L n).inv.hom.f n =
      (singleObjXSelf Chr n (F.obj L)).hom ≫ F.map (singleObjXSelf Chr n L).inv := by
  let v : (boundedSingle (F.obj L) n).obj ⟶ (F.mapCochainComplexPlus.obj (boundedSingle L n)).obj :=
    (singleMapHomologicalComplex F Chr n).inv.app L
  have h : (CochainComplex.Plus.ι E).map (boundedSingleMapIso F L n).inv = v :=
    (CochainComplex.Plus.fullyFaithfulι E).map_preimage
      (X := boundedSingle (F.obj L) n) (Y := F.mapCochainComplexPlus.obj (boundedSingle L n)) v
  exact (congrArg (fun t => t.f n) h).trans (singleMapHomologicalComplex_inv_app_self F Chr n L)

variable {X Y : TopCat.{0}} (i : X ⟶ Y) (L : S X) (n : ℤ)

theorem underlyingCochain_closedSingle :
    underlyingCochainToPushforward i (boundedSingleMapIso (Pc i) L n).inv ≫
      (Pa i).mapCochainComplexPlus.map (boundedSingleMapIso (U X) L n).hom =
    (boundedSingleMapIso (U Y) ((Pc i).obj L) n).hom ≫
      (boundedSingleMapIso (Pa i) ((U X).obj L) n).inv := by
  apply (CochainComplex.Plus.ι (A Y)).map_injective
  apply HomologicalComplex.Hom.ext
  funext k
  by_cases hk : k = n
  · subst k
    let a := boundedSingleMapIso (Pc i) L n
    let b := boundedSingleMapIso (U X) L n
    let c := boundedSingleMapIso (U Y) ((Pc i).obj L) n
    let d := boundedSingleMapIso (Pa i) ((U X).obj L) n
    let η := (mapCochainComplexPlusCompNatIso (Pc i) (U Y) (pushforwardUnderlyingIso i)).hom
    have hη : (η.app (boundedSingle L n)).hom.f n = 𝟙 _ :=
      mapCochainComplexPlusCompNatIso_hom_f (Pc i) (U Y) (pushforwardUnderlyingIso i) (boundedSingle L n) n
    have hcomp : (U Y).map (a.inv.hom.f n) ≫ (η.app (boundedSingle L n)).hom.f n =
        (U Y).map (a.inv.hom.f n) :=
      (congrArg ((U Y).map (a.inv.hom.f n) ≫ ·) hη).trans (Category.comp_id _)
    change ((U Y).map (a.inv.hom.f n) ≫ (η.app (boundedSingle L n)).hom.f n) ≫
      (Pa i).map (b.hom.hom.f n) = c.hom.hom.f n ≫ d.inv.hom.f n
    rw [hcomp,boundedSingleMapIso_inv_f,boundedSingleMapIso_hom_f,
      boundedSingleMapIso_hom_f,boundedSingleMapIso_inv_f]
    let s := (singleObjXSelf Chr n ((Pc i).obj L)).hom
    let e := singleObjXSelf Chr n L
    let t := singleObjXSelf Chr n ((U X).obj L)
    let u := singleObjXSelf Chr n ((Pa i).obj ((U X).obj L))
    change (U Y).map (s ≫ (Pc i).map e.inv) ≫ (Pa i).map ((U X).map e.hom ≫ t.inv) =
      ((U Y).map s ≫ u.inv) ≫ u.hom ≫ (Pa i).map t.inv
    simp only [(U Y).map_comp,(Pa i).map_comp,Category.assoc,u.inv_hom_id_assoc]
    change (U Y).map s ≫ (Pa i).map ((U X).map e.inv) ≫
      (Pa i).map ((U X).map e.hom) ≫ (Pa i).map t.inv = _
    rw [← (Pa i).map_comp_assoc,← (U X).map_comp,e.inv_hom_id,(U X).map_id,(Pa i).map_id,Category.id_comp]
  · exact ((U Y).map_isZero (isZero_single_obj_X Chr n ((Pc i).obj L) k hk)).eq_of_src _ _

#print axioms underlyingCochain_closedSingle

end
end MumfordUpstream.ComplexClosedSinglePushforward
