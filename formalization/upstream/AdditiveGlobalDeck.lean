import MumfordUpstream.SupportedInjectiveSectionsDeck
import MumfordUpstream.FlasqueSectionTruncation

/-! # Normalization of derived global sections under a homeomorphism -/

namespace MumfordUpstream.AdditiveGlobalDeck

open CategoryTheory CategoryTheory.Limits TopologicalSpace HomologicalComplex
open Mumford.DeligneIntersectionComplex
open MumfordUpstream.FlasqueSectionTruncation MumfordUpstream.CubicSupportBetti
open OAI.AlgebraicTopology.Sheaf

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev ASh (X : TopCat.{0}) := X.Sheaf Ab
private abbrev Γ (X : TopCat.{0}) := FlasqueBoundedBelow.TopCat.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X
local instance sheafDerived (X : TopCat.{0}) : HasDerivedCategory (ASh X) := HasDerivedCategory.standard _
local instance addDerived : HasDerivedCategory Ab := HasDerivedCategory.standard _

local instance pushforwardAdditive {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (TopCat.Sheaf.pushforward Ab f).Additive where
  map_add := by intros; rfl

variable {X Y : TopCat.{0}} (e : X ≅ Y)

private abbrev P := TopCat.Sheaf.pushforward Ab e.hom

def additivePushforwardEquivalence : ASh X ≌ ASh Y :=
  CategoryTheory.Equivalence.mk (P e) (TopCat.Sheaf.pushforward Ab e.inv)
    (eqToIso (congrArg (TopCat.Sheaf.pushforward Ab) e.hom_inv_id.symm))
    (eqToIso (congrArg (TopCat.Sheaf.pushforward Ab) e.inv_hom_id))

local instance : (P e).IsEquivalence := (additivePushforwardEquivalence e).isEquivalence_functor
local instance : (P e).PreservesInjectiveObjects := Functor.preservesInjectiveObjects_of_isEquivalence

private abbrev P' := (P e).rightDerivedFunctorPlus
private abbrev Q (T : TopCat.{0}) := DerivedCategory.Plus.Q (C := ASh T)
private abbrev QA := DerivedCategory.Plus.Q (C := Ab)

private def additiveDerivedPushforwardIdIso (X : TopCat.{0}) :
    (TopCat.Sheaf.pushforward Ab (𝟙 X)).rightDerivedFunctorPlus ≅ 𝟭 (DerivedCategory.Plus (ASh X)) := by
  let F := TopCat.Sheaf.pushforward Ab (𝟙 X)
  let r : Q X ⋙ 𝟭 _ ≅ F.mapCochainComplexPlus ⋙ Q X := Iso.refl _
  let W := CochainComplex.Plus.quasiIso (ASh X)
  have := Functor.isRightDerivedFunctor_of_inverts W (𝟭 _) r
  exact Functor.rightDerivedUnique F.rightDerivedFunctorPlus (𝟭 _) F.rightDerivedFunctorPlusUnit r.inv W

/-- Direct image by a homeomorphism induces the equivalence on the
actual bounded-below derived categories of additive sheaves. -/
def additiveDerivedPushforwardEquivalence : DerivedCategory.Plus (ASh X) ≌ DerivedCategory.Plus (ASh Y) := by
  let F := P e
  let G := P e.symm
  let : G.IsEquivalence := (additivePushforwardEquivalence e.symm).isEquivalence_functor
  let η := (rightDerivedCompositionIsoOfPreservesInjectives F G).symm ≪≫
    rightDerivedNatIso (show F ⋙ G ≅ TopCat.Sheaf.pushforward Ab (𝟙 X) from
      eqToIso (congrArg (TopCat.Sheaf.pushforward Ab) e.hom_inv_id)) ≪≫ additiveDerivedPushforwardIdIso X
  let ε := (rightDerivedCompositionIsoOfPreservesInjectives G F).symm ≪≫
    rightDerivedNatIso (show G ⋙ F ≅ TopCat.Sheaf.pushforward Ab (𝟙 Y) from
      eqToIso (congrArg (TopCat.Sheaf.pushforward Ab) e.inv_hom_id)) ≪≫ additiveDerivedPushforwardIdIso Y
  exact CategoryTheory.Equivalence.mk F.rightDerivedFunctorPlus G.rightDerivedFunctorPlus η.symm ε

/-- Derived global sections of homeomorphic direct image agree with derived
global sections on the source. -/
def additiveDerivedGlobalPushforwardIso :
    P' e ⋙ (Γ Y).rightDerivedFunctorPlus ≅ (Γ X).rightDerivedFunctorPlus :=
  (rightDerivedCompositionIsoOfPreservesInjectives (P e) (Γ Y)).symm

/-- The global comparison on a geometric cochain model uses the same
canonical units as the exact homeomorphic direct image. -/
theorem additiveDerivedGlobalPushforwardIso_unit (L : CochainComplex.Plus (ASh X)) :
    (Γ X).rightDerivedFunctorPlusUnit.app L ≫
      (additiveDerivedGlobalPushforwardIso e).inv.app ((Q X).obj L) =
    (Γ Y).rightDerivedFunctorPlusUnit.app ((P e).mapCochainComplexPlus.obj L) ≫
      (Γ Y).rightDerivedFunctorPlus.map ((P e).rightDerivedFunctorPlusUnit.app L) :=
  rightDerivedCompositionOfPreservesInjectives_unit_app (P e) (Γ Y) L

theorem additiveDerivedGlobalPushforwardIso_readout (K : CochainComplex.Plus (ASh X)) (n a : ℤ)
    [K.obj.IsStrictlyGE a] [((P e).mapCochainComplexPlus.obj K).obj.IsStrictlyGE a]
    (hK : ∀ j, (K.obj.X j).IsFlasque) :
    let L := (P e).mapCochainComplexPlus.obj K
    let hL : ∀ j, (L.obj.X j).IsFlasque := fun j => ⟨fun i => (hK j).epi ((Opens.map e.hom).op.map i)⟩
    let H := DerivedCategory.Plus.homologyFunctor Ab n
    H.map ((Γ Y).rightDerivedFunctorPlus.map ((P e).rightDerivedFunctorPlusUnit.app K) ≫
      (additiveDerivedGlobalPushforwardIso e).hom.app ((Q X).obj K)) ≫
      (sectionComparison X K n a hK).hom = (sectionComparison Y L n a hL).hom := by
  intro L hL H
  let u := (Γ Y).rightDerivedFunctorPlusUnit.app L
  let v := (Γ X).rightDerivedFunctorPlusUnit.app K
  let m := (Γ Y).rightDerivedFunctorPlus.map ((P e).rightDerivedFunctorPlusUnit.app K) ≫
    (additiveDerivedGlobalPushforwardIso e).hom.app ((Q X).obj K)
  let : IsIso u := globalUnit_isIso_of_flasque L a hL
  let : IsIso v := globalUnit_isIso_of_flasque K a hK
  have h : u ≫ m = v := by
    let t := (additiveDerivedGlobalPushforwardIso e).app ((Q X).obj K)
    let j := (Γ Y).rightDerivedFunctorPlus.map ((P e).rightDerivedFunctorPlusUnit.app K)
    have hh : v ≫ t.inv = u ≫ j := additiveDerivedGlobalPushforwardIso_unit e K
    change u ≫ (j ≫ t.hom) = v
    calc
      _ = (u ≫ j) ≫ t.hom := (Category.assoc _ _ _).symm
      _ = (v ≫ t.inv) ≫ t.hom := congrArg (· ≫ t.hom) hh.symm
      _ = _ := (Category.assoc _ _ _).trans
        ((congrArg (v ≫ ·) t.inv_hom_id).trans (Category.comp_id v))
  have h' : m ≫ inv v = inv u := by
    apply (cancel_epi u).mp
    rw [← Category.assoc,h,IsIso.hom_inv_id,IsIso.hom_inv_id]
  let D := DerivedCategory.homologyFunctorFactors Ab n
  change H.map m ≫ H.map (inv v) ≫ D.hom.app _ = H.map (inv u) ≫ D.hom.app _
  rw [← H.map_comp_assoc,h']
  rfl

#print axioms additiveDerivedGlobalPushforwardIso_readout

/-- A cochain pullback into the homeomorphic direct image induces its actual
map of global sections under the canonical derived global comparison. -/
theorem additiveDerivedGlobal_geometricPullback
    {K : CochainComplex.Plus (ASh Y)} {L : CochainComplex.Plus (ASh X)}
    (a : K ⟶ (P e).mapCochainComplexPlus.obj L) :
    (Γ Y).rightDerivedFunctorPlusUnit.app K ≫
        (Γ Y).rightDerivedFunctorPlus.map ((Q Y).map a ≫ (P e).rightDerivedFunctorPlusUnit.app L) ≫
        (additiveDerivedGlobalPushforwardIso e).hom.app ((Q X).obj L) =
      QA.map ((Γ Y).mapCochainComplexPlus.map a) ≫
        (Γ X).rightDerivedFunctorPlusUnit.app L := by
  let D := (Γ Y).rightDerivedFunctorPlus
  let u := (Γ Y).rightDerivedFunctorPlusUnit.app K
  let v := (Γ Y).rightDerivedFunctorPlusUnit.app ((P e).mapCochainComplexPlus.obj L)
  let w := (Γ X).rightDerivedFunctorPlusUnit.app L
  let c := (P e).rightDerivedFunctorPlusUnit.app L
  let t := (additiveDerivedGlobalPushforwardIso e).app ((Q X).obj L)
  let aD := (Q Y).map a
  let aG := QA.map ((Γ Y).mapCochainComplexPlus.map a)
  have hu : aG ≫ v = u ≫ D.map aD := (Γ Y).rightDerivedFunctorPlusUnit.naturality a
  have hv : w ≫ t.inv = v ≫ D.map c := additiveDerivedGlobalPushforwardIso_unit e L
  change u ≫ D.map (aD ≫ c) ≫ t.hom = aG ≫ w
  calc
    _ = (u ≫ D.map aD) ≫ D.map c ≫ t.hom := by rw [D.map_comp]; simp only [Category.assoc]
    _ = aG ≫ (v ≫ D.map c) ≫ t.hom := by rw [← hu]; simp only [Category.assoc]
    _ = aG ≫ (w ≫ t.inv) ≫ t.hom := congrArg (fun z => aG ≫ z ≫ t.hom) hv.symm
    _ = _ := by simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

#print axioms additiveDerivedGlobal_geometricPullback

end

end MumfordUpstream.AdditiveGlobalDeck
