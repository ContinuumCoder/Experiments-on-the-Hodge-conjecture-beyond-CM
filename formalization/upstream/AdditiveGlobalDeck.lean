import MumfordUpstream.SupportedInjectiveSectionsDeck

/-! # Normalization of derived global sections under a homeomorphism -/

namespace MumfordUpstream.AdditiveGlobalDeck

open CategoryTheory CategoryTheory.Limits TopologicalSpace HomologicalComplex
open Mumford.DeligneIntersectionComplex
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

private def pushforwardEquivalence : ASh X ≌ ASh Y :=
  CategoryTheory.Equivalence.mk (P e) (TopCat.Sheaf.pushforward Ab e.inv)
    (eqToIso (congrArg (TopCat.Sheaf.pushforward Ab) e.hom_inv_id.symm))
    (eqToIso (congrArg (TopCat.Sheaf.pushforward Ab) e.inv_hom_id))

local instance : (P e).IsEquivalence := (pushforwardEquivalence e).isEquivalence_functor
local instance : (P e).PreservesInjectiveObjects := Functor.preservesInjectiveObjects_of_isEquivalence

private abbrev P' := (P e).rightDerivedFunctorPlus
private abbrev Q (T : TopCat.{0}) := DerivedCategory.Plus.Q (C := ASh T)
private abbrev QA := DerivedCategory.Plus.Q (C := Ab)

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
