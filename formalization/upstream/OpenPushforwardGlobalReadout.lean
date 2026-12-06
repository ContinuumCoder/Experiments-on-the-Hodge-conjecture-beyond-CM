import MumfordUpstream.SupportedDerivedRestriction
import MumfordUpstream.RelativeBettiDerivedOpenRestriction
import MumfordUpstream.RationalDerivedGlobalRectangle

/-! Global sections of the derived open direct image, normalized on
sections of a bounded-below flasque complex. -/

namespace MumfordUpstream.OpenPushforwardGlobalReadout

open CategoryTheory CategoryTheory.Limits TopologicalSpace HomologicalComplex
open Mumford.DeligneIntersectionComplex
open MumfordUpstream.FlasqueSectionTruncation MumfordUpstream.CubicSupportBetti
open OAI.AlgebraicTopology.Sheaf

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev A (X : TopCat.{0}) := X.Sheaf Ab
private abbrev Γ (X : TopCat.{0}) := FlasqueBoundedBelow.TopCat.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X
local instance openGlobalSheafDerived (X : TopCat.{0}) : HasDerivedCategory (A X) := HasDerivedCategory.standard _
local instance openGlobalAbDerived : HasDerivedCategory Ab := HasDerivedCategory.standard _
local instance openGlobalSectionsAdditive (X : TopCat.{0}) : (Γ X).Additive := ⟨by intros; rfl⟩
private abbrev F (X : TopCat.{0}) := (Γ X).rightDerivedFunctorPlus

variable {X : TopCat.{0}} (V : Opens X)

private abbrev Y := TopCat.of V
local instance openGlobalYDerived : HasDerivedCategory (A (Y V)) := HasDerivedCategory.standard _
local instance openGlobalYSectionsAdditive : (Γ (Y V)).Additive := ⟨by intros; rfl⟩
private abbrev J := TopCat.Sheaf.pushforward Ab V.inclusion'
private abbrev R := V.isOpenEmbedding.sheafPullback Ab
local instance : (J V).Additive := ⟨by intros; rfl⟩

private instance : (J V).PreservesInjectiveObjects := by
  let a : R V ⊣ J V := OpenRestriction.TopCat.openSheafRestrictionAdjunction X V
  let : PreservesFiniteLimits (R V) := OpenRestriction.TopCat.openSheafRestriction_preservesFiniteLimits X V
  let : (R V).PreservesMonomorphisms := inferInstance
  exact Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms a

private abbrev H (n : ℤ) := DerivedCategory.Plus.homologyFunctor Ab n
private abbrev Qa := DerivedCategory.Plus.Q (C := Ab)
private abbrev Q (T : TopCat.{0}) := DerivedCategory.Plus.Q (C := A T)

def openPushforwardDerivedGlobalIso :
    (J V).rightDerivedFunctorPlus ⋙ F X ≅ F (Y V) :=
  (rightDerivedCompositionIsoOfPreservesInjectives (J V) (Γ X)).symm

theorem openPushforwardDerivedGlobalIso_unit (K : CochainComplex.Plus (A (Y V))) :
    (Γ X).rightDerivedFunctorPlusUnit.app ((J V).mapCochainComplexPlus.obj K) ≫
      (F X).map ((J V).rightDerivedFunctorPlusUnit.app K) ≫
      (openPushforwardDerivedGlobalIso V).hom.app ((Q (Y V)).obj K) =
      (Γ (Y V)).rightDerivedFunctorPlusUnit.app K := by
  let e := (rightDerivedCompositionIsoOfPreservesInjectives (J V) (Γ X)).app ((Q (Y V)).obj K)
  let u := (Γ (Y V)).rightDerivedFunctorPlusUnit.app K
  let h := rightDerivedCompositionOfPreservesInjectives_unit_app (J V) (Γ X) K
  change _ ≫ _ ≫ e.inv = u
  have h' := congrArg (· ≫ e.inv) h.symm
  exact (Category.assoc _ _ _).symm.trans
    (h'.trans ((Category.assoc _ _ _).trans ((congrArg (u ≫ ·) e.hom_inv_id).trans (Category.comp_id _))))

theorem openPushforwardDerivedGlobalIso_readout (K : CochainComplex.Plus (A (Y V))) (n a : ℤ)
    [K.obj.IsStrictlyGE a] [((J V).mapCochainComplexPlus.obj K).obj.IsStrictlyGE a]
    (hK : ∀ j, (K.obj.X j).IsFlasque) :
    let L := (J V).mapCochainComplexPlus.obj K
    let hL : ∀ j, (L.obj.X j).IsFlasque := fun j => ⟨fun i => (hK j).epi ((Opens.map V.inclusion').op.map i)⟩
    (H n).map ((F X).map ((J V).rightDerivedFunctorPlusUnit.app K) ≫
      (openPushforwardDerivedGlobalIso V).hom.app ((Q (Y V)).obj K)) ≫
      (sectionComparison (Y V) K n a hK).hom = (sectionComparison X L n a hL).hom := by
  intro L hL
  let u := (Γ X).rightDerivedFunctorPlusUnit.app L
  let v := (Γ (Y V)).rightDerivedFunctorPlusUnit.app K
  let m := (F X).map ((J V).rightDerivedFunctorPlusUnit.app K) ≫
    (openPushforwardDerivedGlobalIso V).hom.app ((Q (Y V)).obj K)
  let : IsIso u := globalUnit_isIso_of_flasque L a hL
  let : IsIso v := globalUnit_isIso_of_flasque K a hK
  have h : u ≫ m = v := openPushforwardDerivedGlobalIso_unit V K
  have h' : m ≫ inv v = inv u := by
    apply (cancel_epi u).mp
    rw [← Category.assoc,h,IsIso.hom_inv_id,IsIso.hom_inv_id]
  let D := DerivedCategory.homologyFunctorFactors Ab n
  change (H n).map m ≫ (H n).map (inv v) ≫ D.hom.app _ =
    (H n).map (inv u) ≫ D.hom.app _
  rw [← (H n).map_comp_assoc,h']
  rfl

#print axioms openPushforwardDerivedGlobalIso_readout

end
end MumfordUpstream.OpenPushforwardGlobalReadout
