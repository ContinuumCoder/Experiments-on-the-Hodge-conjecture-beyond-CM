import MumfordUpstream.AdditiveClosedSingleReadout
import MumfordUpstream.DerivedSingleTransportShiftOne

/-! The canonical single coefficient transport for a closed inclusion
commutes with the one-step shift of its normal degree. -/

namespace MumfordUpstream.AdditiveClosedSingleReadout

open CategoryTheory CategoryTheory.Limits TopologicalSpace HomologicalComplex
open MumfordUpstream.ClosedZariskiHypercohomology
open MumfordUpstream.CochainSingleTransportShiftOne
open MumfordUpstream.DerivedSingleShiftOne MumfordUpstream.DerivedSingleTransportShiftOne

noncomputable section
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2300000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev S (X : TopCat.{0}) := X.Sheaf Ab
private abbrev P {X Y : TopCat.{0}} (f : X ⟶ Y) := TopCat.Sheaf.pushforward Ab f
local instance additiveClosedShiftDerived (X : TopCat.{0}) : HasDerivedCategory (S X) := HasDerivedCategory.standard _
local instance additiveClosedShiftPushAdd {X Y : TopCat.{0}} (f : X ⟶ Y) : (P f).Additive := ⟨by intros; rfl⟩
private abbrev Q (A : TopCat.{0}) := DerivedCategory.Plus.Q (C := S A)
private abbrev R {X Y : TopCat.{0}} (f : X ⟶ Y) := (P f).rightDerivedFunctorPlus
local instance (priority := 2000) additiveClosedShiftPushCommShift {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (R f).CommShift ℤ := Functor.instCommShiftPlusRightDerivedFunctorPlusInt (P f)

variable {X Y : TopCat.{0}} (f : X ⟶ Y) (hf : Topology.IsClosedEmbedding f) (L : S X)

private abbrev a (n : ℤ) := (additiveClosedSingleTransport f hf n).app L

private theorem additiveClosedSingle_unit_normalized (n : ℤ) :
    (P f).rightDerivedFunctorPlusUnit.app (boundedSingleObject L n) ≫ (a f hf L n).hom =
      (Q Y).map (boundedSingleMap (P f) L n).hom := by
  let q := boundedSingleObject L n
  let u := (P f).rightDerivedFunctorPlusUnit.app q
  letI : IsIso u := closedPushforward_derivedUnit_isIso f hf q
  unfold a additiveClosedSingleTransport
  simp only [Iso.app_hom,Iso.trans_hom,Iso.symm_hom,NatTrans.comp_app,Functor.isoWhiskerLeft_hom,
    Functor.isoWhiskerRight_hom,Functor.whiskerLeft_app,Functor.whiskerRight_app,Functor.associator_hom_app,
    Functor.associator_inv_app,NatIso.ofComponents_inv_app,Category.assoc,Category.id_comp,Category.comp_id]
  change u ≫ 𝟙 _ ≫ inv u ≫ (Q Y).map (boundedSingleMap (P f) L n).hom = _
  exact (congrArg (u ≫ ·) (Category.id_comp (inv u ≫ (Q Y).map (boundedSingleMap (P f) L n).hom))).trans
    (IsIso.hom_inv_id_assoc u _)

theorem additiveClosedSingleTransport_shiftOne_hom :
    (R f).map (derivedSingleShiftOne L).hom ≫ (a f hf L 1).hom =
      ((R f).commShiftIso (1 : ℤ)).hom.app ((DerivedCategory.Plus.singleFunctor (S X) 2).obj L) ≫
        (shiftFunctor (DerivedCategory.Plus (S Y)) (1 : ℤ)).map (a f hf L 2).hom ≫
          (derivedSingleShiftOne ((P f).obj L)).hom :=
  singleTransport_shiftOne (P f) L (a f hf L 1) (a f hf L 2)
    (additiveClosedSingle_unit_normalized f hf L 1) (additiveClosedSingle_unit_normalized f hf L 2)
    (closedPushforward_derivedUnit_isIso f hf _)

theorem additiveClosedSingleTransport_shiftOne_inv :
    (derivedSingleShiftOne ((P f).obj L)).inv ≫
      (shiftFunctor (DerivedCategory.Plus (S Y)) (1 : ℤ)).map (a f hf L 2).inv ≫
      ((R f).commShiftIso (1 : ℤ)).inv.app ((DerivedCategory.Plus.singleFunctor (S X) 2).obj L) =
    (a f hf L 1).inv ≫ (R f).map (derivedSingleShiftOne L).inv := by
  let x := derivedSingleShiftOne L
  let y := derivedSingleShiftOne ((P f).obj L)
  let c := ((R f).commShiftIso (1 : ℤ)).app ((DerivedCategory.Plus.singleFunctor (S X) 2).obj L)
  let b := (shiftFunctor (DerivedCategory.Plus (S Y)) (1 : ℤ)).mapIso (a f hf L 2)
  have h : (R f).mapIso x ≪≫ a f hf L 1 = c ≪≫ b ≪≫ y :=
    Iso.ext (additiveClosedSingleTransport_shiftOne_hom f hf L)
  change y.inv ≫ b.inv ≫ c.inv = (a f hf L 1).inv ≫ (R f).map x.inv
  exact (Category.assoc y.inv b.inv c.inv).symm.trans (congrArg Iso.inv h).symm

#print axioms additiveClosedSingleTransport_shiftOne_inv

end
end MumfordUpstream.AdditiveClosedSingleReadout
