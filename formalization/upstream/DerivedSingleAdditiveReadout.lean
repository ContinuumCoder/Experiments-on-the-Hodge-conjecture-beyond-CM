import Mumford.TwoTermHypercohomology

/-! A map from a single-term complex sends its coefficient to the
class of the corresponding actual cycle. -/

namespace MumfordUpstream.DerivedSingleAdditiveReadout

open CategoryTheory HomologicalComplex
open Mumford.DerivedSingleUnit Mumford.TwoTermHypercohomology

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000

variable {A : Type*} [Category A] [Abelian A] [HasDerivedCategory A]

private theorem singleHomologyIso_inv (B : A) (n : ℤ) :
    ((DerivedCategory.singleFunctorCompHomologyFunctorIso A n).app B).inv ≫
      (DerivedCategory.homologyFunctorFactors A n).hom.app ((CochainComplex.singleFunctor A n).obj B) =
    (singleObjHomologySelfIso (.up ℤ) n B).inv := by
  let e := (DerivedCategory.singleFunctorCompHomologyFunctorIso A n).app B
  let t := (DerivedCategory.homologyFunctorFactors A n).app ((CochainComplex.singleFunctor A n).obj B)
  let i := singleObjHomologySelfIso (.up ℤ) n B
  change e.inv ≫ t.hom = i.inv
  have h : e.hom = t.hom ≫ i.hom := by
    unfold e t i DerivedCategory.singleFunctorCompHomologyFunctorIso
    simp only [Iso.trans_hom,Iso.app_hom,DerivedCategory.singleFunctorsPostcompQIso,Iso.refl_hom,NatTrans.id_app,
      Functor.isoWhiskerRight_hom,Functor.mapIso_refl,Functor.isoWhiskerLeft_hom,Functor.whiskerRight_app,
      Functor.whiskerLeft_app,Functor.associator_hom_app,NatTrans.comp_app]
    let F := DerivedCategory.homologyFunctor A n
    let L := (CochainComplex.singleFunctor A n).obj B
    let Y := (DerivedCategory.Q (C := A)).obj L
    let s := (DerivedCategory.homologyFunctorFactors A n).hom.app L ≫ (singleObjHomologySelfIso (.up ℤ) n B).hom
    change F.map (𝟙 Y) ≫ 𝟙 (F.obj Y) ≫ s = s
    simp only [F.map_id,Category.id_comp]
  apply (cancel_mono i.hom).mp
  rw [Category.assoc,← h,e.inv_hom_id,i.inv_hom_id]
  rfl

theorem singleDerivedHomology_fromCycle (B : A) (n : ℤ)
    {L : CochainComplex.Plus A} (g : single B n ⟶ L)
    (c : B ⟶ L.obj.cycles n)
    (hc : c ≫ L.obj.iCycles n = (singleObjXSelf (.up ℤ) n B).inv ≫ g.hom.f n) :
    ((DerivedCategory.singleFunctorCompHomologyFunctorIso A n).app B).inv ≫
      (DerivedCategory.Plus.homologyFunctor A n).map ((DerivedCategory.Plus.Q (C := A)).map g) ≫
      (DerivedCategory.homologyFunctorFactors A n).hom.app L.obj = c ≫ L.obj.homologyπ n := by
  let J := (single B n).obj
  let t := (DerivedCategory.homologyFunctorFactors A n).hom
  let x := singleObjCyclesSelfIso (.up ℤ) n B
  let X := singleObjXSelf (.up ℤ) n B
  have hπ : (singleObjHomologySelfIso (.up ℤ) n B).inv = x.inv ≫ J.homologyπ n := by
    apply (cancel_mono (singleObjHomologySelfIso (.up ℤ) n B).hom).mp
    rw [Iso.inv_hom_id, Category.assoc, homologyπ_singleObjHomologySelfIso_hom, Iso.inv_hom_id]
  have hx : x.inv ≫ J.iCycles n = X.inv := singleObjCyclesSelfIso_inv_iCycles (.up ℤ) n B
  have h : x.inv ≫ cyclesMap g.hom n = c := by
    apply (cancel_mono (L.obj.iCycles n)).mp
    rw [Category.assoc,cyclesMap_i,← Category.assoc,hx,hc]
  let H := DerivedCategory.Plus.homologyFunctor A n
  let Q := DerivedCategory.Plus.Q (C := A)
  have ht : H.map (Q.map g) ≫ t.app L.obj = t.app J ≫ homologyMap g.hom n := t.naturality g.hom
  rw [ht,← Category.assoc,singleHomologyIso_inv,hπ,Category.assoc,homologyπ_naturality,← Category.assoc,h]

#print axioms singleDerivedHomology_fromCycle

theorem singleDerivedHomology_atAdditiveCycle [HasDerivedCategory AddCommGrpCat.{0}]
    (B : AddCommGrpCat.{0}) (n : ℤ) {L : CochainComplex.Plus AddCommGrpCat.{0}}
    (g : single B n ⟶ L) (a : B) (z : L.obj.cycles n)
    (hz : L.obj.iCycles n z = ((singleObjXSelf (.up ℤ) n B).inv ≫ g.hom.f n) a) :
    (((DerivedCategory.singleFunctorCompHomologyFunctorIso AddCommGrpCat.{0} n).app B).inv ≫
      (DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{0} n).map
        ((DerivedCategory.Plus.Q (C := AddCommGrpCat.{0})).map g) ≫
      (DerivedCategory.homologyFunctorFactors AddCommGrpCat.{0} n).hom.app L.obj) a =
    L.obj.homologyπ n z := by
  let x := singleObjCyclesSelfIso (.up ℤ) n B
  let c := x.inv ≫ cyclesMap g.hom n
  have hc : c ≫ L.obj.iCycles n = (singleObjXSelf (.up ℤ) n B).inv ≫ g.hom.f n := by
    rw [Category.assoc,cyclesMap_i,← Category.assoc,singleObjCyclesSelfIso_inv_iCycles]
  have hv : c a = z := by
    apply (AddCommGrpCat.mono_iff_injective (L.obj.iCycles n)).mp inferInstance
    exact (ConcreteCategory.congr_hom hc a).trans hz.symm
  have h := ConcreteCategory.congr_hom (singleDerivedHomology_fromCycle B n g c hc) a
  exact h.trans (congrArg (L.obj.homologyπ n) hv)

#print axioms singleDerivedHomology_atAdditiveCycle

end
end MumfordUpstream.DerivedSingleAdditiveReadout
