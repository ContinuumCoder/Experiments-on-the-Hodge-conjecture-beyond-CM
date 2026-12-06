import MumfordUpstream.DerivedShiftDescent
import Mumford.DeligneIntersectionNaturality
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor

/-! For an exact functor the bounded-below and unbounded constructions
agree, with the original comparisons on cochain complexes. -/

namespace MumfordUpstream.ExactDerivedPlusFullComparison

open CategoryTheory CategoryTheory.Limits
open Mumford.DeligneIntersectionComplex MumfordUpstream.DerivedShiftDescent

noncomputable section
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

variable {A B : Type*} [Category A] [Category B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B] [EnoughInjectives A]
  (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

private abbrev Qp (D : Type*) [Category D] [Abelian D] [HasDerivedCategory D] :=
  DerivedCategory.Plus.Q (C := D)
private abbrev Q (D : Type*) [Category D] [Abelian D] [HasDerivedCategory D] :=
  DerivedCategory.Q (C := D)
private abbrev I (D : Type*) [Category D] [Abelian D] [HasDerivedCategory D] :=
  DerivedCategory.Plus.ι (C := D)
private abbrev c (D : Type*) [Category D] [Abelian D] := CochainComplex.Plus.ι D
private abbrev P := F.mapCochainComplexPlus
private abbrev C := F.mapHomologicalComplex (.up ℤ)
private abbrev D := F.mapDerivedCategory
private abbrev R := F.rightDerivedFunctorPlus

/-- The bounded-below right derived unit is invertible for an exact functor. -/
def rightUnitIso : P F ⋙ Qp B ≅ Qp A ⋙ R F := by
  have h : IsIso F.rightDerivedFunctorPlusUnit := by
    rw [NatTrans.isIso_iff_isIso_app]
    exact isIso_rightDerivedUnit_of_exact F
  exact @asIso _ _ _ _ F.rightDerivedFunctorPlusUnit h

private def onCochains : Qp A ⋙ (R F ⋙ I B) ≅ Qp A ⋙ (I A ⋙ D F) :=
  (Functor.associator (Qp A) (R F) (I B)).symm ≪≫
    Functor.isoWhiskerRight (rightUnitIso F).symm (I B) ≪≫
    Functor.associator (P F) (Qp B) (I B) ≪≫
    Functor.isoWhiskerLeft (P F) (DerivedCategory.Plus.QCompιIso B) ≪≫
    (Functor.associator (P F) (c B) (Q B)).symm ≪≫
    Functor.isoWhiskerRight F.mapCochainComplexPlusCompι (Q B) ≪≫
    Functor.associator (c A) (C F) (Q B) ≪≫
    Functor.isoWhiskerLeft (c A) F.mapDerivedCategoryFactors.symm ≪≫
    (Functor.associator (c A) (Q A) (D F)).symm ≪≫
    Functor.isoWhiskerRight (DerivedCategory.Plus.QCompιIso A).symm (D F) ≪≫
    Functor.associator (Qp A) (I A) (D F)

/-- The exact comparison with the original unbounded inverse image. -/
def exactDerivedPlusFullIso : R F ⋙ I B ≅ I A ⋙ D F :=
  Localization.liftNatIso (Qp A) (CochainComplex.Plus.quasiIso A) _ _ _ _ (onCochains F)

private theorem comparison_onCochains (K : CochainComplex.Plus A) :
    (exactDerivedPlusFullIso F).hom.app ((Qp A).obj K) = (onCochains F).hom.app K := by
  unfold exactDerivedPlusFullIso
  simp only [Localization.liftNatIso_hom,Localization.liftNatTrans_app]
  exact (Category.id_comp _).trans (Category.comp_id _)

theorem exactDerivedPlusFullIso_commShift : NatTrans.CommShift (exactDerivedPlusFullIso F).hom ℤ := by
  let : NatTrans.CommShift (rightUnitIso F).hom ℤ :=
    inferInstanceAs (NatTrans.CommShift F.rightDerivedFunctorPlusUnit ℤ)
  let : NatTrans.CommShift (onCochains F).hom ℤ := by
    dsimp only [onCochains,Iso.trans_hom,Iso.symm_hom,Functor.isoWhiskerLeft_hom,Functor.isoWhiskerRight_hom]
    infer_instance
  have h : Functor.whiskerLeft (Qp A) (exactDerivedPlusFullIso F).hom = (onCochains F).hom := by
    apply NatTrans.ext
    funext K
    exact comparison_onCochains F K
  let : NatTrans.CommShift (Functor.whiskerLeft (Qp A) (exactDerivedPlusFullIso F).hom) ℤ := h ▸ inferInstance
  let : (Qp A).EssSurj := Localization.essSurj (Qp A) (CochainComplex.Plus.quasiIso A)
  exact commShift_of_essSurj_whiskering (Qp A) _

theorem exactDerivedPlusFullIso_unit (K : CochainComplex.Plus A) :
    (I B).map (F.rightDerivedFunctorPlusUnit.app K) ≫ (exactDerivedPlusFullIso F).hom.app ((Qp A).obj K) =
      (DerivedCategory.Plus.QCompιIso B).hom.app ((P F).obj K) ≫
      (Q B).map (F.mapCochainComplexPlusCompι.hom.app K) ≫
      F.mapDerivedCategoryFactors.inv.app K.obj ≫
      (D F).map ((DerivedCategory.Plus.QCompιIso A).inv.app K) := by
  rw [comparison_onCochains]
  simp only [onCochains,Iso.trans_hom,Iso.symm_hom,Functor.isoWhiskerLeft_hom,Functor.isoWhiskerRight_hom,
    NatTrans.comp_app,Functor.associator_hom_app,Functor.associator_inv_app,Functor.whiskerLeft_app,
    Functor.whiskerRight_app,Functor.comp_obj,Category.id_comp,Category.assoc]
  rw [← (I B).map_comp_assoc]
  change (I B).map ((rightUnitIso F).hom.app K ≫ (rightUnitIso F).inv.app K) ≫ _ = _
  rw [Iso.hom_inv_id_app,(I B).map_id,Category.id_comp]
  exact congrArg (fun m => (DerivedCategory.Plus.QCompιIso B).hom.app ((P F).obj K) ≫
    (Q B).map (F.mapCochainComplexPlusCompι.hom.app K) ≫ F.mapDerivedCategoryFactors.inv.app K.obj ≫ m)
    (Category.comp_id ((D F).map ((DerivedCategory.Plus.QCompιIso A).inv.app K)))

/-- Coefficient map on the bounded-below model, after an actual
cochain comparison. -/
def plusCochainComparison {K : CochainComplex.Plus A} {L : CochainComplex.Plus B}
    (m : (P F).obj K ⟶ L) : (R F).obj ((Qp A).obj K) ⟶ (Qp B).obj L :=
  (rightUnitIso F).inv.app K ≫ (Qp B).map m

/-- The same cochain comparison on the original unbounded localization. -/
def fullCochainComparison {K : CochainComplex.Plus A} {L : CochainComplex.Plus B}
    (m : (P F).obj K ⟶ L) : (D F).obj ((Q A).obj K.obj) ⟶ (Q B).obj L.obj :=
  F.mapDerivedCategoryFactors.hom.app K.obj ≫
    (Q B).map (F.mapCochainComplexPlusCompι.inv.app K) ≫ (Q B).map m.hom

theorem fullCochainComparison_eq {K : CochainComplex.Plus A} {L : CochainComplex.Plus B}
    (m : (P F).obj K ⟶ L) :
    fullCochainComparison F m = F.mapDerivedCategoryFactors.hom.app K.obj ≫ (Q B).map m.hom := by
  unfold fullCochainComparison
  have h : (Q B).map (F.mapCochainComplexPlusCompι.inv.app K) ≫ (Q B).map m.hom = (Q B).map m.hom := by
    let X := (F.mapHomologicalComplex (.up ℤ)).obj K.obj
    change (Q B).map (𝟙 X) ≫ (Q B).map m.hom = _
    exact (congrArg (· ≫ (Q B).map m.hom) ((Q B).map_id X)).trans (Category.id_comp _)
  exact congrArg (F.mapDerivedCategoryFactors.hom.app K.obj ≫ ·) h

theorem cochainComparison_square {K : CochainComplex.Plus A} {L : CochainComplex.Plus B}
    (m : (P F).obj K ⟶ L) :
    (D F).map ((DerivedCategory.Plus.QCompιIso A).hom.app K) ≫ fullCochainComparison F m =
      (exactDerivedPlusFullIso F).inv.app ((Qp A).obj K) ≫
        (I B).map (plusCochainComparison F m) ≫ (DerivedCategory.Plus.QCompιIso B).hom.app L := by
  let e := (exactDerivedPlusFullIso F).app ((Qp A).obj K)
  let u := (rightUnitIso F).app K
  let a := (DerivedCategory.Plus.QCompιIso A).app K
  let b := (DerivedCategory.Plus.QCompιIso B).app ((P F).obj K)
  let c₀ := (DerivedCategory.Plus.QCompιIso B).app L
  let s := (Q B).mapIso (F.mapCochainComplexPlusCompι.app K)
  let d := F.mapDerivedCategoryFactors.app K.obj
  have h := exactDerivedPlusFullIso_unit F K
  change (I B).map u.hom ≫ e.hom = b.hom ≫ s.hom ≫ d.inv ≫ (D F).map a.inv at h
  have hN : (I B).map ((Qp B).map m) ≫ c₀.hom = b.hom ≫ (Q B).map m.hom :=
    (DerivedCategory.Plus.QCompιIso B).hom.naturality m
  let p := (I B).map u.hom ≫ e.hom
  let : IsIso p := by dsimp only [p]; infer_instance
  apply (cancel_epi p).mp
  change p ≫ (D F).map a.hom ≫ d.hom ≫ s.inv ≫ (Q B).map m.hom =
    p ≫ e.inv ≫ (I B).map (u.inv ≫ (Qp B).map m) ≫ c₀.hom
  have hleft : p ≫ (D F).map a.hom ≫ d.hom ≫ s.inv = b.hom := by
    dsimp only [p]
    rw [h]
    simp only [Category.assoc]
    rw [← (D F).map_comp_assoc,a.inv_hom_id]
    change b.hom ≫ s.hom ≫ d.inv ≫ (D F).map (𝟙 ((Q A).obj K.obj)) ≫ d.hom ≫ s.inv = b.hom
    have hid : 𝟙 ((D F).obj ((Q A).obj K.obj)) ≫ d.hom ≫ s.inv = d.hom ≫ s.inv :=
      Category.id_comp _
    rw [(D F).map_id,hid,d.inv_hom_id_assoc,s.hom_inv_id]
    exact Category.comp_id _
  have hright : p ≫ e.inv ≫ (I B).map (u.inv ≫ (Qp B).map m) =
      (I B).map ((Qp B).map m) := by
    dsimp only [p]
    rw [Category.assoc,e.hom_inv_id_assoc,← (I B).map_comp,u.hom_inv_id_assoc]
  simpa only [Category.assoc] using
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ (Q B).map m.hom) hleft)).trans
    (hN.symm.trans ((congrArg (· ≫ c₀.hom) hright).symm.trans (Category.assoc _ _ _)))

#print axioms exactDerivedPlusFullIso
#print axioms exactDerivedPlusFullIso_commShift
#print axioms exactDerivedPlusFullIso_unit
#print axioms cochainComparison_square

end
end MumfordUpstream.ExactDerivedPlusFullComparison
