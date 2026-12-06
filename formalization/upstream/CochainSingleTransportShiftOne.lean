import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence
import Mathlib.Algebra.Homology.DerivedCategory.Plus
import MumfordUpstream.CochainPlusShiftFunctions

/-! The canonical comparison of a single cochain with its image under
an additive functor commutes with shifting degree two to degree one. -/

namespace MumfordUpstream.CochainSingleTransportShiftOne

open CategoryTheory CategoryTheory.Limits HomologicalComplex

noncomputable section
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1900000

variable {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
  (F : C ⥤ D) [F.Additive] (L : C)

private abbrev c := ComplexShape.up ℤ
private abbrev M := F.mapHomologicalComplex c
private abbrev t (n : ℤ) := ((singleMapHomologicalComplex F c n).app L)
private abbrev s {A : Type*} [Category A] [Abelian A] (B : A) :=
  (((CochainComplex.singleFunctors A).shiftIso (1 : ℤ) 1 2 (by decide)).app B)
private abbrev sh (A : Type*) [Category A] [Abelian A] :=
  shiftFunctor (CochainComplex A ℤ) (1 : ℤ)
private abbrev C₂ := (CochainComplex.singleFunctor C 2).obj L
private abbrev u {A : Type*} [Category A] [Abelian A] (n : ℤ) (B : A) :=
  singleObjXSelf c n B

private theorem singleShift_hom_f {A : Type*} [Category A] [Abelian A] (B : A) :
    (s B).hom.f 1 = (u 2 B).hom ≫ (u 1 B).inv := by
  change (s B).hom.f 1 =
    eqToHom (single_obj_X_self c 2 B) ≫ eqToHom (single_obj_X_self c 1 B).symm
  rw [eqToHom_trans]
  rfl

theorem cochainSingleTransport_shiftOne :
    (M F).map (s L).hom ≫ (t F L 1).hom =
      ((M F).commShiftIso (1 : ℤ)).hom.app (C₂ L) ≫
        (sh D).map (t F L 2).hom ≫ (s (F.obj L)).hom := by
  apply HomologicalComplex.Hom.ext
  funext n
  by_cases hn : n = 1
  · subst n
    change F.map ((s L).hom.f 1) ≫ (t F L 1).hom.f 1 =
      (((M F).commShiftIso (1 : ℤ)).hom.app (C₂ L)).f 1 ≫
        (t F L 2).hom.f 2 ≫ (s (F.obj L)).hom.f 1
    rw [Functor.mapHomologicalComplex_commShiftIso_hom_app_f, singleShift_hom_f,
      singleShift_hom_f]
    have h₁ : (t F L 1).hom.f 1 = F.map (u 1 L).hom ≫ (u 1 (F.obj L)).inv :=
      singleMapHomologicalComplex_hom_app_self F c 1 L
    have h₂ : (t F L 2).hom.f 2 = F.map (u 2 L).hom ≫ (u 2 (F.obj L)).inv :=
      singleMapHomologicalComplex_hom_app_self F c 2 L
    rw [h₁,h₂]
    change F.map ((u 2 L).hom ≫ (u 1 L).inv) ≫ (F.map (u 1 L).hom ≫ (u 1 (F.obj L)).inv) =
      𝟙 _ ≫ (F.map (u 2 L).hom ≫ (u 2 (F.obj L)).inv) ≫ ((u 2 (F.obj L)).hom ≫ (u 1 (F.obj L)).inv)
    simp only [F.map_comp,Category.assoc,Category.id_comp,Iso.inv_hom_id_assoc]
    rw [← F.map_comp_assoc (u 1 L).inv (u 1 L).hom (u 1 (F.obj L)).inv,
      (u 1 L).inv_hom_id,F.map_id,Category.id_comp]
  · exact (isZero_single_obj_X c 1 (F.obj L) n hn).eq_of_tgt _ _

#print axioms cochainSingleTransport_shiftOne

private abbrev I (A : Type*) [Category A] [Abelian A] := CochainComplex.Plus.ι A
private abbrev P := F.mapCochainComplexPlus
private abbrev S (A : Type*) [Category A] [Abelian A] := shiftFunctor (CochainComplex.Plus A) (1 : ℤ)

def boundedSingleObject {A : Type*} [Category A] [Abelian A] (B : A) (n : ℤ) : CochainComplex.Plus A :=
  ⟨(CochainComplex.singleFunctor A n).obj B,⟨n,inferInstance⟩⟩

def boundedSingleShift {A : Type*} [Category A] [Abelian A] (B : A) :
    (S A).obj (boundedSingleObject B 2) ≅ boundedSingleObject B 1 :=
  (CochainComplex.Plus.fullyFaithfulι A).preimageIso
    (((I A).commShiftIso (1 : ℤ)).app (boundedSingleObject B 2) ≪≫ s B)

def boundedSingleMap (n : ℤ) : (P F).obj (boundedSingleObject L n) ≅ boundedSingleObject (F.obj L) n :=
  (CochainComplex.Plus.fullyFaithfulι D).preimageIso (t F L n)

private theorem mapPlusShift_hom (K : CochainComplex.Plus C) :
    (I D).map (((P F).commShiftIso (1 : ℤ)).hom.app K) ≫
        ((I D).commShiftIso (1 : ℤ)).hom.app ((P F).obj K) =
      (M F).map (((I C).commShiftIso (1 : ℤ)).hom.app K) ≫
        ((M F).commShiftIso (1 : ℤ)).hom.app K.obj := by
  let a := (I D).mapIso (((P F).commShiftIso (1 : ℤ)).app K)
  let b := ((I D).commShiftIso (1 : ℤ)).app ((P F).obj K)
  let c := (M F).mapIso (((I C).commShiftIso (1 : ℤ)).app K)
  let d := ((M F).commShiftIso (1 : ℤ)).app K.obj
  have h : a.inv ≫ c.hom = b.hom ≫ d.inv :=
    MumfordUpstream.CochainPlusShiftFunctions.mapPlusShift_inverse F (1 : ℤ) K
  change a.hom ≫ b.hom = c.hom ≫ d.hom
  apply (cancel_mono d.inv).mp
  simpa only [Category.assoc, Iso.hom_inv_id, Iso.hom_inv_id_assoc, Category.comp_id] using
    congrArg (a.hom ≫ ·) h.symm

theorem boundedSingleMap_shiftOne :
    (P F).map (boundedSingleShift L).hom ≫ (boundedSingleMap F L 1).hom =
      ((P F).commShiftIso (1 : ℤ)).hom.app (boundedSingleObject L 2) ≫
        (S D).map (boundedSingleMap F L 2).hom ≫ (boundedSingleShift (F.obj L)).hom := by
  let A₂ := boundedSingleObject L 2
  let B₂ := boundedSingleObject (F.obj L) 2
  let x := boundedSingleShift L
  let y := boundedSingleShift (F.obj L)
  let a := boundedSingleMap F L 1
  let b := boundedSingleMap F L 2
  let g := ((P F).commShiftIso (1 : ℤ)).hom.app A₂
  let d := ((I D).commShiftIso (1 : ℤ)).hom
  let h := ((I C).commShiftIso (1 : ℤ)).hom.app A₂
  have hx : (I C).map x.hom = h ≫ (s L).hom :=
    (CochainComplex.Plus.fullyFaithfulι C).map_preimage _
  have hy : (I D).map y.hom = d.app B₂ ≫ (s (F.obj L)).hom :=
    (CochainComplex.Plus.fullyFaithfulι D).map_preimage _
  have ha : (I D).map a.hom = (t F L 1).hom :=
    (CochainComplex.Plus.fullyFaithfulι D).map_preimage _
  have hb : (I D).map b.hom = (t F L 2).hom :=
    (CochainComplex.Plus.fullyFaithfulι D).map_preimage _
  have hNat : (I D).map ((S D).map b.hom) ≫ d.app B₂ =
      d.app ((P F).obj A₂) ≫ (sh D).map ((I D).map b.hom) := d.naturality b.hom
  have hg := mapPlusShift_hom F A₂
  apply (I D).map_injective
  simp only [(I D).map_comp]
  change (M F).map ((I C).map x.hom) ≫ (I D).map a.hom =
    (I D).map g ≫ (I D).map ((S D).map b.hom) ≫ (I D).map y.hom
  rw [hx,ha,hy,(M F).map_comp,Category.assoc,← Category.assoc ((I D).map ((S D).map b.hom)),
    hNat,Category.assoc,hb,← Category.assoc ((I D).map g),hg,Category.assoc,cochainSingleTransport_shiftOne]
  rfl

#print axioms boundedSingleMap_shiftOne

end
end MumfordUpstream.CochainSingleTransportShiftOne
