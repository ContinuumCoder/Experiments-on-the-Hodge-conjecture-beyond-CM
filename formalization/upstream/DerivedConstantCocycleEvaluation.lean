import MumfordUpstream.DerivedConstantSectionClass
import OAI.AlgebraicGeometry.Comparison.Betti.SingleCocycleFunctor
import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence

/-! The class of a single cochain under ordinary and derived homology. -/

namespace MumfordUpstream

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open OAI.AlgebraicGeometry.Comparison.Betti.SingleCocycleFunctor.Ext

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000

section Cochains

variable {C : Type*} [Category C] [Abelian C]

private abbrev Hc := homologyFunctor C (.up ℤ)
private abbrev S (A : C) := (CochainComplex.singleFunctor C 0).obj A
private abbrev singleH (A : C) := singleObjHomologySelfIso (.up ℤ) 0 A

theorem singleCocycle_shiftHomology {A : C} {K : CochainComplex C ℤ} {n : ℤ}
    (z : A ⟶ K.X n) (hz : z ≫ K.d n (n+1) = 0) :
    (singleH A).inv ≫ (Hc 0).shiftMap (singleCocycleHom z hz) 0 n (add_zero n) =
      K.liftCycles z (n+1) (by simp) hz ≫ K.homologyπ n := by
  let a := singleCocycleHom z hz
  let x := singleObjCyclesSelfIso (.up ℤ) 0 A
  let e := K.shiftFunctorObjXIso n 0 n (zero_add n).symm
  let g := (singleObjXSelf (.up ℤ) 0 A).inv ≫ a.f 0
  have hg : g = z ≫ e.inv := by
    dsimp only [g,a]
    rw [singleCocycleHom_f_zero, Iso.inv_hom_id_assoc]
  have hg' : g ≫ (K⟦n⟧).d 0 1 = 0 := by
    dsimp only [g]
    rw [Category.assoc,a.comm]
    have h : (S A).d 0 1 = 0 := single_obj_d _ _ _ _ _
    rw [h,zero_comp,comp_zero]
  have hcycles : x.inv ≫ cyclesMap a 0 = (K⟦n⟧).liftCycles g 1 (by simp) hg' := by
    apply (cancel_mono ((K⟦n⟧).iCycles 0)).mp
    rw [Category.assoc, cyclesMap_i, ← Category.assoc, singleObjCyclesSelfIso_inv_iCycles,
      liftCycles_i]
  let σ : (K⟦n⟧).homology 0 ≅ K.homology n := ((Hc 0).shiftIso n 0 n (add_zero n)).app K
  have hshift := K.liftCycles_shift_homologyπ g 1 (by simp) hg' n (add_zero n) (n+1) (by simp)
  have he : g ≫ e.hom = z := by rw [hg,Category.assoc,Iso.inv_hom_id,Category.comp_id]
  have hpost : (K⟦n⟧).liftCycles g 1 (by simp) hg' ≫ (K⟦n⟧).homologyπ 0 =
      K.liftCycles z (n+1) (by simp) hz ≫ K.homologyπ n ≫ σ.inv := by
    refine hshift.trans (congrArg (· ≫ K.homologyπ n ≫ σ.inv) ?_)
    apply (cancel_mono (K.iCycles n)).mp
    rw [liftCycles_i,liftCycles_i]
    exact he
  change (singleH A).inv ≫ homologyMap a 0 ≫ σ.hom = _
  rw [← singleObjCyclesSelfIso_inv_homologyπ,Category.assoc,homologyπ_naturality_assoc,
    ← Category.assoc x.inv,hcycles,reassoc_of% hpost]
  simp only [Iso.inv_hom_id,Category.comp_id]

end Cochains

section Plus

variable {C : Type*} [Category C] [Abelian C] [HasDerivedCategory C]

private abbrev Qp := DerivedCategory.Plus.Q (C := C)
private abbrev Hp := DerivedCategory.Plus.homologyFunctor C
private abbrev Qcomp := CochainComplex.Plus.ι C
private abbrev Hcomp (K : CochainComplex.Plus C) (n : ℤ) :=
  (DerivedCategory.homologyFunctorFactors C n).app K.obj

theorem shiftMap_cochainPlus {K L : CochainComplex.Plus C} {n : ℤ}
    (g : ShiftedHom K L n) :
    (Hp 0).shiftMap (g.map Qp) 0 n (add_zero n) ≫ (Hcomp L n).hom =
      (Hcomp K 0).hom ≫ (homologyFunctor C (.up ℤ) 0).shiftMap (g.map Qcomp) 0 n (add_zero n) := by
  let u := ((Qp (C := C)).commShiftIso n).hom.app L
  let v := ((Qcomp (C := C)).commShiftIso n).hom.app L
  let H := Hp (C := C)
  let J := homologyFunctor C (.up ℤ) 0
  let σ : (H 0).obj (((Qp (C := C)).obj L)⟦n⟧) ⟶ (H n).obj ((Qp (C := C)).obj L) :=
    ((H 0).shiftIso n 0 n (add_zero n)).hom.app (Qp.obj L)
  let τ : (J.shift (0 : ℤ)).obj (L.obj⟦n⟧) ⟶ (J.shift n).obj L.obj :=
    (J.shiftIso n 0 n (add_zero n)).hom.app L.obj
  have h : (H 0).map u ≫ σ ≫ (Hcomp L n).hom =
      (Hcomp (L⟦n⟧) 0).hom ≫ (J.shift (0 : ℤ)).map v ≫ τ :=
    DerivedPlusShiftHomology.shift_homology_normalized C L n 0 n (add_zero n)
  have hn : (H 0).map ((Qp (C := C)).map g) ≫ (Hcomp (L⟦n⟧) 0).hom =
      (Hcomp K 0).hom ≫ homologyMap g.hom 0 :=
    (DerivedCategory.homologyFunctorFactors C 0).hom.naturality g.hom
  calc
    _ = (H 0).map ((Qp (C := C)).map g) ≫ ((H 0).map u ≫ σ ≫ (Hcomp L n).hom) := by
      simp only [Functor.shiftMap,ShiftedHom.map,Functor.map_comp,Category.assoc]
      rfl
    _ = (H 0).map ((Qp (C := C)).map g) ≫
        (Hcomp (L⟦n⟧) 0).hom ≫ (J.shift (0 : ℤ)).map v ≫ τ := congrArg (_ ≫ ·) h
    _ = (Hcomp K 0).hom ≫ homologyMap g.hom 0 ≫ (J.shift (0 : ℤ)).map v ≫ τ :=
      by simpa only [Category.assoc] using
        congrArg (· ≫ (J.shift (0 : ℤ)).map v ≫ τ) hn
    _ = _ := by
      simp only [Functor.shiftMap,ShiftedHom.map,Functor.map_comp,Category.assoc]
      rfl

theorem derivedSingleHomology_comp (A : C) :
    ((DerivedCategory.singleFunctorCompHomologyFunctorIso C 0).app A).inv ≫
        (Hcomp (singleZero A) 0).hom =
      (singleObjHomologySelfIso (.up ℤ) 0 A).inv := by
  unfold DerivedCategory.singleFunctorCompHomologyFunctorIso
  simp only [Iso.trans_inv, NatIso.trans_app,Iso.app_inv,
    Functor.isoWhiskerRight_inv,Functor.whiskerRight_app,Functor.associator_inv_app,
    Functor.isoWhiskerLeft_inv,Functor.whiskerLeft_app,Functor.mapIso_inv,
    DerivedCategory.singleFunctorsPostcompQIso,Functor.map_id,Functor.mapIso_refl,
    Iso.refl_inv,NatTrans.id_app,Category.assoc,Category.id_comp,Category.comp_id]
  let e := Hcomp (singleZero A) 0
  let x := (DerivedCategory.singleFunctor C 0).obj A
  let g := DerivedCategory.homologyFunctor C 0
  let z := (singleObjHomologySelfIso (.up ℤ) 0 A).inv
  change z ≫ e.inv ≫ g.map (𝟙 x) ≫ e.hom = z
  exact (congrArg (fun m => z ≫ e.inv ≫ m ≫ e.hom) (g.map_id x)).trans
    ((congrArg (fun m => z ≫ e.inv ≫ m) (Category.id_comp e.hom)).trans
      ((congrArg (z ≫ ·) e.inv_hom_id).trans (Category.comp_id z)))

end Plus

section Sections

variable {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]

def singleCocyclePlus {A : C} {K : CochainComplex.Plus C} {n : ℤ}
    (z : A ⟶ K.obj.X n) (hz : z ≫ K.obj.d n (n+1) = 0) :
    ShiftedHom (singleZero A) K n :=
  (CochainComplex.Plus.fullyFaithfulι C).preimage
    (singleCocycleHom z hz ≫ ((CochainComplex.Plus.ι C).commShiftIso n).inv.app K)

theorem singleCocyclePlus_map_ι {A : C} {K : CochainComplex.Plus C} {n : ℤ}
    (z : A ⟶ K.obj.X n) (hz : z ≫ K.obj.d n (n+1) = 0) :
    (singleCocyclePlus z hz).map (CochainComplex.Plus.ι C) = singleCocycleHom z hz := by
  unfold singleCocyclePlus ShiftedHom.map
  rw [(CochainComplex.Plus.fullyFaithfulι C).map_preimage,Category.assoc,Iso.inv_hom_id_app]
  exact Category.comp_id _

private theorem singleCocyclePlus_map_sections {A : C} {K : CochainComplex.Plus C} {n : ℤ}
    (z : A ⟶ K.obj.X n) (hz : z ≫ K.obj.d n (n+1) = 0) :
    ShiftedHom.map (((Mumford.DerivedSingleUnit.mapSingleIso F A 0).inv ≫
        (singleCocyclePlus z hz).map F.mapCochainComplexPlus) :
      ShiftedHom (singleZero (F.obj A)) (F.mapCochainComplexPlus.obj K) n)
        (CochainComplex.Plus.ι D) =
      singleCocycleHom (F.map z) (K := (F.mapCochainComplexPlus.obj K).obj)
        (by change F.map z ≫ F.map (K.obj.d n (n+1)) = 0; rw [← F.map_comp,hz,F.map_zero]) := by
  let G := F.mapCochainComplexPlus
  let J := CochainComplex.Plus.ι D
  let L := CochainComplex.Plus.ι C
  let f := singleCocyclePlus z hz
  have h₁ : (J.map ((Mumford.DerivedSingleUnit.mapSingleIso F A 0).inv)) =
      (F.mapCochainComplexSingleFunctor 0).inv.app A := rfl
  have h₂ : (f.map G).map J = (f.map L).map (F.mapHomologicalComplex (.up ℤ)) := by
    rw [← ShiftedHom.comp_map,← ShiftedHom.comp_map]
    have h := ShiftedHom.map_naturality f F.mapCochainComplexPlusCompι.hom
    rw [ShiftedHom.comp_mk₀,ShiftedHom.mk₀_comp] at h
    let T := shiftFunctor (CochainComplex D ℤ) n
    change f.map (G ⋙ J) ≫ T.map (𝟙 _) = 𝟙 _ ≫ f.map (L ⋙ F.mapHomologicalComplex (.up ℤ)) at h
    rw [T.map_id] at h
    exact (Category.comp_id _).symm.trans (h.trans (Category.id_comp _))
  let k := (Mumford.DerivedSingleUnit.mapSingleIso F A 0).inv
  change ShiftedHom.map (k ≫ f.map G) J = _
  have hh := ShiftedHom.map_comp (ShiftedHom.mk₀ (0 : ℤ) rfl k) (f.map G) (add_zero n) J
  simp only [ShiftedHom.mk₀_comp,ShiftedHom.map_mk₀] at hh
  rw [hh,h₁,h₂,singleCocyclePlus_map_ι]
  exact singleCocycleHom_map F z hz

/-- Applying derived sections to a class represented by a cocycle is
the ordinary cohomology class of its section, followed by the unit. -/
theorem derivedConstantSectionClass_single_cocycle {A : C} {K : CochainComplex.Plus C} {n : ℤ}
    (z : A ⟶ K.obj.X n) (hz : z ≫ K.obj.d n (n+1) = 0) :
    let L := (F.mapCochainComplexPlus.obj K).obj
    derivedConstantSectionClass F K n (cochainConstantSectionClass (singleCocyclePlus z hz)) =
      L.liftCycles (F.map z) (n+1) (by simp)
        (by change F.map z ≫ F.map (K.obj.d n (n+1)) = 0; rw [← F.map_comp,hz,F.map_zero]) ≫
        L.homologyπ n ≫ (Hcomp (F.mapCochainComplexPlus.obj K) n).inv ≫
        (Hp n).map (F.rightDerivedFunctorPlusUnit.app K) := by
  let a := singleCocyclePlus z hz
  let t : ShiftedHom (singleZero (F.obj A)) (F.mapCochainComplexPlus.obj K) n :=
    (Mumford.DerivedSingleUnit.mapSingleIso F A 0).inv ≫ a.map F.mapCochainComplexPlus
  let Δ := (Hcomp (F.mapCochainComplexPlus.obj K) n)
  let h₀ := ((DerivedCategory.singleFunctorCompHomologyFunctorIso D 0).app (F.obj A)).inv
  let U := (Hp (C := D) n).map (F.rightDerivedFunctorPlusUnit.app K)
  let V := (Hp (C := D) 0)
  let k := (Mumford.DerivedSingleUnit.mapSingleIso F A 0).inv
  dsimp only
  rw [derivedConstantSectionClass_cochain]
  have hm : t.map Qp = Qp.map k ≫ (a.map F.mapCochainComplexPlus).map Qp := by
    have h := ShiftedHom.map_comp (ShiftedHom.mk₀ (0 : ℤ) rfl k)
      (a.map F.mapCochainComplexPlus) (add_zero n) Qp
    simpa only [ShiftedHom.mk₀_comp,ShiftedHom.map_mk₀] using h
  have ht := (V.shiftMap_comp' (Qp.map k) ((a.map F.mapCochainComplexPlus).map Qp) 0 n (add_zero n)).symm
  rw [← hm] at ht
  let L := (F.mapCochainComplexPlus.obj K).obj
  have hF : F.map z ≫ L.d n (n+1) = 0 := by
    change F.map z ≫ F.map (K.obj.d n (n+1)) = 0
    rw [← F.map_comp,hz,F.map_zero]
  let q := L.liftCycles (F.map z) (n+1) (by simp) hF ≫ L.homologyπ n
  have hq : (h₀ ≫ V.shiftMap (t.map Qp) 0 n (add_zero n)) ≫ Δ.hom = q := by
    rw [Category.assoc,shiftMap_cochainPlus,← Category.assoc,derivedSingleHomology_comp,
      singleCocyclePlus_map_sections F z hz]
    exact singleCocycle_shiftHomology (K := L) (F.map z) hF
  have hp : h₀ ≫ V.shiftMap (t.map Qp) 0 n (add_zero n) = q ≫ Δ.inv :=
    (Iso.eq_comp_inv Δ).mpr hq
  change h₀ ≫ (V.shift (0 : ℤ)).map (Qp.map k) ≫
      V.shiftMap ((a.map F.mapCochainComplexPlus).map Qp) 0 n (add_zero n) ≫ U =
    L.liftCycles (F.map z) (n+1) (by simp) hF ≫ L.homologyπ n ≫ Δ.inv ≫ U
  calc
    _ = h₀ ≫ (V.shiftMap (t.map Qp) 0 n (add_zero n) ≫ U) :=
      congrArg (h₀ ≫ ·) (by simpa only [Category.assoc] using congrArg (· ≫ U) ht)
    _ = (q ≫ Δ.inv) ≫ U := (Category.assoc _ _ _).symm.trans (congrArg (· ≫ U) hp)
    _ = q ≫ Δ.inv ≫ U := Category.assoc _ _ _
    _ = _ := Category.assoc _ _ _

end Sections

#print axioms singleCocycle_shiftHomology
#print axioms shiftMap_cochainPlus
#print axioms derivedSingleHomology_comp
#print axioms derivedConstantSectionClass_single_cocycle

end
end MumfordUpstream
