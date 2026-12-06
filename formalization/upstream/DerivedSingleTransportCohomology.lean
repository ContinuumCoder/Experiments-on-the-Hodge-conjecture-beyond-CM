import MumfordUpstream.DerivedExactCohomologyFunctor
import Mumford.SingleDegreeNormalization
import OAI.AlgebraicGeometry.ComplexMultiplication.HomologyFunctorCoherence

/-! # Exact derived transport of a single complex in its cohomological degree -/

namespace MumfordUpstream.DerivedSingleTransportCohomology

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open Mumford.DeligneIntersectionComplex Mumford.SingleDegreeNormalization
open MumfordUpstream.DerivedExactCohomologyFunctor MumfordUpstream.DerivedExactCohomologyOnComplex
open OAI.AlgebraicGeometry.ComplexMultiplication.HomologyFunctorCoherence

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

variable {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

private abbrev K (a : C) (n : ℤ) := (CochainComplex.singleFunctor C n).obj a
private abbrev L (b : D) (n : ℤ) := (CochainComplex.singleFunctor D n).obj b
private abbrev H := DerivedCategory.Plus.homologyFunctor D
private abbrev c := ComplexShape.up ℤ

private theorem cochainSingleTransport_homology (a : C) (n : ℤ) :
    homologyMap ((singleMapHomologicalComplex F c n).hom.app a) n ≫
        (singleObjHomologySelfIso c n (F.obj a)).hom =
      (((K a n).sc n).mapHomologyIso F).hom ≫ F.map (singleObjHomologySelfIso c n a).hom := by
  let A := K a n
  let B := L (F.obj a) n
  let X := (F.mapHomologicalComplex c).obj A
  let g := (singleMapHomologicalComplex F c n).hom.app a
  let s := singleObjHomologySelfIso c n a
  let t := singleObjHomologySelfIso c n (F.obj a)
  let e := (A.sc n).mapHomologyIso F
  let z := (A.sc n).mapCyclesIso F
  have hg : X.homologyπ n ≫ homologyMap g n = cyclesMap g n ≫ B.homologyπ n := homologyπ_naturality g n
  have hf : g.f n ≫ (singleObjXSelf c n (F.obj a)).hom = F.map (singleObjXSelf c n a).hom := by
    rw [singleMapHomologicalComplex_hom_app_self, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have ha : A.homologyπ n ≫ s.hom = A.iCycles n ≫ (singleObjXSelf c n a).hom :=
    homologyπ_singleObjHomologySelfIso_hom _ _ _
  have hb : B.homologyπ n ≫ t.hom = B.iCycles n ≫ (singleObjXSelf c n (F.obj a)).hom :=
    homologyπ_singleObjHomologySelfIso_hom _ _ _
  have he : X.homologyπ n ≫ e.hom = z.hom ≫ F.map (A.homologyπ n) := homologyComparison_cycles (A.sc n) F
  have hz : z.hom ≫ F.map (A.iCycles n) = X.iCycles n := ShortComplex.mapCyclesIso_hom_iCycles (A.sc n) F
  have hcy : cyclesMap g n ≫ B.iCycles n = X.iCycles n ≫ g.f n := cyclesMap_i g n
  apply (cancel_epi (X.homologyπ n)).mp
  calc
    _ = cyclesMap g n ≫ (B.homologyπ n ≫ t.hom) := by
      rw [← Category.assoc, hg, Category.assoc]
    _ = X.iCycles n ≫ F.map (singleObjXSelf c n a).hom := by
      rw [hb, ← Category.assoc, hcy, Category.assoc, hf]
    _ = z.hom ≫ F.map (A.homologyπ n ≫ s.hom) := by
      rw [ha, F.map_comp, ← Category.assoc, hz]
    _ = _ := by rw [F.map_comp, ← Category.assoc, ← he, Category.assoc]

private abbrev singleComplex {A : Type*} [Category A] [Abelian A] (M : A) (n : ℤ) :
    CochainComplex.Plus A := ⟨(CochainComplex.singleFunctor A n).obj M, ⟨n, inferInstance⟩⟩

private theorem singleCohomologyIso_at_complex {A : Type*} [Category A] [Abelian A]
    [HasDerivedCategory A] (M : A) (n : ℤ) :
    (singleCohomologyIso A n).hom.app M =
      (DerivedCategory.homologyFunctorFactors A n).hom.app (singleComplex M n).obj ≫
        (singleObjHomologySelfIso c n M).hom := by
  unfold singleCohomologyIso DerivedCategory.singleFunctorCompHomologyFunctorIso
  simp only [NatIso.ofComponents_hom_app, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom,
    DerivedCategory.Plus.singleFunctorιIso, DerivedCategory.singleFunctorsPostcompQIso,
    Iso.refl_hom, NatTrans.id_app, Functor.isoWhiskerRight_hom, Functor.mapIso_refl,
    Functor.isoWhiskerLeft_hom, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.associator_hom_app, NatTrans.comp_app]
  let F := DerivedCategory.homologyFunctor A n
  let L := (singleComplex M n).obj
  let Y := (DerivedCategory.Q (C := A)).obj L
  let s := (DerivedCategory.homologyFunctorFactors A n).hom.app L ≫ (singleObjHomologySelfIso c n M).hom
  change F.map (𝟙 Y) ≫ F.map (𝟙 Y) ≫ 𝟙 (F.obj Y) ≫ s = s
  simp only [F.map_id, Category.id_comp]

/-- The derived single is evaluated with the ordinary normalization of
the original one-term cochain complex. -/
theorem singleCohomologyIso_from_cochain {A : Type*} [Category A] [Abelian A]
    [HasDerivedCategory A] (M : A) (n : ℤ) :
    (singleCohomologyIso A n).hom.app M =
      (DerivedCategory.homologyFunctorFactors A n).hom.app ((CochainComplex.singleFunctor A n).obj M) ≫
        (singleObjHomologySelfIso (.up ℤ) n M).hom :=
  singleCohomologyIso_at_complex M n

/-- On the surviving cohomology sheaf, exact derived transport of a single
complex agrees with the coefficient morphism used to define it. -/
theorem rightDerivedSingleTransport_cohomology
    {A : C} {B : D} (a : F.obj A ≅ B) (n : ℤ) :
    (H n).map (rightDerivedSingleTransport F a n).hom ≫ (singleCohomologyIso D n).hom.app B =
      (derivedExactCohomologyNatIso F n).hom.app ((DerivedCategory.Plus.singleFunctor C n).obj A) ≫
        F.map ((singleCohomologyIso C n).hom.app A) ≫ a.hom := by
  let K₀ := singleComplex A n
  let L₀ := F.mapCochainComplexPlus.obj K₀
  let V := singleComplex (F.obj A) n
  let Q := DerivedCategory.Plus.Q (C := D)
  let h := H (D := D) n
  let u := ((singleMapHomologicalComplex F c n).hom.app A)
  let v : L₀ ⟶ V := ⟨u⟩
  let z := (DerivedCategory.Plus.singleFunctor D n).map a.hom
  let e := F.rightDerivedFunctorPlusUnit.app K₀
  let : IsIso e := isIso_rightDerivedUnit_of_exact F K₀
  let s := (DerivedCategory.homologyFunctorFactors D n)
  let r := (DerivedCategory.homologyFunctorFactors C n).app K₀.obj
  let t := (singleCohomologyIso D n).hom.app (F.obj A)
  let m := (K₀.obj.sc n).mapHomologyIso F
  let b := (singleObjHomologySelfIso c n A).hom
  have he : (rightDerivedSingleTransport F a n).hom = inv e ≫ Q.map v ≫ z := by
    change inv e ≫ Q.map (v ≫ (show V ⟶ singleComplex B n from
      ⟨(CochainComplex.singleFunctor D n).map a.hom⟩)) = inv e ≫ Q.map v ≫ z
    rw [Q.map_comp]
    rfl
  have ht : h.map z ≫ (singleCohomologyIso D n).hom.app B = t ≫ a.hom :=
    (singleCohomologyIso D n).hom.naturality a.hom
  have hn : h.map (Q.map v) ≫ s.hom.app V.obj = s.hom.app L₀.obj ≫ homologyMap u n :=
    s.hom.naturality u
  have hc : h.map (Q.map v) ≫ t = s.hom.app L₀.obj ≫ m.hom ≫ F.map b := by
    rw [show t = s.hom.app V.obj ≫ (singleObjHomologySelfIso c n (F.obj A)).hom
      from singleCohomologyIso_at_complex _ _, ← Category.assoc, hn, Category.assoc,
      cochainSingleTransport_homology F A n]
  have hr : (DerivedCategory.homologyFunctorFactors C n).hom.app (singleComplex A n).obj = r.hom := rfl
  have hb : (singleObjHomologySelfIso c n A).hom = b := rfl
  have hd : (derivedExactCohomologyOnComplexIso F K₀ n).hom =
      h.map (inv e) ≫ s.hom.app L₀.obj ≫ m.hom := rfl
  have hcomp : (derivedExactCohomologyNatIso F n).hom.app ((DerivedCategory.Plus.singleFunctor C n).obj A) ≫
      F.map ((singleCohomologyIso C n).hom.app A) =
      h.map (inv e) ≫ s.hom.app L₀.obj ≫ m.hom ≫ F.map b := by
    change (derivedExactCohomologyNatIso F n).hom.app ((DerivedCategory.Plus.Q (C := C)).obj K₀) ≫ _ = _
    rw [derivedExactCohomologyNatIso_hom_app_complex F K₀ n, singleCohomologyIso_at_complex,
      F.map_comp, hr, hd]
    have hrr : F.map ((DerivedCategory.homologyFunctorFactors C n).app K₀.obj).inv ≫
        F.map r.hom ≫ F.map (singleObjHomologySelfIso c n A).hom = F.map b := by
      change F.map r.inv ≫ F.map r.hom ≫ F.map b = F.map b
      rw [← F.map_comp_assoc, r.inv_hom_id, F.map_id, Category.id_comp]
    simp only [Category.assoc, hrr]
  change h.map (rightDerivedSingleTransport F a n).hom ≫ _ = _
  calc
    _ = h.map (inv e) ≫ h.map (Q.map v) ≫ (h.map z ≫ (singleCohomologyIso D n).hom.app B) := by
      rw [he]
      simp only [h.map_comp, Category.assoc]
    _ = h.map (inv e) ≫ (h.map (Q.map v) ≫ t) ≫ a.hom := by rw [ht]; simp only [Category.assoc]
    _ = (h.map (inv e) ≫ s.hom.app L₀.obj ≫ m.hom ≫ F.map b) ≫ a.hom := by
      rw [hc]
      simp only [Category.assoc]
    _ = _ := by rw [← hcomp, Category.assoc]

#print axioms rightDerivedSingleTransport_cohomology

end

end MumfordUpstream.DerivedSingleTransportCohomology
