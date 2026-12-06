import MumfordUpstream.CochainExactShiftHomology
import MumfordUpstream.CochainPlusShiftFunctions
import MumfordUpstream.DerivedPlusShiftHomology
import MumfordUpstream.DerivedExactCohomologyFunctor

/-! The canonical cohomology comparison for exact change of
coefficients commutes with removal of a two-degree shift. -/

namespace MumfordUpstream.DerivedExactCohomologyShift

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open Mumford.DeligneIntersectionComplex
open MumfordUpstream.DerivedExactCohomologyFunctor MumfordUpstream.DerivedExactCohomologyOnComplex
open MumfordUpstream.DerivedPlusShiftHomology MumfordUpstream.CochainExactShiftHomology
open MumfordUpstream.CochainPlusShiftFunctions

noncomputable section
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000

variable {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

private abbrev B (V : Type*) [Category V] [Abelian V] := CochainComplex.Plus V
private abbrev Q (V : Type*) [Category V] [Abelian V] [HasDerivedCategory V] := DerivedCategory.Plus.Q (C := V)
private abbrev I (V : Type*) [Category V] [Abelian V] := CochainComplex.Plus.ι V
private abbrev R := F.rightDerivedFunctorPlus
private abbrev M := F.mapCochainComplexPlus
private abbrev Mc := F.mapHomologicalComplex (.up ℤ)
private abbrev T := shiftFunctor (DerivedCategory.Plus D) (-2 : ℤ)
private abbrev H (V : Type*) [Category V] [Abelian V] [HasDerivedCategory V] (n : ℤ) :=
  DerivedCategory.Plus.homologyFunctor V n
private abbrev Hc (V : Type*) [Category V] [Abelian V] (n : ℤ) :=
  HomologicalComplex.homologyFunctor V (.up ℤ) n
private abbrev σ (V : Type*) [Category V] [Abelian V] [HasDerivedCategory V] (n m : ℤ) (h : -2+n=m) :=
  ((H V 0).shiftIso (-2 : ℤ) n m h).hom
private abbrev τ (V : Type*) [Category V] [Abelian V] (n m : ℤ) (h : -2+n=m) :=
  (CochainComplex.ShiftSequence.shiftIso V (-2 : ℤ) n m h).hom
private abbrev β (V : Type*) [Category V] [Abelian V] [HasDerivedCategory V] (n : ℤ) :=
  (DerivedCategory.homologyFunctorFactors V n).hom
private abbrev compare (n : ℤ) := (derivedExactCohomologyNatIso F n).hom
private abbrev u := F.rightDerivedFunctorPlusUnit

private theorem mapPlusShift_hom (K : B C) :
    (I D).map (((M F).commShiftIso (-2 : ℤ)).hom.app K) ≫
        ((I D).commShiftIso (-2 : ℤ)).hom.app ((M F).obj K) =
      (Mc F).map (((I C).commShiftIso (-2 : ℤ)).hom.app K) ≫ ((Mc F).commShiftIso (-2 : ℤ)).hom.app K.obj := by
  let a := (I D).mapIso (((M F).commShiftIso (-2 : ℤ)).app K)
  let b := ((I D).commShiftIso (-2 : ℤ)).app ((M F).obj K)
  let c := (Mc F).mapIso (((I C).commShiftIso (-2 : ℤ)).app K)
  let d := ((Mc F).commShiftIso (-2 : ℤ)).app K.obj
  have h : a.inv ≫ c.hom = b.hom ≫ d.inv := mapPlusShift_inverse F (-2 : ℤ) K
  change a.hom ≫ b.hom = c.hom ≫ d.hom
  apply (cancel_mono d.inv).mp
  simpa only [Category.assoc, Iso.hom_inv_id, Iso.hom_inv_id_assoc, Category.comp_id] using
    congrArg (a.hom ≫ ·) h.symm

private theorem exactCohomology_onUnit (n : ℤ) (K : B C) :
    (H D n).map ((u F).app K) ≫ (compare F n).app ((Q C).obj K) =
      (β D n).app ((M F).obj K).obj ≫ ((K.obj.sc n).mapHomologyIso F).hom ≫
        F.map ((DerivedCategory.homologyFunctorFactors C n).inv.app K.obj) := by
  rw [derivedExactCohomologyNatIso_hom_app_complex]
  let e := @asIso _ _ _ _ ((u F).app K) (isIso_rightDerivedUnit_of_exact F K)
  unfold derivedExactCohomologyOnComplexIso
  simp only [Iso.trans_hom,Functor.mapIso_hom,Iso.symm_hom,Category.assoc]
  change (H D n).map e.hom ≫ (H D n).map e.inv ≫ _ = _
  simp only [← (H D n).map_comp_assoc,e.hom_inv_id,(H D n).map_id,Category.id_comp]
  rfl

private theorem shiftedhomology_onMappedComplex (K : B C) (n m : ℤ) (h : -2+n=m) :
    (H D n).map ((Q D).map (((M F).commShiftIso (-2 : ℤ)).hom.app K)) ≫
      (H D n).map (((Q D).commShiftIso (-2 : ℤ)).hom.app ((M F).obj K)) ≫
      (σ D n m h).app ((Q D).obj ((M F).obj K)) ≫ (β D m).app ((M F).obj K).obj =
    (β D n).app ((M F).obj (K⟦(-2 : ℤ)⟧)).obj ≫
      (Hc D n).map ((Mc F).map (((I C).commShiftIso (-2 : ℤ)).hom.app K)) ≫
      (Hc D n).map (((Mc F).commShiftIso (-2 : ℤ)).hom.app K.obj) ≫
      (τ D n m h).app ((M F).obj K).obj := by
  let g := ((M F).commShiftIso (-2 : ℤ)).hom.app K
  let M₀ := (M F).obj K
  let M₁ := (M F).obj (K⟦(-2 : ℤ)⟧)
  let sh := ((I D).commShiftIso (-2 : ℤ)).hom.app M₀
  let z := (τ D n m h).app M₀.obj
  have hβ := (β D n).naturality g.hom
  change (H D n).map ((Q D).map g) ≫ (β D n).app (M₀⟦(-2 : ℤ)⟧).obj =
    (β D n).app M₁.obj ≫ (Hc D n).map ((I D).map g) at hβ
  have hn := shift_homology_normalized D M₀ (-2) n m h
  have hw := mapPlusShift_hom F K
  change (H D n).map ((Q D).map g) ≫ ((H D n).map (((Q D).commShiftIso (-2 : ℤ)).hom.app M₀) ≫
      (σ D n m h).app ((Q D).obj M₀) ≫ (β D m).app M₀.obj) = _
  rw [hn]
  rw [reassoc_of% hβ,← (Hc D n).map_comp_assoc]
  change (β D n).app M₁.obj ≫ (Hc D n).map ((I D).map g ≫ sh) ≫ z = _
  rw [hw,(Hc D n).map_comp,Category.assoc]

/-- The exact comparison of cohomology respects a shift by two in the
derived category, with the same normalization as its cochain model. -/
theorem derivedExactCohomologyNatIso_shiftTwo_onComplex (K : B C) (n m : ℤ) (h : -2+n=m) :
    (H D n).map (((R F).commShiftIso (-2 : ℤ)).hom.app ((Q C).obj K)) ≫
      (σ D n m h).app ((R F).obj ((Q C).obj K)) ≫ (compare F m).app ((Q C).obj K) =
    (compare F n).app (((Q C).obj K)⟦(-2 : ℤ)⟧) ≫ F.map ((σ C n m h).app ((Q C).obj K)) := by
  let A := (Q C).obj K
  let B₀ := (Q D).obj ((M F).obj K)
  let v := ((Q C).commShiftIso (-2 : ℤ)).hom.app K
  let w := ((Q D).commShiftIso (-2 : ℤ)).hom.app ((M F).obj K)
  let d := ((R F).commShiftIso (-2 : ℤ)).hom.app A
  let g := ((M F).commShiftIso (-2 : ℤ)).hom.app K
  let z := (u F).app (K⟦(-2 : ℤ)⟧)
  let t := (u F).app K
  letI : IsIso z := isIso_rightDerivedUnit_of_exact F (K⟦(-2 : ℤ)⟧)
  have hu : (Q D).map g ≫ w ≫ (T (D := D)).map t = z ≫ (R F).map v ≫ d := by
    simpa only [g,w,t,z,v,d,T,Functor.commShiftIso_comp_hom_app,Category.assoc] using
      NatTrans.shift_app_comm (u F) (-2 : ℤ) K
  have hs := (σ D n m h).naturality t
  have hb := (compare F n).naturality v
  change (H D n).map ((T (D := D)).map t) ≫ (σ D n m h).app ((R F).obj A) =
    (σ D n m h).app B₀ ≫ (H D m).map t at hs
  change (H D n).map ((R F).map v) ≫ (compare F n).app (A⟦(-2 : ℤ)⟧) =
    (compare F n).app ((Q C).obj (K⟦(-2 : ℤ)⟧)) ≫ F.map ((H C n).map v) at hb
  have hC := shift_homology_normalized C K (-2) n m h
  have hΦ := shiftedhomology_onMappedComplex F K n m h
  let e := (H D n).map z ≫ (H D n).map ((R F).map v)
  letI : IsIso e := by dsimp only [e]; infer_instance
  apply (cancel_epi e).mp
  simp only [e,Category.assoc]
  have hu' : (z ≫ (R F).map v) ≫ d = (Q D).map g ≫ w ≫ (T (D := D)).map t :=
    (Category.assoc _ _ _).trans hu.symm
  rw [← (H D n).map_comp_assoc,← (H D n).map_comp_assoc]
  change (H D n).map ((z ≫ (R F).map v) ≫ d) ≫ _ = _
  rw [hu']
  simp only [(H D n).map_comp,Category.assoc]
  rw [reassoc_of% hs, exactCohomology_onUnit F m K, reassoc_of% hΦ]
  rw [reassoc_of% hb, reassoc_of% (exactCohomology_onUnit F n (K⟦(-2 : ℤ)⟧))]
  simp only [← F.map_comp_assoc]
  have hC' : (DerivedCategory.homologyFunctorFactors C n).inv.app (K⟦(-2 : ℤ)⟧).obj ≫
      (H C n).map v ≫ (σ C n m h).app A =
      (Hc C n).map (((I C).commShiftIso (-2 : ℤ)).hom.app K) ≫ (τ C n m h).app K.obj ≫
        (DerivedCategory.homologyFunctorFactors C m).inv.app K.obj := by
    let b := (DerivedCategory.homologyFunctorFactors C n).app (K⟦(-2 : ℤ)⟧).obj
    let e := (DerivedCategory.homologyFunctorFactors C m).app K.obj
    let a := (H C n).map v
    let s := (σ C n m h).app A
    let q := (Hc C n).map (((I C).commShiftIso (-2 : ℤ)).hom.app K)
    let t := (τ C n m h).app K.obj
    have h : a ≫ s ≫ e.hom = b.hom ≫ q ≫ t := hC
    change b.inv ≫ a ≫ s = q ≫ t ≫ e.inv
    apply (cancel_mono e.hom).mp
    simp only [Category.assoc, e.inv_hom_id, Category.comp_id]
    exact (congrArg (b.inv ≫ ·) h).trans (b.inv_hom_id_assoc _)
  rw [← F.map_comp,Category.assoc,hC']
  simp only [F.map_comp]
  let α := ((I C).commShiftIso (-2 : ℤ)).hom.app K
  have hNat := ShortComplex.mapHomologyIso_hom_naturality ((shortComplexFunctor C (.up ℤ) n).map α) F
  change (Hc D n).map ((Mc F).map α) ≫ (((K.obj⟦(-2 : ℤ)⟧).sc n).mapHomologyIso F).hom =
    (((K⟦(-2 : ℤ)⟧).obj.sc n).mapHomologyIso F).hom ≫ F.map ((Hc C n).map α) at hNat
  have hOrd := cochainExactShiftHomology_hom F K.obj n m h
  change (Hc D n).map (((Mc F).commShiftIso (-2 : ℤ)).hom.app K.obj) ≫
    (τ D n m h).app ((M F).obj K).obj ≫ ((K.obj.sc m).mapHomologyIso F).hom =
    (((K.obj⟦(-2 : ℤ)⟧).sc n).mapHomologyIso F).hom ≫ F.map ((τ C n m h).app K.obj) at hOrd
  rw [reassoc_of% hOrd, reassoc_of% hNat]

#print axioms derivedExactCohomologyNatIso_shiftTwo_onComplex

theorem derivedExactCohomologyNatIso_shiftTwo (K : DerivedCategory.Plus C) (n m : ℤ) (h : -2+n=m) :
    (H D n).map (((R F).commShiftIso (-2 : ℤ)).hom.app K) ≫
      (σ D n m h).app ((R F).obj K) ≫ (compare F m).app K =
    (compare F n).app (K⟦(-2 : ℤ)⟧) ≫ F.map ((σ C n m h).app K) := by
  let Q₀ := Q C
  letI := Localization.essSurj Q₀ (CochainComplex.Plus.quasiIso C)
  let L := Q₀.objPreimage K
  let A := Q₀.obj L
  let e : A ≅ K := Q₀.objObjPreimageIso K
  let S := shiftFunctor (DerivedCategory.Plus C) (-2 : ℤ)
  let Sd := T (D := D)
  let a := ((R F).commShiftIso (-2 : ℤ)).hom
  let p := (H D n).map ((R F).map (S.map e.hom))
  letI : IsIso p := by dsimp only [p]; infer_instance
  have ha : (R F).map (S.map e.hom) ≫ a.app K = a.app A ≫ Sd.map ((R F).map e.hom) := a.naturality e.hom
  have hd := (σ D n m h).naturality ((R F).map e.hom)
  have hc := (σ C n m h).naturality e.hom
  have hq := (compare F m).naturality e.hom
  have hp := (compare F n).naturality (S.map e.hom)
  change (H D n).map (Sd.map ((R F).map e.hom)) ≫ (σ D n m h).app ((R F).obj K) =
    (σ D n m h).app ((R F).obj A) ≫ (H D m).map ((R F).map e.hom) at hd
  change (H C n).map (S.map e.hom) ≫ (σ C n m h).app K =
    (σ C n m h).app A ≫ (H C m).map e.hom at hc
  change (H D m).map ((R F).map e.hom) ≫ (compare F m).app K =
    (compare F m).app A ≫ F.map ((H C m).map e.hom) at hq
  change (H D n).map ((R F).map (S.map e.hom)) ≫ (compare F n).app (K⟦(-2 : ℤ)⟧) =
    (compare F n).app (A⟦(-2 : ℤ)⟧) ≫ F.map ((H C n).map (S.map e.hom)) at hp
  have hA := derivedExactCohomologyNatIso_shiftTwo_onComplex F L n m h
  apply (cancel_epi p).mp
  simp only [p,Category.assoc]
  rw [← (H D n).map_comp_assoc,ha,(H D n).map_comp,Category.assoc,reassoc_of% hd,hq]
  rw [reassoc_of% hA]
  rw [reassoc_of% hp]
  let c := (compare F n).app (A⟦(-2 : ℤ)⟧)
  change c ≫ F.map ((σ C n m h).app A) ≫ F.map ((H C m).map e.hom) =
    c ≫ F.map ((H C n).map (S.map e.hom)) ≫ F.map ((σ C n m h).app K)
  rw [← F.map_comp,← F.map_comp,hc]

#print axioms derivedExactCohomologyNatIso_shiftTwo

end
end MumfordUpstream.DerivedExactCohomologyShift
