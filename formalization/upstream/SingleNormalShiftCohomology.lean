import MumfordUpstream.DerivedSingleTransportCohomology
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence

/-! The canonical shift of a single sheaf preserves the surviving
cohomology sheaf with its given normalization. -/

namespace MumfordUpstream.SingleNormalShiftCohomology

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open Mumford.SingleDegreeNormalization
open MumfordUpstream.DerivedSingleTransportCohomology

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000

variable {A : Type*} [Category A] [Abelian A]

private abbrev c := ComplexShape.up ℤ
private abbrev K (L : A) (n : ℤ) := (CochainComplex.singleFunctor A n).obj L
private abbrev s (L : A) := (((CochainComplex.singleFunctors A).shiftIso 1 1 2 (by decide)).app L)
private abbrev a₁ (L : A) := singleObjHomologySelfIso c 1 L
private abbrev a₂ (L : A) := singleObjHomologySelfIso c 2 L

theorem cochainSingleNormalShift_homology (L : A) :
    (HomologicalComplex.homologyFunctor A c 0).shiftMap (n := (1 : ℤ)) (s L).inv 1 2 (by decide) ≫
      (a₂ L).hom = (a₁ L).hom := by
  let X := K L 1
  let Y := K L 2
  let S := X.sc 1
  let T := Y.sc 2
  let f := (shortComplexFunctor A c 1).map (s L).inv
  let g := (CochainComplex.shiftShortComplexFunctorIso A 1 1 2 (by decide)).hom.app Y
  let r : S ⟶ T := f ≫ g
  have h₁ : S.homologyπ ≫ (a₁ L).hom = S.iCycles ≫ (singleObjXSelf c 1 L).hom :=
    homologyπ_singleObjHomologySelfIso_hom _ _ _
  have h₂ : T.homologyπ ≫ (a₂ L).hom = T.iCycles ≫ (singleObjXSelf c 2 L).hom :=
    homologyπ_singleObjHomologySelfIso_hom _ _ _
  have hr : r.τ₂ ≫ (singleObjXSelf c 2 L).hom = (singleObjXSelf c 1 L).hom := by
    simp only [r,ShortComplex.comp_τ₂,Category.assoc]
    change (s L).inv.f 1 ≫ g.τ₂ ≫ (singleObjXSelf c 2 L).hom = (singleObjXSelf c 1 L).hom
    have hx : X.X 1 = L := single_obj_X_self _ _ _
    have hy : Y.X 2 = L := single_obj_X_self _ _ _
    have hs : (Y⟦(1 : ℤ)⟧).X 1 = Y.X 2 := rfl
    have hf : (s L).inv.f 1 = eqToHom (hx.trans (hy.symm.trans hs.symm)) := rfl
    have hg : g.τ₂ = eqToHom hs := rfl
    change (s L).inv.f 1 ≫ g.τ₂ ≫ eqToHom hy = eqToHom hx
    erw [hf,hg,eqToHom_trans_assoc,eqToHom_trans]
  change ((HomologicalComplex.homologyFunctor A c 1).map (s L).inv ≫
      (CochainComplex.ShiftSequence.shiftIso A 1 1 2 (by decide)).hom.app Y) ≫
        (a₂ L).hom = _
  rw [CochainComplex.ShiftSequence.shiftIso_hom_app]
  change (ShortComplex.homologyMap f ≫ ShortComplex.homologyMap g) ≫ (a₂ L).hom = _
  rw [← ShortComplex.homologyMap_comp]
  apply (cancel_epi S.homologyπ).mp
  change S.homologyπ ≫ (ShortComplex.homologyMap r ≫ (a₂ L).hom) = S.homologyπ ≫ (a₁ L).hom
  erw [ShortComplex.homologyπ_naturality_assoc,h₂,← Category.assoc (ShortComplex.cyclesMap r),
    ShortComplex.cyclesMap_i,Category.assoc,hr,h₁]

#print axioms cochainSingleNormalShift_homology

variable [HasDerivedCategory A]

private abbrev I := DerivedCategory.Plus.ι (C := A)
private abbrev HD := DerivedCategory.homologyFunctor A
private abbrev HP := DerivedCategory.Plus.homologyFunctor A
private abbrev p (L : A) := (((DerivedCategory.Plus.singleFunctors A).shiftIso 1 1 2 (by decide)).app L)
private abbrev d (L : A) := (((DerivedCategory.singleFunctors A).shiftIso 1 1 2 (by decide)).app L)
private abbrev Q := DerivedCategory.Q (C := A)

private theorem derivedNormalShiftMap (L : A) :
    ShiftedHom.map (p L).inv I = ShiftedHom.map (s L).inv Q := by
  let a := p L
  let b := d L
  let u := ((I (A := A)).commShiftIso (1 : ℤ)).app
    ((DerivedCategory.Plus.singleFunctor A 2).obj L)
  have ha : I.map a.hom = u.hom ≫ b.hom := by
    unfold a p DerivedCategory.Plus.singleFunctors
    change I.map ((((DerivedCategory.singleFunctors A).lift I _ _).shiftIso 1 1 2 (by decide)).hom.app L) = _
    erw [SingleFunctors.map_lift_shiftIso_hom_app]
    simp only [Iso.refl_hom,Iso.refl_inv,NatTrans.id_app]
    change u.hom ≫ (shiftFunctor (DerivedCategory A) (1 : ℤ)).map (𝟙 _) ≫ b.hom ≫ 𝟙 _ = _
    erw [(shiftFunctor (DerivedCategory A) (1 : ℤ)).map_id,Category.id_comp,Category.comp_id]
  have hb : I.map a.inv ≫ u.hom = b.inv := by
    apply (cancel_mono b.hom).mp
    rw [Category.assoc, ← ha, ← I.map_comp, a.inv_hom_id, I.map_id, b.inv_hom_id]
    rfl
  change I.map a.inv ≫ u.hom = _
  rw [hb]
  unfold b d DerivedCategory.singleFunctors
  change ((((CochainComplex.singleFunctors A).postcomp Q).shiftIso 1 1 2 (by decide)).inv.app L) = _
  erw [SingleFunctors.postcomp_shiftIso_inv_app]
  rfl

/-- The canonical shift of a single sheaf agrees with the standard
single-sheaf cohomology normalization. -/
theorem derivedSingleNormalShift_homology (L : A) :
    (HP (A := A) 0).shiftMap (n := (1 : ℤ)) (p L).inv 1 2 (by decide) ≫
      (singleCohomologyIso A 2).hom.app L = (singleCohomologyIso A 1).hom.app L := by
  have h : (HP (A := A) 0).shiftMap (n := (1 : ℤ)) (p L).inv 1 2 (by decide) =
      (HD (A := A) 0).shiftMap (ShiftedHom.map (p L).inv I) 1 2 (by decide) := by
    change (I ⋙ HD (A := A) 0).shiftMap (n := (1 : ℤ)) (p L).inv 1 2 (by decide) = _
    simp [Functor.shiftMap,ShiftedHom.map,Functor.shiftIso,Functor.ShiftSequence.leftComp,Functor.map_comp]
    erw [Category.id_comp]
    rfl
  rw [h,derivedNormalShiftMap,DerivedCategory.shiftMap_homologyFunctor_map_Q (s L).inv 1 2 (by decide),
    singleCohomologyIso_from_cochain,singleCohomologyIso_from_cochain]
  let h₁ := (DerivedCategory.homologyFunctorFactors A 1).app (K L 1)
  let h₂ := (DerivedCategory.homologyFunctorFactors A 2).app (K L 2)
  change (h₁.hom ≫ (HomologicalComplex.homologyFunctor A c 0).shiftMap (n := (1 : ℤ)) (s L).inv 1 2
      (by decide) ≫ h₂.inv) ≫ h₂.hom ≫ (a₂ L).hom = h₁.hom ≫ (a₁ L).hom
  simp only [Category.assoc,h₂.inv_hom_id_assoc,cochainSingleNormalShift_homology]

#print axioms derivedSingleNormalShift_homology

end
end MumfordUpstream.SingleNormalShiftCohomology
