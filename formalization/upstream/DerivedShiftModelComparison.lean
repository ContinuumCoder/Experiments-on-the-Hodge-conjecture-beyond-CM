import MumfordUpstream.DerivedCompositeShift
import OAI.Algebra.Homology.DerivedFunctorPlusShift

/-! The two coherent shift structures on the same derived functor
are determined by its unit on bounded-below injective complexes. -/

namespace MumfordUpstream.DerivedShiftModelComparison

open CategoryTheory
open OAI.Algebra.Homology.DerivedFunctorPlusShift

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

variable {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]
  (F : C ⥤ D) [F.Additive]

private abbrev R := F.rightDerivedFunctorPlus
private abbrev Q := DerivedCategory.Plus.Qh (C := C)
private abbrev B := F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh

abbrev mathlibDerivedShift := Functor.instCommShiftPlusRightDerivedFunctorPlusInt F
abbrev injectiveDerivedShift :=
  OAI.Algebra.Homology.DerivedFunctorPlusShift.CategoryTheory.Functor.rightDerivedFunctorPlusCommShift F

def mathlibShiftIso (n : ℤ) : shiftFunctor _ n ⋙ R F ≅ R F ⋙ shiftFunctor _ n :=
  @Functor.commShiftIso _ _ _ _ (R F) ℤ _ _ _ (mathlibDerivedShift F) n

def injectiveShiftIso (n : ℤ) : shiftFunctor _ n ⋙ R F ≅ R F ⋙ shiftFunctor _ n :=
  @Functor.commShiftIso _ _ _ _ (R F) ℤ _ _ _ (injectiveDerivedShift F) n

private theorem mathlibUnitShift (n : ℤ) (K : HomotopyCategory.Plus C) :
    ((B F).commShiftIso n).hom.app K ≫ (F.rightDerivedFunctorPlusUnith.app K)⟦n⟧' =
    F.rightDerivedFunctorPlusUnith.app (K⟦n⟧) ≫
      (R F).map ((Q.commShiftIso n).hom.app K) ≫ (mathlibShiftIso F n).hom.app (Q.obj K) := by
  letI : (R F).CommShift ℤ := mathlibDerivedShift F
  simpa only [mathlibShiftIso,Functor.commShiftIso_comp_hom_app,Category.assoc] using
    NatTrans.shift_app_comm F.rightDerivedFunctorPlusUnith n K

private theorem injectiveUnitShift (n : ℤ) (K : HomotopyCategory.Plus C) :
    ((B F).commShiftIso n).hom.app K ≫ (F.rightDerivedFunctorPlusUnith.app K)⟦n⟧' =
    F.rightDerivedFunctorPlusUnith.app (K⟦n⟧) ≫
      (R F).map ((Q.commShiftIso n).hom.app K) ≫ (injectiveShiftIso F n).hom.app (Q.obj K) := by
  letI : (R F).CommShift ℤ := injectiveDerivedShift F
  letI := OAI.Algebra.Homology.DerivedFunctorPlusShift.CategoryTheory.Functor.rightDerivedFunctorPlusUnitCommShift F
  simpa only [injectiveShiftIso,Functor.commShiftIso_comp_hom_app,Category.assoc] using
    NatTrans.shift_app_comm F.rightDerivedFunctorPlusUnith n K

theorem derivedShiftIso_hom_eq (n : ℤ) (X : DerivedCategory.Plus C) :
    (mathlibShiftIso F n).hom.app X = (injectiveShiftIso F n).hom.app X := by
  let I := (InjectiveObject.ι C).mapHomotopyCategoryPlus
  let J := I ⋙ Q
  let : J.EssSurj :=
    inferInstanceAs ((OAI.Algebra.Homology.DerivedFunctorPlusShift.HomotopyCategory.Plus.injectiveToDerived C).EssSurj)
  let L := J.objPreimage X
  let K := I.obj L
  let e := J.objObjPreimageIso X
  let a := (mathlibShiftIso F n).hom
  let b := (injectiveShiftIso F n).hom
  have hK : a.app (Q.obj K) = b.app (Q.obj K) := by
    let q := ((Q.commShiftIso n).app K)
    let p := F.rightDerivedFunctorPlusUnith.app (K⟦n⟧)
    have hp : IsIso p := by
      let S := (I.commShiftIso n).app L
      let i := F.rightDerivedFunctorPlusUnith
      have hI : IsIso (i.app (I.obj (L⟦n⟧))) :=
        (HomotopyCategory.Plus.localizerMorphism_derives (B F)).isIso_of_isRightDerivedFunctor i (L⟦n⟧)
      have h : (B F).map S.hom ≫ p =
          i.app (I.obj (L⟦n⟧)) ≫ (Q ⋙ R F).map S.hom := i.naturality S.hom
      letI := hI
      have h' : IsIso ((B F).map S.hom ≫ p) := by
        rw [h]
        infer_instance
      exact IsIso.of_isIso_comp_left ((B F).map S.hom) p
    letI : IsIso p := hp
    let d := p ≫ (R F).map q.hom
    letI : Epi d := by dsimp only [d]; infer_instance
    apply (cancel_epi d).mp
    exact (Category.assoc _ _ _).trans ((mathlibUnitShift F n K).symm.trans
      ((injectiveUnitShift F n K).trans (Category.assoc _ _ _).symm))
  let S := (shiftFunctor _ n ⋙ R F).mapIso e
  apply (cancel_epi S.hom).mp
  exact (a.naturality e.hom).trans ((congrArg (· ≫ (R F ⋙ shiftFunctor _ n).map e.hom) hK).trans
    (b.naturality e.hom).symm)

#print axioms derivedShiftIso_hom_eq

end
end MumfordUpstream.DerivedShiftModelComparison
