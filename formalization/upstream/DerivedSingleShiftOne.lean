import MumfordUpstream.CochainSingleTransportShiftOne
import MumfordUpstream.DerivedCompositeShift

/-! The degree-one shift of a single object in the bounded-below
derived category comes from the ordinary one-term cochain complex. -/

namespace MumfordUpstream.DerivedSingleShiftOne

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open MumfordUpstream.CochainSingleTransportShiftOne

noncomputable section
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2100000

variable {A : Type*} [Category A] [Abelian A] [HasDerivedCategory A]

private abbrev I := CochainComplex.Plus.ι A
private abbrev J := DerivedCategory.Plus.ι (C := A)
private abbrev Q := DerivedCategory.Q (C := A)
private abbrev Q₀ := DerivedCategory.Plus.Q (C := A)

def derivedSingleShiftOne (L : A) :=
  (((DerivedCategory.Plus.singleFunctors A).shiftIso (1 : ℤ) 1 2 (by decide)).app L)

private abbrev s (L : A) :=
  (((CochainComplex.singleFunctors A).shiftIso (1 : ℤ) 1 2 (by decide)).app L)
private abbrev b (L : A) :=
  (((DerivedCategory.singleFunctors A).shiftIso (1 : ℤ) 1 2 (by decide)).app L)

private theorem quotient_shift_hom (K : CochainComplex.Plus A) :
    (J (A := A)).map (((Q₀ (A := A)).commShiftIso (1 : ℤ)).hom.app K) ≫
      ((J (A := A)).commShiftIso (1 : ℤ)).hom.app ((Q₀ (A := A)).obj K) =
      (Q (A := A)).map (((I (A := A)).commShiftIso (1 : ℤ)).hom.app K) ≫
        ((Q (A := A)).commShiftIso (1 : ℤ)).hom.app K.obj := by
  let e := DerivedCategory.Plus.QCompιIso A
  let S := shiftFunctor (DerivedCategory A) (1 : ℤ)
  let l := (J (A := A)).map (((Q₀ (A := A)).commShiftIso (1 : ℤ)).hom.app K) ≫
    ((J (A := A)).commShiftIso (1 : ℤ)).hom.app ((Q₀ (A := A)).obj K)
  let r := (Q (A := A)).map (((I (A := A)).commShiftIso (1 : ℤ)).hom.app K) ≫
    ((Q (A := A)).commShiftIso (1 : ℤ)).hom.app K.obj
  have h := NatTrans.shift_app_comm e.hom (1 : ℤ) K
  simp only [Functor.commShiftIso_comp_hom_app] at h
  change l ≫ S.map (𝟙 ((J (A := A)).obj ((Q₀ (A := A)).obj K))) = 𝟙 _ ≫ r at h
  rw [S.map_id] at h
  exact (Category.comp_id l).symm.trans (h.trans (Category.id_comp r))

private theorem stdSingleShift_inv (L : A) :
    (J (A := A)).map (derivedSingleShiftOne L).inv ≫
      ((J (A := A)).commShiftIso (1 : ℤ)).hom.app ((DerivedCategory.Plus.singleFunctor A 2).obj L) =
    ShiftedHom.map (s L).inv (Q (A := A)) := by
  let u := ((J (A := A)).commShiftIso (1 : ℤ)).app ((DerivedCategory.Plus.singleFunctor A 2).obj L)
  have h : (J (A := A)).map (derivedSingleShiftOne L).hom = u.hom ≫ (b L).hom := by
    unfold derivedSingleShiftOne DerivedCategory.Plus.singleFunctors
    change (J (A := A)).map
      ((((DerivedCategory.singleFunctors A).lift (J (A := A)) _ _).shiftIso (1 : ℤ) 1 2 (by decide)).hom.app L) = _
    erw [SingleFunctors.map_lift_shiftIso_hom_app]
    simp only [Iso.refl_hom,Iso.refl_inv,NatTrans.id_app]
    change u.hom ≫ (shiftFunctor (DerivedCategory A) (1 : ℤ)).map (𝟙 _) ≫ (b L).hom ≫ 𝟙 _ = _
    erw [(shiftFunctor (DerivedCategory A) (1 : ℤ)).map_id,Category.id_comp,Category.comp_id]
  have h' : (J (A := A)).map (derivedSingleShiftOne L).inv ≫ u.hom = (b L).inv := by
    apply (cancel_mono (b L).hom).mp
    rw [Category.assoc, ← h, ← (J (A := A)).map_comp, (derivedSingleShiftOne L).inv_hom_id,
      (J (A := A)).map_id,(b L).inv_hom_id]
    rfl
  change (J (A := A)).map (derivedSingleShiftOne L).inv ≫ u.hom = _
  rw [h']
  unfold b DerivedCategory.singleFunctors
  change ((((CochainComplex.singleFunctors A).postcomp (Q (A := A))).shiftIso (1 : ℤ) 1 2 (by decide)).inv.app L) = _
  erw [SingleFunctors.postcomp_shiftIso_inv_app]
  rfl

theorem derivedSingleShiftOne_inv_eq (L : A) :
    (Q₀ (A := A)).map (boundedSingleShift L).inv ≫
        ((Q₀ (A := A)).commShiftIso (1 : ℤ)).hom.app (boundedSingleObject L 2) =
      (derivedSingleShiftOne L).inv := by
  let K := boundedSingleObject L 2
  let i := ((I (A := A)).commShiftIso (1 : ℤ)).app K
  have h : (I (A := A)).map (boundedSingleShift L).inv = (s L).inv ≫ i.inv :=
    (CochainComplex.Plus.fullyFaithfulι A).map_preimage _
  apply (J (A := A)).map_injective
  apply (cancel_mono (((J (A := A)).commShiftIso (1 : ℤ)).hom.app ((Q₀ (A := A)).obj K))).mp
  rw [(J (A := A)).map_comp,Category.assoc,quotient_shift_hom]
  refine Eq.trans ?_ (stdSingleShift_inv L).symm
  change (Q (A := A)).map ((I (A := A)).map (boundedSingleShift L).inv) ≫
    (Q (A := A)).map i.hom ≫ ((Q (A := A)).commShiftIso (1 : ℤ)).hom.app K.obj =
    (Q (A := A)).map (s L).inv ≫ ((Q (A := A)).commShiftIso (1 : ℤ)).hom.app K.obj
  rw [← (Q (A := A)).map_comp_assoc,h,Category.assoc,i.inv_hom_id]
  exact congrArg (fun z => (Q (A := A)).map z ≫
    ((Q (A := A)).commShiftIso (1 : ℤ)).hom.app K.obj) (Category.comp_id (s L).inv)

theorem derivedSingleShiftOne_hom_eq (L : A) :
    ((Q₀ (A := A)).commShiftIso (1 : ℤ)).hom.app (boundedSingleObject L 2) ≫
        (derivedSingleShiftOne L).hom =
      (Q₀ (A := A)).map (boundedSingleShift L).hom := by
  let q := Q₀ (A := A)
  let v := boundedSingleShift L
  let s := derivedSingleShiftOne L
  let u := ((q.commShiftIso (1 : ℤ)).app (boundedSingleObject L 2))
  have h : q.map v.inv ≫ u.hom = s.inv := derivedSingleShiftOne_inv_eq L
  apply (cancel_epi (q.map v.inv)).mp
  change q.map v.inv ≫ u.hom ≫ s.hom = q.map v.inv ≫ q.map v.hom
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ s.hom) h).trans
    (s.inv_hom_id.trans (by rw [← q.map_comp,v.inv_hom_id,q.map_id]; rfl)))

#print axioms derivedSingleShiftOne_inv_eq
#print axioms derivedSingleShiftOne_hom_eq

end
end MumfordUpstream.DerivedSingleShiftOne
