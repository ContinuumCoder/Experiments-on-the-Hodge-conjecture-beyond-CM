import Mathlib.Algebra.Homology.CochainComplexPlus

/-! # Bounded-below inclusion and section functors commute with shifts -/

namespace MumfordUpstream.CochainPlusShiftFunctions

open CategoryTheory Limits

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

variable {A B : Type*} [Category A] [Category B] [HasZeroObject A] [HasZeroObject B]
  [Preadditive A] [Preadditive B] (F : A ⥤ B) [F.Additive]

private abbrev I := CochainComplex.Plus.ι A
private abbrev J := CochainComplex.Plus.ι B
private abbrev G := F.mapCochainComplexPlus
private abbrev H := F.mapHomologicalComplex (.up ℤ)

/-- Forgetting lower bounds commutes with the canonical shift
comparison of a termwise additive functor. -/
theorem mapPlusShift_inverse (k : ℤ) (K : CochainComplex.Plus A) :
    J.map (((G F).commShiftIso k).inv.app K) ≫
        (H F).map ((I.commShiftIso k).hom.app K) =
      (J.commShiftIso k).hom.app ((G F).obj K) ≫ ((H F).commShiftIso k).inv.app K.obj := by
  let a := ((G F).commShiftIso k).app K
  let b := (J.commShiftIso k).app ((G F).obj K)
  let c := (I.commShiftIso k).app K
  let d := ((H F).commShiftIso k).app K.obj
  let Ja := J.mapIso a
  let Hc := (H F).mapIso c
  have h : Ja.hom ≫ b.hom = Hc.hom ≫ d.hom := by
    let T := shiftFunctor (CochainComplex B ℤ) k
    have h' := NatTrans.shift_app_comm F.mapCochainComplexPlusCompι.hom k K
    simp only [Functor.mapCochainComplexPlusCompι, Iso.refl_hom, NatTrans.id_app,
      Functor.commShiftIso_comp_hom_app, Category.comp_id, Category.id_comp] at h'
    change (Ja.hom ≫ b.hom) ≫ T.map (𝟙 (J.obj ((G F).obj K))) = Hc.hom ≫ d.hom at h'
    rw [T.map_id] at h'
    exact (Category.comp_id (Ja.hom ≫ b.hom)).symm.trans h'
  change Ja.inv ≫ Hc.hom = b.hom ≫ d.inv
  apply (cancel_epi Ja.hom).mp
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← Category.assoc Ja.hom, h, Category.assoc, Iso.hom_inv_id, Category.comp_id]

#print axioms mapPlusShift_inverse

end

end MumfordUpstream.CochainPlusShiftFunctions
