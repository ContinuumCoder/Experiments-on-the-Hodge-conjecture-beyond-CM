import Mathlib.Algebra.Homology.DerivedCategory.Plus
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence

/-! # The derived degree shift in the actual bounded-below cochain model -/

namespace MumfordUpstream.DerivedPlusShiftHomology

open CategoryTheory HomologicalComplex

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2300000

variable (D : Type*) [Category D] [Abelian D] [HasDerivedCategory D]

private abbrev Qp := DerivedCategory.Plus.Q (C := D)
private abbrev Qf := DerivedCategory.Q (C := D)
private abbrev I := CochainComplex.Plus.ι D
private abbrev J := DerivedCategory.Plus.ι (C := D)
private abbrev Hp := DerivedCategory.Plus.homologyFunctor D
private abbrev Hf := DerivedCategory.homologyFunctor D
private abbrev Hc := HomologicalComplex.homologyFunctor D (.up ℤ)

private theorem quotient_shift_hom (L : CochainComplex.Plus D) (k : ℤ) :
    (J D).map (((Qp D).commShiftIso k).hom.app L) ≫ ((J D).commShiftIso k).hom.app ((Qp D).obj L) =
      (Qf D).map (((I D).commShiftIso k).hom.app L) ≫ ((Qf D).commShiftIso k).hom.app L.obj := by
  let G := DerivedCategory.Plus.QCompιIso D
  let T := shiftFunctor (DerivedCategory D) k
  let l := (J D).map (((Qp D).commShiftIso k).hom.app L) ≫ ((J D).commShiftIso k).hom.app ((Qp D).obj L)
  let r := (Qf D).map (((I D).commShiftIso k).hom.app L) ≫ ((Qf D).commShiftIso k).hom.app L.obj
  have h := NatTrans.shift_app_comm G.hom k L
  simp only [Functor.commShiftIso_comp_hom_app] at h
  change l ≫ T.map (𝟙 ((J D).obj ((Qp D).obj L))) = 𝟙 _ ≫ r at h
  rw [T.map_id] at h
  exact (Category.comp_id l).symm.trans (h.trans (Category.id_comp r))

/-- Through the canonical homology comparison, the usual derived shift
is exactly the ordinary shift on the original bounded-below complex. -/
theorem shift_homology_normalized (L : CochainComplex.Plus D) (k n m : ℤ) (h : k+n=m) :
    (Hp D n).map (((Qp D).commShiftIso k).hom.app L) ≫ ((Hp D 0).shiftIso k n m h).hom.app ((Qp D).obj L) ≫
        (DerivedCategory.homologyFunctorFactors D m).hom.app L.obj =
      (DerivedCategory.homologyFunctorFactors D n).hom.app (L⟦k⟧).obj ≫
        (Hc D n).map (((I D).commShiftIso k).hom.app L) ≫ ((Hc D 0).shiftIso k n m h).hom.app L.obj := by
  let w := ((Qp D).commShiftIso k).app L
  let u := ((J D).commShiftIso k).app ((Qp D).obj L)
  let v := ((I D).commShiftIso k).app L
  let σ := ((Hf D 0).shiftIso k n m h).app ((Qf D).obj L.obj)
  let α := (DerivedCategory.homologyFunctorFactors D n).app (L⟦k⟧).obj
  let β := (DerivedCategory.homologyFunctorFactors D m).app L.obj
  let σc := ((Hc D 0).shiftIso k n m h).app L.obj
  let w' : ShiftedHom (L⟦k⟧).obj L.obj k := v.hom
  let q := ShiftedHom.map w' (Qf D)
  have hq : (J D).map w.hom ≫ u.hom = q := quotient_shift_hom D L k
  have h' := DerivedCategory.shiftMap_homologyFunctor_map_Q w' n m h
  change (Hf D n).map q ≫ σ.hom = α.hom ≫ ((Hc D n).map v.hom ≫ σc.hom) ≫ β.inv at h'
  have hσ : ((Hp D 0).shiftIso k n m h).hom.app ((Qp D).obj L) =
      (Hf D n).map u.hom ≫ σ.hom := by
    change (((J D) ⋙ (Hf D 0)).shiftIso k n m h).hom.app ((Qp D).obj L) = _
    change ((Functor.ShiftSequence.leftComp (Iso.refl ((J D) ⋙ (Hf D 0))) ℤ).shiftIso k n m h).hom.app
      ((Qp D).obj L) = _
    simp only [Functor.ShiftSequence.leftComp_shiftIso, Iso.trans_hom, Iso.symm_hom,
      NatTrans.comp_app, Functor.associator_inv_app, Functor.associator_hom_app,
      Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom, Functor.whiskerLeft_app,
      Functor.whiskerRight_app, Category.id_comp]
    exact Category.id_comp ((Hf D n).map u.hom ≫ σ.hom)
  rw [hσ]
  have hm : (Hf D n).map ((J D).map w.hom) ≫ (Hf D n).map u.hom = (Hf D n).map q := by
    rw [← Functor.map_comp, hq]
  calc
    _ = (((Hf D n).map ((J D).map w.hom) ≫ (Hf D n).map u.hom) ≫ σ.hom) ≫ β.hom := by
      simp only [Category.assoc]
      rfl
    _ = ((Hf D n).map q ≫ σ.hom) ≫ β.hom := congrArg (fun z => (z ≫ σ.hom) ≫ β.hom) hm
    _ = _ := by rw [h']; simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]; rfl

#print axioms shift_homology_normalized

end

end MumfordUpstream.DerivedPlusShiftHomology
