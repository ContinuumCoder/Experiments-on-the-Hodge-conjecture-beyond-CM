import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.CategoryTheory.Shift.SingleFunctors

/-! Successive changes of the placement of one coefficient object
induce the canonical single change of placement in cohomology. -/

namespace MumfordUpstream.SingleCohomologyShiftCoherence

open CategoryTheory

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

variable {C D E : Type*} [Category C] [Category D] [Category E] [HasShift D ℤ]
  (F : SingleFunctors C D ℤ) (H : D ⥤ E) [H.ShiftSequence ℤ]

def singleCohomologyShift (s d d' n n' : ℤ) (hd : s+d=d') (hn : s+n=n') (L : C) :
    (H.shift n).obj ((F.functor d).obj L) ≅ (H.shift n').obj ((F.functor d').obj L) :=
  (H.shift n).mapIso ((F.shiftIso s d d' hd).app L).symm ≪≫
    (H.shiftIso s n n' hn).app ((F.functor d').obj L)

theorem singleCohomologyShift_comp (s t u d d' d'' n n' n'' : ℤ)
    (hst : t+s=u) (hd : s+d=d') (hd' : t+d'=d'')
    (hn : s+n=n') (hn' : t+n'=n'') (L : C) :
    (singleCohomologyShift F H s d d' n n' hd hn L).hom ≫
      (singleCohomologyShift F H t d' d'' n' n'' hd' hn' L).hom =
    (singleCohomologyShift F H u d d'' n n'' (by omega) (by omega) L).hom := by
  let x := (F.shiftIso s d d' hd).inv.app L
  let y := (F.shiftIso t d' d'' hd').inv.app L
  let U := (F.functor d'').obj L
  let v := shiftFunctorAdd' D t s u hst
  let A := H.shift n
  let B := H.shift n'
  let b := H.shiftIso s n n' hn
  let c := H.shiftIso t n' n'' hn'
  have hy : A.map ((shiftFunctor D s).map y) ≫ b.hom.app ((shiftFunctor D t).obj U) =
      b.hom.app ((F.functor d').obj L) ≫ B.map y := b.hom.naturality y
  have hF : (F.shiftIso u d d'' (by omega)).inv.app L =
      x ≫ (shiftFunctor D s).map y ≫ v.inv.app U :=
    F.shiftIso_add'_inv_app s t u hst d d' d'' hd hd' L
  have hH : (H.shiftIso u n n'' (by omega)).hom.app U =
      A.map (v.hom.app U) ≫ b.hom.app ((shiftFunctor D t).obj U) ≫ c.hom.app U :=
    H.shiftIso_add'_hom_app s t u hst n n' n'' hn hn' U
  change (A.map x ≫ b.hom.app ((F.functor d').obj L)) ≫ (B.map y ≫ c.hom.app U) =
    A.map ((F.shiftIso u d d'' (by omega)).inv.app L) ≫ (H.shiftIso u n n'' (by omega)).hom.app U
  rw [hF,hH]
  simp only [A.map_comp,Category.assoc]
  have hv : A.map (v.inv.app U) ≫ A.map (v.hom.app U) = 𝟙 _ :=
    ((A.mapIso (v.app U)).inv_hom_id)
  rw [reassoc_of% hv, reassoc_of% hy]

#print axioms singleCohomologyShift_comp

end
end MumfordUpstream.SingleCohomologyShiftCoherence
