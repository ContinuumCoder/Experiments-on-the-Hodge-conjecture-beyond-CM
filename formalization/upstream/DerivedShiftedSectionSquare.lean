import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus

/-! # A shifted square of actual section complexes survives derivation -/

namespace MumfordUpstream.DerivedShiftedSectionSquare

open CategoryTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000

variable {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]
  (F : C ⥤ D) [F.Additive]

private abbrev CD := DerivedCategory.Plus.Q (C := C)
private abbrev DD := DerivedCategory.Plus.Q (C := D)
private abbrev P := F.mapCochainComplexPlus
private abbrev R := F.rightDerivedFunctorPlus
private abbrev η := F.rightDerivedFunctorPlusUnit

private theorem shiftedUnit (k : ℤ) (K : CochainComplex.Plus C) :
    (shiftFunctor _ k).map ((η F).app K) ≫ ((R F).commShiftIso k).inv.app (CD.obj K) ≫
      (R F).map ((CD.commShiftIso k).inv.app K) =
    (DD.commShiftIso k).inv.app ((P F).obj K) ≫ (DD : _ ⥤ _).map (((P F).commShiftIso k).inv.app K) ≫
      (η F).app (K⟦k⟧) := by
  let a := ((P F).commShiftIso k).app K
  let b := (DD.commShiftIso k).app ((P F).obj K)
  let c := (CD.commShiftIso k).app K
  let d := ((R F).commShiftIso k).app (CD.obj K)
  let e := (DD : _ ⥤ _).mapIso a
  let e' := (R F).mapIso c
  have h : e.hom ≫ b.hom ≫ (shiftFunctor _ k).map ((η F).app K) =
      (η F).app (K⟦k⟧) ≫ e'.hom ≫ d.hom := by
    simpa only [a, b, c, d, e, e', Iso.app_hom, Functor.mapIso_hom, Category.assoc,
      Functor.commShiftIso_comp_hom_app] using NatTrans.shift_app_comm (η F) k K
  apply (cancel_epi (e.hom ≫ b.hom)).mp
  change (e.hom ≫ b.hom) ≫ (shiftFunctor _ k).map ((η F).app K) ≫ d.inv ≫ e'.inv =
      (e.hom ≫ b.hom) ≫ b.inv ≫ e.inv ≫ (η F).app (K⟦k⟧)
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← Category.assoc b.hom ((shiftFunctor _ k).map ((η F).app K)), ← Category.assoc e.hom]
  simpa only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id] using
    congrArg (fun g => g ≫ d.inv ≫ e'.inv) h

variable (k : ℤ) {K L : CochainComplex.Plus C} {A B : CochainComplex.Plus D}
  (m : K⟦k⟧ ⟶ L) (u : A ⟶ (P F).obj K) (v : B ⟶ (P F).obj L) (n : A⟦k⟧ ⟶ B)

/-- The actual derived unit carries an equality of cochain maps to the
corresponding square for the shifted derived action. -/
theorem lift_shifted_square
    (h : (shiftFunctor _ k).map u ≫ ((P F).commShiftIso k).inv.app K ≫ (P F).map m = n ≫ v) :
    (shiftFunctor _ k).map (DD.map u ≫ (η F).app K) ≫
      ((R F).commShiftIso k).inv.app (CD.obj K) ≫
        (R F).map ((CD.commShiftIso k).inv.app K ≫ CD.map m) =
    (DD.commShiftIso k).inv.app A ≫ DD.map n ≫ DD.map v ≫ (η F).app L := by
  have hq : (shiftFunctor _ k).map (DD.map u) ≫ (DD.commShiftIso k).inv.app ((P F).obj K) =
      (DD.commShiftIso k).inv.app A ≫ DD.map ((shiftFunctor _ k).map u) :=
    (DD.commShiftIso k).inv.naturality u
  have hn : (η F).app (K⟦k⟧) ≫ (R F).map (CD.map m) =
      DD.map ((P F).map m) ≫ (η F).app L := ((η F).naturality m).symm
  calc
    _ = (shiftFunctor _ k).map (DD.map u) ≫
        ((shiftFunctor _ k).map ((η F).app K) ≫ ((R F).commShiftIso k).inv.app (CD.obj K) ≫
          (R F).map ((CD.commShiftIso k).inv.app K)) ≫ (R F).map (CD.map m) := by
      simp only [Functor.map_comp, Category.assoc]
    _ = (((shiftFunctor _ k).map (DD.map u)) ≫ (DD.commShiftIso k).inv.app ((P F).obj K)) ≫
        DD.map (((P F).commShiftIso k).inv.app K) ≫
          ((η F).app (K⟦k⟧) ≫ (R F).map (CD.map m)) := by
      rw [shiftedUnit F k K]
      simp only [Category.assoc]
    _ = _ := by
      rw [hq, hn]
      simpa only [Category.assoc, Functor.map_comp] using congrArg
        (fun t => (DD.commShiftIso k).inv.app A ≫ DD.map t ≫ (η F).app L) h

#print axioms lift_shifted_square

end

end MumfordUpstream.DerivedShiftedSectionSquare
