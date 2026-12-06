import MumfordUpstream.HypercohomologyPushforwardFactorization
import MumfordUpstream.DerivedCompositeShift
import MumfordUpstream.DerivedShiftedSectionSquare

/-! The cohomological degree shift on a bounded-below complex,
compatible with the canonical maps to derived sections. -/

namespace MumfordUpstream.HypercohomologyCochainShift

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits HomologicalComplex
open Mumford.DeligneIntersectionComplex
open MumfordUpstream.LastTermHypercohomologyPushforward
open MumfordUpstream.DerivedPushforwardCoefficient
open MumfordUpstream.DerivedCompositeShift

noncomputable section
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2800000
set_option maxRecDepth 11000

variable {C D V : Type*} [Category C] [Category D] [Category V]
  [Abelian C] [Abelian D] [Abelian V]
  [HasDerivedCategory C] [HasDerivedCategory D] [HasDerivedCategory V]
  [EnoughInjectives C] [EnoughInjectives D]

local instance (priority := 2000) derivedShift {A B : Type*} [Category A] [Category B]
    [Abelian A] [Abelian B] [HasDerivedCategory A] [HasDerivedCategory B] [EnoughInjectives A]
    (F : A ⥤ B) [F.Additive] : F.rightDerivedFunctorPlus.CommShift ℤ :=
  standardRightDerivedCommShift F

private abbrev Q (A : Type*) [Category A] [Abelian A] [HasDerivedCategory A] :=
  DerivedCategory.Plus.Q (C := A)
private abbrev H (n : ℤ) := DerivedCategory.Plus.homologyFunctor V n
private abbrev HF (F : C ⥤ V) [F.Additive] (n : ℤ) := Q C ⋙ F.rightDerivedFunctorPlus ⋙ H n

def hypercohomologyCochainShiftIso (F : C ⥤ V) [F.Additive]
    (k n m : ℤ) (h : k + n = m) :
    shiftFunctor (CochainComplex.Plus C) k ⋙ HF F n ≅ HF F m := by
  let R := Q C ⋙ F.rightDerivedFunctorPlus
  exact (Functor.associator _ _ _).symm ≪≫
    isoWhiskerRight (R.commShiftIso k) (H n) ≪≫
    Functor.associator _ _ _ ≪≫
    isoWhiskerLeft R ((H 0).shiftIso k n m h)

theorem hypercohomologyCochainShiftIso_hom_app (F : C ⥤ V) [F.Additive]
    (k n m : ℤ) (h : k+n=m) (K : CochainComplex.Plus C) :
    (hypercohomologyCochainShiftIso F k n m h).hom.app K =
      (H n).map (F.rightDerivedFunctorPlus.map (((Q C).commShiftIso k).hom.app K)) ≫
        (H n).map ((F.rightDerivedFunctorPlus.commShiftIso k).hom.app ((Q C).obj K)) ≫
        ((H 0).shiftIso k n m h).hom.app (F.rightDerivedFunctorPlus.obj ((Q C).obj K)) := by
  simp only [hypercohomologyCochainShiftIso,Iso.trans_hom,Iso.symm_hom,NatTrans.comp_app,
    Functor.isoWhiskerRight_hom,Functor.isoWhiskerLeft_hom,Functor.whiskerRight_app,Functor.whiskerLeft_app,
    Functor.associator_hom_app,Functor.associator_inv_app,
    Functor.commShiftIso_comp_hom_app,Functor.map_comp,Category.assoc,Category.id_comp]
  rfl

private theorem hypercohomologyCochainShiftIso_hom_app_comp (F : C ⥤ V) [F.Additive]
    (k n m : ℤ) (h : k+n=m) (K : CochainComplex.Plus C) :
    (hypercohomologyCochainShiftIso F k n m h).hom.app K =
      (H n).map (((Q C ⋙ F.rightDerivedFunctorPlus).commShiftIso k).hom.app K) ≫
        ((H 0).shiftIso k n m h).hom.app (F.rightDerivedFunctorPlus.obj ((Q C).obj K)) := by
  rw [hypercohomologyCochainShiftIso_hom_app,Functor.commShiftIso_comp_hom_app,
    (H (V := V) n).map_comp,Category.assoc]

variable (P : D ⥤ C) (F : C ⥤ V) (G : D ⥤ V)
  [P.Additive] [F.Additive] [G.Additive] [P.PreservesInjectiveObjects]
  (e : P ⋙ F ≅ G)

/-- Ordinary maps into the shifted termwise direct image use the
canonical commutation of that functor with shifts. -/
def cochainMapShiftIntoPushforward (k : ℤ) {K : CochainComplex.Plus C}
    {L : CochainComplex.Plus D} (v : K ⟶ P.mapCochainComplexPlus.obj L) :
    K⟦k⟧ ⟶ P.mapCochainComplexPlus.obj (L⟦k⟧) :=
  v⟦k⟧' ≫ ((P.mapCochainComplexPlus).commShiftIso k).inv.app L

private theorem derivedSectionsMapShift (k : ℤ) {K : CochainComplex.Plus C}
    {L : CochainComplex.Plus D} (v : K ⟶ P.mapCochainComplexPlus.obj L) :
    (F.rightDerivedFunctorPlus.map
      ((Q C).map (cochainMapShiftIntoPushforward P k v) ≫ P.rightDerivedFunctorPlusUnit.app (L⟦k⟧)) ≫
      (derivedPushSectionsIso P F G e).hom.app ((Q D).obj (L⟦k⟧))) ≫
      ((Q D ⋙ G.rightDerivedFunctorPlus).commShiftIso k).hom.app L =
    ((Q C ⋙ F.rightDerivedFunctorPlus).commShiftIso k).hom.app K ≫
      (F.rightDerivedFunctorPlus.map ((Q C).map v ≫ P.rightDerivedFunctorPlusUnit.app L) ≫
        (derivedPushSectionsIso P F G e).hom.app ((Q D).obj L))⟦k⟧' := by
  let P' := P.mapCochainComplexPlus
  let RP := P.rightDerivedFunctorPlus
  let RF := F.rightDerivedFunctorPlus
  let RG := G.rightDerivedFunctorPlus
  let θ := (derivedPushSectionsIso P F G e).hom
  let η := P.rightDerivedFunctorPlusUnit
  let S := shiftFunctor (DerivedCategory.Plus V) k
  let z := cochainMapShiftIntoPushforward P k v
  let t := (Q C).map v ≫ η.app L
  let t' := (Q C).map z ≫ η.app (L⟦k⟧)
  let δ := (((Q C).commShiftIso k).app K)
  let ε := (((Q D).commShiftIso k).app L)
  let a := (RP.commShiftIso k).hom.app ((Q D).obj L)
  let b := (RF.commShiftIso k).hom.app ((Q C).obj K)
  let c := (RG.commShiftIso k).hom.app ((Q D).obj L)
  letI : NatTrans.CommShift θ ℤ := rightDerivedCompositeComparison_commShift P F G e
  have hη := NatTrans.shift_app_comm η k L
  simp only [Functor.commShiftIso_comp_hom_app,Category.assoc] at hη
  change (Q C).map (((P').commShiftIso k).hom.app L) ≫
      ((Q C).commShiftIso k).hom.app (P'.obj L) ≫ (η.app L)⟦k⟧' =
    η.app (L⟦k⟧) ≫ RP.map ε.hom ≫ a at hη
  have hθ := NatTrans.shift_app_comm θ k ((Q D).obj L)
  simp only [Functor.commShiftIso_comp_hom_app,Category.assoc] at hθ
  change RF.map a ≫ (RF.commShiftIso k).hom.app (RP.obj ((Q D).obj L)) ≫
      S.map (θ.app ((Q D).obj L)) = θ.app (((Q D).obj L)⟦k⟧) ≫ c at hθ
  have hζ := θ.naturality ε.hom
  change RF.map (RP.map ε.hom) ≫ θ.app (((Q D).obj L)⟦k⟧) =
      θ.app ((Q D).obj (L⟦k⟧)) ≫ RG.map ε.hom at hζ
  have hδ := ((Q C).commShiftIso k).hom.naturality v
  change (Q C).map (v⟦k⟧') ≫ ((Q C).commShiftIso k).hom.app (P'.obj L) =
      δ.hom ≫ ((Q C).map v)⟦k⟧' at hδ
  have hU : t' ≫ RP.map ε.hom ≫ a = δ.hom ≫ t⟦k⟧' := by
    change ((Q C).map (v⟦k⟧' ≫ ((P').commShiftIso k).inv.app L) ≫ η.app (L⟦k⟧)) ≫
      RP.map ε.hom ≫ a = δ.hom ≫ ((Q C).map v ≫ η.app L)⟦k⟧'
    simp only [Functor.map_comp,Category.assoc,← hη]
    rw [← (Q C).map_comp_assoc (((P').commShiftIso k).inv.app L),
      ((P').commShiftIso k).inv_hom_id_app,(Q C).map_id,Category.id_comp,reassoc_of% hδ]
  have hΓ := (RF.commShiftIso k).hom.naturality t
  change RF.map (t⟦k⟧') ≫ (RF.commShiftIso k).hom.app (RP.obj ((Q D).obj L)) =
    b ≫ S.map (RF.map t) at hΓ
  simp only [Functor.commShiftIso_comp_hom_app]
  change (RF.map t' ≫ θ.app ((Q D).obj (L⟦k⟧))) ≫ RG.map ε.hom ≫ c =
    (RF.map δ.hom ≫ b) ≫ S.map (RF.map t ≫ θ.app ((Q D).obj L))
  simp only [Functor.map_comp,Category.assoc]
  rw [← reassoc_of% hζ,← hθ,← RF.map_comp_assoc, ← RF.map_comp_assoc,Category.assoc t',hU,
    RF.map_comp,Category.assoc,reassoc_of% hΓ]

/-- Shifting a map into an actual direct image removes precisely the
same cohomological degree as shifting the source and target complexes. -/
theorem hypercohomologyAlongPushforward_shift (k n m : ℤ) (h : k+n=m)
    {K : CochainComplex.Plus C} {L : CochainComplex.Plus D}
    (v : K ⟶ P.mapCochainComplexPlus.obj L) :
    hypercohomologyAlongPushforward P F G e n (cochainMapShiftIntoPushforward P k v) ≫
      (hypercohomologyCochainShiftIso G k n m h).hom.app L =
    (hypercohomologyCochainShiftIso F k n m h).hom.app K ≫
      hypercohomologyAlongPushforward P F G e m v := by
  let d := F.rightDerivedFunctorPlus.map ((Q C).map v ≫ P.rightDerivedFunctorPlusUnit.app L) ≫
    (derivedPushSectionsIso P F G e).hom.app ((Q D).obj L)
  let s := (H (V := V) 0).shiftIso k n m h
  let κF := ((Q C ⋙ F.rightDerivedFunctorPlus).commShiftIso k).hom.app K
  let κG := ((Q D ⋙ G.rightDerivedFunctorPlus).commShiftIso k).hom.app L
  let d' := F.rightDerivedFunctorPlus.map
    ((Q C).map (cochainMapShiftIntoPushforward P k v) ≫
      P.rightDerivedFunctorPlusUnit.app (L⟦k⟧)) ≫
    (derivedPushSectionsIso P F G e).hom.app ((Q D).obj (L⟦k⟧))
  have hd := s.hom.naturality d
  change (H n).map (d⟦k⟧') ≫ s.hom.app _ = s.hom.app _ ≫ (H m).map d at hd
  rw [hypercohomologyCochainShiftIso_hom_app_comp G k n m h L,
    hypercohomologyCochainShiftIso_hom_app_comp F k n m h K]
  change (H n).map d' ≫ ((H n).map κG ≫ s.hom.app _) =
    ((H n).map κF ≫ s.hom.app _) ≫ (H m).map d
  rw [← (H n).map_comp_assoc, derivedSectionsMapShift P F G e k v,
    (H n).map_comp,Category.assoc]
  change (H n).map κF ≫ ((H n).map (d⟦k⟧') ≫ s.hom.app _) =
    ((H n).map κF ≫ s.hom.app _) ≫ (H m).map d
  exact (congrArg ((H n).map κF ≫ ·) hd).trans (Category.assoc _ _ _).symm

#print axioms hypercohomologyCochainShiftIso_hom_app
#print axioms hypercohomologyAlongPushforward_shift

end
end MumfordUpstream.HypercohomologyCochainShift
