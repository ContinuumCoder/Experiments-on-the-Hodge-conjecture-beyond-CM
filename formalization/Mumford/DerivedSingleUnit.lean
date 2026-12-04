import Mumford.DeligneIntersectionBoundary
import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology

/-! # Canonical lowest-degree sections of a single complex -/

namespace Mumford.DerivedSingleUnit

open CategoryTheory CategoryTheory.Limits HomologicalComplex

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

variable {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]

private abbrev single {A : Type*} [Category A] [Abelian A] (M : A) (n : ℤ) : CochainComplex.Plus A :=
  ⟨(CochainComplex.singleFunctor A n).obj M, ⟨n, inferInstance⟩⟩

omit [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C] in
private theorem lowestHomologyMap_isIso {K L : CochainComplex C ℤ} (f : K ⟶ L) (n : ℤ)
    [K.IsStrictlyGE n] [L.IsStrictlyGE n] [IsIso (homologyMap f n)] :
    IsIso (homologyMap ((F.mapHomologicalComplex (.up ℤ)).map f) n) := by
  have ha : (K.sc n).f = 0 := by
    apply (K.isZero_of_isStrictlyGE n ((ComplexShape.up ℤ).prev n) (by simp)).eq_of_src
  have hb : (L.sc n).f = 0 := by
    apply (L.isZero_of_isStrictlyGE n ((ComplexShape.up ℤ).prev n) (by simp)).eq_of_src
  let := F.preservesLeftHomology_of_zero_f (K.sc n) ha
  let := F.preservesLeftHomology_of_zero_f (L.sc n) hb
  have h := ShortComplex.mapHomologyIso_hom_naturality ((shortComplexFunctor C (.up ℤ) n).map f) F
  change homologyMap ((F.mapHomologicalComplex (.up ℤ)).map f) n ≫ ((L.sc n).mapHomologyIso F).hom =
    ((K.sc n).mapHomologyIso F).hom ≫ F.map (homologyMap f n) at h
  exact IsIso.of_isIso_fac_right h

private theorem lowestDerivedUnit_isIso (K : CochainComplex.Plus C) (n : ℤ) [K.obj.IsStrictlyGE n] :
    IsIso ((DerivedCategory.Plus.homologyFunctor D n).map (F.rightDerivedFunctorPlusUnit.app K)) := by
  obtain ⟨I, hI, f, hf⟩ := CochainComplex.Plus.exists_quasiIso_injective K n
  let L := (InjectiveObject.ι C).mapCochainComplexPlus.obj I
  let Q := DerivedCategory.Plus.Q (C := C)
  let P := DerivedCategory.Plus.Q (C := D)
  let H := DerivedCategory.Plus.homologyFunctor D n
  let R := F.rightDerivedFunctorPlus
  let G := F.mapCochainComplexPlus
  have hl : L.obj.IsStrictlyGE n := by
    change CochainComplex.IsStrictlyGE (((InjectiveObject.ι C).mapHomologicalComplex (.up ℤ)).obj I.obj) n
    rw [CochainComplex.isStrictlyGE_mapHomologicalComplex_obj_iff _ (InjectiveObject.ι C)]
    exact hI
  have hfq : IsIso (Q.map f) := Localization.inverts Q (CochainComplex.Plus.quasiIso C) f hf
  have hfa : QuasiIso f.hom := hf
  let : IsIso (homologyMap f.hom n) := (quasiIsoAt_iff_isIso_homologyMap f.hom n).mp (hfa.quasiIsoAt n)
  have hg : IsIso (homologyMap (G.map f).hom n) := lowestHomologyMap_isIso F f.hom n
  let e := DerivedCategory.homologyFunctorFactors D n
  have hn : H.map (P.map (G.map f)) ≫ (e.app (G.obj L).obj).hom =
      (e.app (G.obj K).obj).hom ≫ homologyMap (G.map f).hom n := e.hom.naturality (G.map f).hom
  let : IsIso (H.map (P.map (G.map f))) := IsIso.of_isIso_fac_right hn
  let : IsIso (R.map (Q.map f)) := R.map_isIso _
  let : IsIso (F.rightDerivedFunctorPlusUnit.app L) := inferInstanceAs
    (IsIso (F.rightDerivedFunctorPlusUnit.app ((InjectiveObject.ι C).mapCochainComplexPlus.obj I)))
  have hs := congrArg H.map (F.rightDerivedFunctorPlusUnit.naturality f)
  rw [H.map_comp, H.map_comp] at hs
  change H.map (P.map (G.map f)) ≫ H.map (F.rightDerivedFunctorPlusUnit.app L) =
    H.map (F.rightDerivedFunctorPlusUnit.app K) ≫ H.map (R.map (Q.map f)) at hs
  exact IsIso.of_isIso_fac_right hs.symm

def mapSingleIso (A : C) (n : ℤ) :
    F.mapCochainComplexPlus.obj (single A n) ≅ single (F.obj A) n :=
  (CochainComplex.Plus.fullyFaithfulι D).preimageIso
    ((HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) n).app A)

/-- The degree of a single complex has a canonical comparison with
ordinary sections, given by its actual derived functor unit. -/
def singleLowestSectionsIso (A : C) (n : ℤ) :
    F.obj A ≅ (DerivedCategory.Plus.homologyFunctor D n).obj
      (F.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.Q (C := C)).obj (single A n))) := by
  let H := DerivedCategory.Plus.homologyFunctor D n
  let Q := DerivedCategory.Plus.Q (C := D)
  let b := H.mapIso (Q.mapIso (mapSingleIso F A n)) ≪≫
    (DerivedCategory.singleFunctorCompHomologyFunctorIso D n).app (F.obj A)
  letI := lowestDerivedUnit_isIso F (single A n) n
  exact b.symm ≪≫ asIso (H.map (F.rightDerivedFunctorPlusUnit.app (single A n)))

theorem singleLowestSectionsIso_hom (A : C) (n : ℤ) :
    (singleLowestSectionsIso F A n).hom =
      ((DerivedCategory.singleFunctorCompHomologyFunctorIso D n).app (F.obj A)).inv ≫
      (DerivedCategory.Plus.homologyFunctor D n).map
        ((DerivedCategory.Plus.Q (C := D)).map (mapSingleIso F A n).inv) ≫
      (DerivedCategory.Plus.homologyFunctor D n).map (F.rightDerivedFunctorPlusUnit.app (single A n)) := by
  unfold singleLowestSectionsIso
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Functor.mapIso_inv, asIso_hom, Category.assoc]

/-- The canonical section edge is compatible with extending a closed
single-degree cochain into any bounded-below complex. -/
theorem singleLowestSectionsIso_comp_map (A : C) (n : ℤ) {K : CochainComplex.Plus C}
    (f : single A n ⟶ K) :
    (singleLowestSectionsIso F A n).hom ≫ (DerivedCategory.Plus.homologyFunctor D n).map
      (F.rightDerivedFunctorPlus.map ((DerivedCategory.Plus.Q (C := C)).map f)) =
      ((DerivedCategory.singleFunctorCompHomologyFunctorIso D n).app (F.obj A)).inv ≫
        (DerivedCategory.Plus.homologyFunctor D n).map
          ((DerivedCategory.Plus.Q (C := D)).map ((mapSingleIso F A n).inv ≫ F.mapCochainComplexPlus.map f)) ≫
        (DerivedCategory.Plus.homologyFunctor D n).map (F.rightDerivedFunctorPlusUnit.app K) := by
  let H := DerivedCategory.Plus.homologyFunctor D n
  let Q := DerivedCategory.Plus.Q (C := D)
  have h := congrArg H.map (F.rightDerivedFunctorPlusUnit.naturality f)
  rw [H.map_comp, H.map_comp] at h
  change H.map (Q.map (F.mapCochainComplexPlus.map f)) ≫ H.map (F.rightDerivedFunctorPlusUnit.app K) =
    H.map (F.rightDerivedFunctorPlusUnit.app (single A n)) ≫
      H.map (F.rightDerivedFunctorPlus.map ((DerivedCategory.Plus.Q (C := C)).map f)) at h
  rw [singleLowestSectionsIso_hom, Q.map_comp, H.map_comp]
  simp only [Category.assoc]
  rw [h]

#print axioms singleLowestSectionsIso
#print axioms singleLowestSectionsIso_hom
#print axioms singleLowestSectionsIso_comp_map

end

end Mumford.DerivedSingleUnit
