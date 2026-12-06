import OAI.Algebra.Homology.MappingCoconeShortExact
import Mathlib.Algebra.Homology.HomotopyCategory.Shift

/-! An additive functor preserves the positive supported lift into a
restriction cone before taking any cohomology. -/

namespace MumfordUpstream.RelativeOpenDeRhamCone

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open CategoryTheory.Preadditive
open CochainComplex CochainComplex.mappingCone
open OAI.Algebra.Homology.MappingCoconeShortExact.CochainComplex.mappingCocone

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2100000

variable {A B : Type*} [Category A] [Abelian A] [Category B] [Abelian B]

theorem shiftedLiftShortComplex_component
    (S : ShortComplex (CochainComplex A ℤ)) (n : ℤ) :
    (shiftedLiftShortComplex S).f n =
      (S.X₁.shiftFunctorObjXIso 1 n (n + 1) rfl).hom ≫
        S.f.f (n + 1) ≫ (inl S.g).v (n + 1) n (by omega) := by
  simp [shiftedLiftShortComplex, rotateHomotopyEquiv, CochainComplex.mappingCone.map,
    lift_desc_f _ _ _ _ _ _ _ _ _ rfl, HomComplex.Cochain.leftShift, shiftFunctorObjXIso]

/-- Each time sections are taken on a supported short exact sequence,
the ordinary positive normalization of its cone lift is retained. -/
theorem shiftedLiftShortComplex_map_additive (F : A ⥤ B) [F.Additive]
    (S : ShortComplex (CochainComplex A ℤ)) :
    let M := F.mapHomologicalComplex (.up ℤ)
    M.map (shiftedLiftShortComplex S) ≫ (mapHomologicalComplexIso S.g F).hom =
      (M.commShiftIso (1 : ℤ)).hom.app S.X₁ ≫ shiftedLiftShortComplex (S.map M) := by
  intro M
  apply HomologicalComplex.Hom.ext
  funext n
  dsimp only [M]
  simp only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f,
    Functor.mapHomologicalComplex_commShiftIso_hom_app_f,Category.id_comp,
    shiftedLiftShortComplex_component]
  dsimp [mapHomologicalComplexIso]
  simp only [mapHomologicalComplexXIso_eq S.g F n (n + 1) rfl, mappingCone.ext_to_iff _ _ _ rfl,
    Functor.mapHomologicalComplex_obj_X, mapHomologicalComplexXIso'_hom, comp_add, add_comp,
    Category.assoc, inl_v_fst_v, inl_v_snd_v, inr_f_fst_v, inr_f_snd_v, zero_add, add_zero,
    comp_zero, zero_comp, Category.comp_id, ← F.map_comp, F.map_zero, F.map_id,
    Functor.mapHomologicalComplex_map_f, ShortComplex.map_f, ShortComplex.map_g]
  simp [shiftFunctorObjXIso]

#print axioms shiftedLiftShortComplex_map_additive

end
end MumfordUpstream.RelativeOpenDeRhamCone
