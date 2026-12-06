import Mathlib.Algebra.Homology.DerivedCategory.Plus
import Mathlib.Algebra.Homology.DerivedCategory.ShortExact

/-! The long exact sequence of a bounded-below short exact sequence
detects surjectivity after any triangulated realization. -/

namespace MumfordUpstream.ShortExactHypercohomology

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {C D : Type*} [Category C] [Abelian C] [Category D] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D]

theorem epi_homology_of_shortExact_of_next_isZero
    (F : DerivedCategory.Plus C ⥤ DerivedCategory.Plus D) [F.CommShift ℤ] [F.IsTriangulated]
    {K B P : CochainComplex.Plus C} (i : K ⟶ B) (r : B ⟶ P) (w : i ≫ r = 0)
    (h : ((ShortComplex.mk i r w).map (CochainComplex.Plus.ι C)).ShortExact) (n : ℤ)
    (hz : IsZero ((DerivedCategory.Plus.homologyFunctor D (n+1)).obj
      (F.obj ((DerivedCategory.Plus.Q (C := C)).obj K)))) :
    Epi ((DerivedCategory.Plus.homologyFunctor D n).map
      (F.map ((DerivedCategory.Plus.Q (C := C)).map r))) := by
  let Q := DerivedCategory.Plus.Q (C := C)
  let J := DerivedCategory.Plus.ι (C := C)
  let U := DerivedCategory.triangleOfSES h
  let e := (J.commShiftIso (1 : ℤ)).app (Q.obj K)
  let β : J.obj (Q.obj P) ⟶ (J.obj (Q.obj K))⟦(1 : ℤ)⟧ := U.mor₃
  let δ : Q.obj P ⟶ (Q.obj K)⟦(1 : ℤ)⟧ := J.preimage (β ≫ e.inv)
  let T := Triangle.mk (Q.map i) (Q.map r) δ
  have hT : T ∈ distTriang _ := by
    change J.mapTriangle.obj T ∈ distTriang (DerivedCategory C)
    apply isomorphic_distinguished U (DerivedCategory.triangleOfSES_distinguished h)
    refine Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_
    · simp only [Iso.refl_hom,Category.comp_id,Category.id_comp]
      rfl
    · simp only [Iso.refl_hom,Category.comp_id,Category.id_comp]
      rfl
    · simp only [Iso.refl_hom,Category.id_comp]
      let S := shiftFunctor (DerivedCategory C) (1 : ℤ)
      change (J.map δ ≫ e.hom) ≫ S.map (𝟙 (J.obj (Q.obj K))) = β
      calc
        _ = J.map δ ≫ e.hom :=
          (congrArg (fun a => (J.map δ ≫ e.hom) ≫ a) (S.map_id _)).trans (Category.comp_id _)
        _ = (β ≫ e.inv) ≫ e.hom :=
          congrArg (fun a => a ≫ e.hom) (J.map_preimage (β ≫ e.inv))
        _ = β ≫ 𝟙 ((J ⋙ shiftFunctor (DerivedCategory C) (1 : ℤ)).obj (Q.obj K)) :=
          (Category.assoc _ _ _).trans (congrArg (fun a => β ≫ a) e.inv_hom_id)
        _ = β := Category.comp_id β
  let V := F.mapTriangle.obj T
  have hV : V ∈ distTriang _ := F.map_distinguished _ hT
  let H := DerivedCategory.Plus.homologyFunctor D 0
  exact (H.homologySequence_epi_shift_map_mor₂_iff V hV n (n+1) rfl).mpr (hz.eq_of_tgt _ _)

#print axioms epi_homology_of_shortExact_of_next_isZero

end
end MumfordUpstream.ShortExactHypercohomology
