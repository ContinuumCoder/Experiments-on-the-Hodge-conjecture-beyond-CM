import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Properties

/-! An open graph which is already proper over a target open exhausts
the restriction of its integral closure over that open. -/

namespace Mumford.Betti

open AlgebraicGeometry CategoryTheory TopologicalSpace

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

private theorem isIso_of_proper_openImmersion {S T : Scheme} [Nonempty S]
    [IsIntegral T] (j : S ⟶ T) [IsOpenImmersion j] [IsProper j] : IsIso j := by
  have hClosed : IsClosed (Set.range j) := by
    rw [← Set.image_univ]
    exact j.isClosedMap _ isClosed_univ
  have hClopen : IsClopen (Set.range j) := ⟨hClosed, j.isOpenEmbedding.isOpen_range⟩
  have hRange : Set.range j = Set.range (𝟙 T : T ⟶ T) := by
    rw [hClopen.eq_univ (Set.range_nonempty j)]
    exact (Set.range_eq_univ.mpr Function.surjective_id).symm
  let e := IsOpenImmersion.isoOfRangeEq j (𝟙 T) hRange
  have he : e.hom = j :=
    (Category.comp_id _).symm.trans (IsOpenImmersion.isoOfRangeEq_hom_fac j (𝟙 T) hRange)
  rw [← he]
  infer_instance

/-- An open immersion over a target open, proper as a map to that
open, identifies its source with the full inverse image of the open
in the integral ambient scheme. -/
theorem exists_proper_openGraph_restrictionIso {S T X : Scheme} [Nonempty S] [IsIntegral T]
    (j : S ⟶ T) [IsOpenImmersion j] (f : T ⟶ X) [IsSeparated f]
    (U : X.Opens) (g : S ⟶ U) [IsProper g] (h : j ≫ f = g ≫ U.ι) :
    ∃ e : S ≅ (f ⁻¹ᵁ U), e.hom ≫ (f ⁻¹ᵁ U).ι = j ∧ e.hom ≫ (f ∣_ U) = g := by
  let V := f ⁻¹ᵁ U
  have hRange : Set.range j ⊆ Set.range V.ι := by
    rintro _ ⟨s, rfl⟩
    refine ⟨⟨j s, ?_⟩, rfl⟩
    change f (j s) ∈ U
    rw [← Scheme.Hom.comp_apply, h, Scheme.Hom.comp_apply]
    exact (g s).property
  let l := IsOpenImmersion.lift V.ι j hRange
  have hl : l ≫ V.ι = j := IsOpenImmersion.lift_fac _ _ _
  let : IsOpenImmersion (l ≫ V.ι) := by rw [hl]; infer_instance
  let : IsOpenImmersion l := IsOpenImmersion.of_comp l V.ι
  have hf : l ≫ (f ∣_ U) = g := by
    rw [← cancel_mono U.ι, Category.assoc, morphismRestrict_ι, ← Category.assoc, hl, h]
  let : IsProper (l ≫ (f ∣_ U)) := by rw [hf]; infer_instance
  let : IsProper l := IsProper.of_comp l (f ∣_ U)
  let : Nonempty V := ⟨l (Classical.choice ‹Nonempty S›)⟩
  let : IsIntegral V := isIntegral_of_isOpenImmersion V.ι
  let : IsIso l := isIso_of_proper_openImmersion l
  exact ⟨asIso l, hl, hf⟩

#print axioms exists_proper_openGraph_restrictionIso

end
end Mumford.Betti
