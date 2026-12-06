import Mathlib.Algebra.Homology.DerivedCategory.Plus
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence

/-! The residue arrow is surjective on the indicated cohomology sheaf
when the first object has no cohomology in the next degree. -/

namespace MumfordUpstream.LogarithmicMeridian

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {A : Type*} [Category A] [Abelian A] [HasDerivedCategory A]

theorem triangle_homology_mor₂_epi_of_isLE (T : Triangle (DerivedCategory.Plus A))
    (hT : T ∈ distTriang _) (n : ℤ) (h₁ : T.obj₁.IsLE n) :
    Epi ((DerivedCategory.Plus.homologyFunctor A n).map T.mor₂) := by
  let I := DerivedCategory.Plus.ι (C := A)
  let T₀ := I.mapTriangle.obj T
  have hT₀ : T₀ ∈ distTriang _ := (I.map_distinguished_iff T).mpr hT
  have hLE : (I.obj T.obj₁).IsLE n := (T.obj₁.isLE_ι_obj_iff n).mpr h₁
  have hz : IsZero ((DerivedCategory.homologyFunctor A (n + 1)).obj T₀.obj₁) :=
    (DerivedCategory.isLE_iff _ _).mp hLE _ (by omega)
  change Epi ((DerivedCategory.homologyFunctor A n).map T₀.mor₂)
  exact (DerivedCategory.HomologySequence.epi_homologyMap_mor₂_iff T₀ hT₀ n (n+1) rfl).mpr
    (hz.eq_of_tgt _ _)

theorem triangle_homology_mor₂_mono_of_isLE (T : Triangle (DerivedCategory.Plus A))
    (hT : T ∈ distTriang _) (n : ℤ) (h₁ : T.obj₁.IsLE (n - 1)) :
    Mono ((DerivedCategory.Plus.homologyFunctor A n).map T.mor₂) := by
  let H := DerivedCategory.Plus.homologyFunctor A n
  letI : T.obj₁.IsLE (n - 1) := h₁
  have hz := DerivedCategory.Plus.isZero_homology_of_isLE T.obj₁ (n - 1) n (by omega)
  exact (H.map_distinguished_exact T hT).mono_g (hz.eq_of_src _ _)

#print axioms triangle_homology_mor₂_epi_of_isLE
#print axioms triangle_homology_mor₂_mono_of_isLE

end
end MumfordUpstream.LogarithmicMeridian
