import Mathlib.Algebra.Homology.Embedding.Extend
import Mathlib.CategoryTheory.Abelian.Injective.Resolution

/-! Naturality of an injective resolution's augmentation after passing
from natural to integer cochain degrees. -/

namespace MumfordUpstream.IntegerResolutionAugmentation

open CategoryTheory HomologicalComplex

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {D : Type*} [Category* D] [Abelian D]

private abbrev e := ComplexShape.embeddingUpNat
private abbrev singleN := HomologicalComplex.single D (.up ℕ) 0
private abbrev singleZ := HomologicalComplex.single D (.up ℤ) 0

theorem extend_single_inv_natural {A B : D} (u : A ⟶ B) :
    singleZ.map u ≫ (extendSingleIso e B 0 0 rfl).inv =
      (extendSingleIso e A 0 0 rfl).inv ≫ extendMap (singleN.map u) e := by
  apply HomologicalComplex.Hom.ext
  funext i
  by_cases hi : i = 0
  · subst i
    simp only [comp_f, extendSingleIso_inv_f, extendMap_f _ _ (show e.f 0 = 0 from rfl),
      single_map_f_self, Category.assoc, Iso.inv_hom_id_assoc]
  · exact (isZero_single_obj_X (.up ℤ) 0 A i hi).eq_of_src _ _

/-- The usual augmentation in degree zero, expressed on the actual
integer-indexed complex of injective objects. -/
def intAugmentation {A : D} (I : InjectiveResolution A) :
    singleZ.obj A ⟶ I.cocomplex.extend e :=
  (extendSingleIso e A 0 0 rfl).inv ≫ extendMap I.ι e

theorem intAugmentation_natural {A B : D} (I : InjectiveResolution A) (J : InjectiveResolution B) (u : A ⟶ B) :
    intAugmentation I ≫ extendMap (InjectiveResolution.desc u J I) e =
      singleZ.map u ≫ intAugmentation J := by
  simp only [intAugmentation, Category.assoc, ← extendMap_comp, InjectiveResolution.desc_commutes]
  rw [extendMap_comp, ← Category.assoc, ← extend_single_inv_natural, Category.assoc]

#print axioms intAugmentation_natural

end
end MumfordUpstream.IntegerResolutionAugmentation
