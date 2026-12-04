import Mumford.TwoTermHypercohomology
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexSingle

/-! # A two-term pole complex inside a longer de Rham complex -/

namespace Mumford.TwoTermHypercohomology

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CochainComplex HomComplex

noncomputable section

variable {C : Type*} [Category C] [Abelian C]

/-- An inclusion of two adjacent terms extends to a map from the two-term
complex once the top term maps to closed sections. -/
def toCochainComplex {A B : C} (f : A ⟶ B) (n : ℤ) (K : CochainComplex C ℤ)
    (a : A ⟶ K.X (n - 1)) (b : B ⟶ K.X n)
    (comm : a ≫ K.d (n - 1) n = f ≫ b) (closed : b ≫ K.d n (n + 1) = 0) : (twoTerm f n).obj ⟶ K := by
  let α := Cochain.fromSingleMk (p := n) (n := -1) a (by omega)
  let γ := Cocycle.fromSingleMk (p := n) (n := 0) b (by omega) (n + 1) rfl closed
  change CochainComplex.mappingCone ((CochainComplex.singleFunctor C n).map f) ⟶ K
  refine CochainComplex.mappingCone.desc _ α γ.homOf ?_
  change δ (-1) 0 (Cochain.fromSingleMk (p := n) (n := -1) a (by omega)) = _
  rw [Cochain.δ_fromSingleMk _ _ 0 n (by omega), comm, Cochain.fromSingleMk_precomp, Cochain.ofHom_comp]
  simp [γ]

/-- The last component of the realization is the original map of the
last term, under the canonical single-term identification. -/
theorem lastTermInclusion_toCochainComplex_f {A B : C} (f : A ⟶ B) (n : ℤ) (K : CochainComplex C ℤ)
    (a : A ⟶ K.X (n - 1)) (b : B ⟶ K.X n)
    (comm : a ≫ K.d (n - 1) n = f ≫ b) (closed : b ≫ K.d n (n + 1) = 0) :
    ((lastTermInclusion f n).hom ≫ toCochainComplex f n K a b comm closed).f n =
      (HomologicalComplex.singleObjXSelf (.up ℤ) n B).hom ≫ b := by
  unfold lastTermInclusion toCochainComplex
  change (CochainComplex.mappingCone.inr _ ≫ CochainComplex.mappingCone.desc _ _ _ _).f n = _
  rw [CochainComplex.mappingCone.inr_desc]
  exact Cochain.fromSingleMk_v b (add_zero n)

#print axioms toCochainComplex
#print axioms lastTermInclusion_toCochainComplex_f

end

end Mumford.TwoTermHypercohomology
