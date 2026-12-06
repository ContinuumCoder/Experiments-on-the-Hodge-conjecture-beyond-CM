import OAI.AlgebraicGeometry.Comparison.Betti.TotalComplexFunctor
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.CategoryTheory.Linear.Yoneda

/-! An additive comparison of first-quadrant double complexes carries a
total primitive to a primitive in the global sections of the total complex. -/

namespace Mumford.CochainTotalGlobalPrimitive

open CategoryTheory Limits HomologicalComplex₂
open OAI.AlgebraicGeometry.Comparison.Betti

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private abbrev up := ComplexShape.up ℕ

variable {C : Type*} [Category* C] [Preadditive C] [HasCoproducts.{0} C]
variable {R : Type} [Ring R] (F : C ⥤ ModuleCat.{0} R) [F.Additive]
variable (M : HomologicalComplex₂ (ModuleCat.{0} R) up up)
  (N : HomologicalComplex₂ C up up)
  (u : M ⟶ TotalComplexFunctor.mapBicomplex F N)

def comparison :
    M.total up ⟶ (F.mapHomologicalComplex up).obj (N.total up) :=
  total.map u up ≫ TotalComplexFunctor.totalComparison F N

theorem comparison_ι (p q n : ℕ) (h : p + q = n) :
    M.ιTotal up p q n h ≫ (comparison F M N u).f n =
      (u.f p).f q ≫ F.map (N.ιTotal up p q n h) := by
  unfold comparison
  rw [HomologicalComplex.comp_f, ← Category.assoc, ιTotal_map, Category.assoc]
  erw [TotalComplexFunctor.ι_totalComparisonComponent]

theorem map_primitive (p q n : ℕ) (h : p+q = n+1)
    (a : (M.X p).X q) (b : (M.total up).X n)
    (hb : (M.total up).d n (n+1) b = M.ιTotal up p q (n+1) h a) :
    ∃ z : F.obj ((N.total up).X n),
      F.map (N.ιTotal up p q (n+1) h) ((u.f p).f q a) =
        F.map ((N.total up).d n (n+1)) z := by
  refine ⟨(comparison F M N u).f n b,?_⟩
  have hd := ConcreteCategory.congr_hom ((comparison F M N u).comm n (n+1)) b
  have he := ConcreteCategory.congr_hom (comparison_ι F M N u p q (n+1) h) a
  simp only [ConcreteCategory.comp_apply, Functor.mapHomologicalComplex_obj_d] at hd he
  rw [hb] at hd
  exact he.symm.trans hd.symm

#print axioms map_primitive

section Coyoneda

open Opposite

theorem map_primitive_coyoneda {V : Type*} [Category.{0} V] [Preadditive V]
    [HasCoproducts.{0} V] {k : Type} [Ring k] [Linear k V] (S : V)
    (K : HomologicalComplex₂ (ModuleCat.{0} k) up up)
    (L : HomologicalComplex₂ V up up)
    (v : K ⟶ TotalComplexFunctor.mapBicomplex ((linearCoyoneda k V).obj (op S)) L)
    (p q n : ℕ) (h : p+q = n+1)
    (a : (K.X p).X q) (b : (K.total up).X n)
    (hb : (K.total up).d n (n+1) b = K.ιTotal up p q (n+1) h a) :
    ∃ z : S ⟶ (L.total up).X n,
      (v.f p).f q a ≫ L.ιTotal up p q (n+1) h = z ≫ (L.total up).d n (n+1) :=
  map_primitive ((linearCoyoneda k V).obj (op S)) K L v p q n h a b hb

#print axioms map_primitive_coyoneda

end Coyoneda

end
end Mumford.CochainTotalGlobalPrimitive
