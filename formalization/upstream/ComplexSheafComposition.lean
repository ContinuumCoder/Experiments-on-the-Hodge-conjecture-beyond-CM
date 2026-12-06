import MumfordUpstream.ClosedCechCoface

/-! A componentwise criterion for a commutative square of sheaves of
complex vector spaces. -/

namespace Mumford.ComplexSheafComposition

open CategoryTheory Opposite TopologicalSpace

theorem eq_of_apply {X : TopCat.{0}} {F G : TopCat.Sheaf (ModuleCat ℂ) X}
    (a b : F ⟶ G)
    (h : ∀ (U : (Opens X)ᵒᵖ) (x : F.obj.obj U),
      (a.hom.app U).hom x = (b.hom.app U).hom x) : a = b := by
  apply CategoryTheory.Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  exact h U

theorem comp_eq_of_apply {X : TopCat.{0}}
    {F G H K : TopCat.Sheaf (ModuleCat ℂ) X}
    (a : F ⟶ G) (b : G ⟶ K) (c : F ⟶ H) (d : H ⟶ K)
    (h : ∀ (U : (Opens X)ᵒᵖ) (x : F.obj.obj U),
      (b.hom.app U).hom ((a.hom.app U).hom x) =
        (d.hom.app U).hom ((c.hom.app U).hom x)) :
    a ≫ b = c ≫ d := by
  apply CategoryTheory.Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  exact h U

end Mumford.ComplexSheafComposition
