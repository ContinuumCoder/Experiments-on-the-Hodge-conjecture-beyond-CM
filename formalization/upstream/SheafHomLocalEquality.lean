import Mathlib.Topology.Sheaves.AddCommGrpCat

/-! A local calculation on arbitrarily small sections implies equality
of additive sheaf morphisms. -/

namespace MumfordUpstream.SheafStalkwiseSubcomplex

open CategoryTheory TopologicalSpace Opposite

noncomputable section

theorem sheafModuleMap_ext_localSections {X : TopCat.{0}}
    {A B : X.Sheaf AddCommGrpCat.{0}} {f g : A ⟶ B}
    (h : ∀ (O : Opens X) (x : X), x ∈ O →
      ∃ (V : Opens X), x ∈ V ∧ V ≤ O ∧ f.hom.app (op V) = g.hom.app (op V)) :
    f = g := by
  apply (TopCat.Sheaf.forget AddCommGrpCat.{0} X).map_injective
  apply NatTrans.ext
  funext O
  apply ConcreteCategory.hom_ext
  intro a
  apply TopCat.Presheaf.section_ext B O.unop
  intro x hx
  obtain ⟨V,hxV,hV,hEq⟩ := h O.unop x hx
  let p := (homOfLE hV).op
  let r := A.presheaf.map p a
  have hf : B.presheaf.map p (f.hom.app O a) = f.hom.app (op V) r :=
    (ConcreteCategory.congr_hom (f.hom.naturality p) a).symm
  have hg : B.presheaf.map p (g.hom.app O a) = g.hom.app (op V) r :=
    (ConcreteCategory.congr_hom (g.hom.naturality p) a).symm
  have H := hf.trans ((ConcreteCategory.congr_hom hEq r).trans hg.symm)
  change B.presheaf.germ O.unop x hx (f.hom.app O a) =
    B.presheaf.germ O.unop x hx (g.hom.app O a)
  have hF := B.presheaf.germ_res_apply (homOfLE hV) x hxV (f.hom.app O a)
  have hG := B.presheaf.germ_res_apply (homOfLE hV) x hxV (g.hom.app O a)
  exact hF.symm.trans ((congrArg (B.presheaf.germ V x hxV) H).trans hG)

#print axioms sheafModuleMap_ext_localSections

end
end MumfordUpstream.SheafStalkwiseSubcomplex
