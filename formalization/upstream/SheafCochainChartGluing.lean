import MumfordUpstream.SheafStalkwiseSubcomplex

/-! Injectivity and stability under the differential may be checked on
arbitrarily small charts before constructing a subsheaf complex. -/

namespace MumfordUpstream.SheafCochainChartGluing

open CategoryTheory TopologicalSpace Opposite

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

private abbrev C := AddCommGrpCat.{0}
private abbrev P (X : TopCat.{0}) := X.Sheaf C
private abbrev S (X : TopCat.{0}) (x : X) := TopCat.Sheaf.forget C X ⋙ TopCat.Presheaf.stalkFunctor C x

variable {X : TopCat.{0}} {K : CochainComplex (P X) ℕ} {L : ℕ → P X}
  (m : ∀ n, L n ⟶ K.X n)

theorem mono_of_localSections (n : ℕ)
    (h : ∀ (V : Opens X) (x : X), x ∈ V → ∃ W : Opens X,
      x ∈ W ∧ W ≤ V ∧ Function.Injective ((m n).hom.app (op W))) : Mono (m n) := by
  let d := m n
  apply (TopCat.Sheaf.forget C X).mono_of_mono_map
  apply (NatTrans.mono_iff_mono_app _).mpr
  intro V
  apply ConcreteCategory.mono_of_injective
  intro a b hab
  apply TopCat.Presheaf.section_ext (L n) V.unop
  intro x hx
  obtain ⟨W,hxW,hWV,hW⟩ := h V.unop x hx
  let r := (homOfLE hWV).op
  let p := (L n).presheaf.map r
  let q := (K.X n).presheaf.map r
  have hn := d.hom.naturality r
  have hRes : p a = p b := hW ((ConcreteCategory.congr_hom hn a).trans
    ((congrArg q hab).trans (ConcreteCategory.congr_hom hn b).symm))
  have ha := TopCat.Presheaf.germ_res_apply (L n).presheaf r.unop x hxW a
  have hb := TopCat.Presheaf.germ_res_apply (L n).presheaf r.unop x hxW b
  exact ha.symm.trans ((congrArg ((L n).presheaf.germ W x hxW) hRes).trans hb)

theorem d_stalkwise_of_localSections (n : ℕ)
    (h : ∀ (V : Opens X) (x : X), x ∈ V → ∀ a : (L n).presheaf.obj (op V),
      ∃ (W : Opens X) (_ : x ∈ W) (r : W ⟶ V) (b : (L (n+1)).presheaf.obj (op W)),
        (m (n+1)).hom.app (op W) b =
          (K.d n (n+1)).hom.app (op W) ((m n).hom.app (op W) ((L n).presheaf.map r.op a)))
    (x : X) (a : (S X x).obj (L n)) :
    ∃ b : (S X x).obj (L (n+1)), (S X x).map (m (n+1)) b =
      (S X x).map (m n ≫ K.d n (n+1)) a := by
  obtain ⟨V,hx,v,rfl⟩ := (L n).presheaf.exists_germ_eq a
  obtain ⟨W,hxW,r,b,hb⟩ := h V x hx v
  refine ⟨(L (n+1)).presheaf.germ W x hxW b,?_⟩
  have he := TopCat.Presheaf.germ_res_apply (L n).presheaf r x hxW v
  let u := (L n).presheaf.map r.op v
  have h₁ := TopCat.Presheaf.stalkFunctor_map_germ_apply W x hxW (m (n+1)).hom b
  have h₂ := TopCat.Presheaf.stalkFunctor_map_germ_apply W x hxW
    (m n ≫ K.d n (n+1)).hom u
  exact h₁.trans ((congrArg ((K.X (n+1)).presheaf.germ W x hxW) hb).trans
    (h₂.symm.trans (congrArg ((S X x).map (m n ≫ K.d n (n+1))) he)))

#print axioms mono_of_localSections
#print axioms d_stalkwise_of_localSections

end
end MumfordUpstream.SheafCochainChartGluing
