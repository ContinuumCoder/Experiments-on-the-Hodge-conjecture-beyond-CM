import MumfordUpstream.ModuleOpenRestrictionBasics

/-! Hartogs restriction on a cover can be read on the actual lines
and structure rings of its open subschemes. -/

namespace MumfordUpstream

open AlgebraicGeometry CategoryTheory Opposite

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {S X : Scheme.{0}} (j : S ⟶ X) [IsOpenImmersion j] (D : X.Opens)

theorem moduleRestriction_bijective_of_openImage (M : X.Modules) (W : S.Opens)
    (h : Function.Bijective ((M.restrict j).val.map
      (homOfLE (inf_le_right : (j ⁻¹ᵁ D) ⊓ W ≤ W)).op)) :
    Function.Bijective (M.val.map (homOfLE (inf_le_right : D ⊓ (j ''ᵁ W) ≤ j ''ᵁ W)).op) := by
  let V := (j ⁻¹ᵁ D) ⊓ W
  have hV : j ''ᵁ V = D ⊓ (j ''ᵁ W) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨hy.1, ⟨y, hy.2, rfl⟩⟩
    · rintro ⟨hx, y, hy, rfl⟩
      exact ⟨y, ⟨hx, hy⟩, rfl⟩
  let r := (homOfLE (inf_le_right : V ≤ W)).op
  let a := M.restrictAppIso j W
  let b := M.restrictAppIso j V ≪≫ M.presheaf.mapIso (eqToIso hV.symm).op
  let s := (homOfLE (inf_le_right : D ⊓ (j ''ᵁ W) ≤ j ''ᵁ W)).op
  have he :
      (M.restrict j).presheaf.map r ≫ b.hom = a.hom ≫ M.presheaf.map s := by
    change (M.restrict j).presheaf.map r ≫ (M.restrictAppIso j V).hom ≫
      M.presheaf.map (eqToHom hV.symm).op = _
    rw [← Category.assoc, Scheme.Modules.map_restrictAppIso_hom, Category.assoc, ← Functor.map_comp]
    congr 2
  have h₁ := (ConcreteCategory.bijective_of_isIso b.hom).comp h
  have h₂ : Function.Bijective (a.hom ≫ M.presheaf.map s) := by
    rw [← he]
    exact h₁
  have ha := ConcreteCategory.bijective_of_isIso a.hom
  constructor
  · intro x y hxy
    obtain ⟨z, rfl⟩ := ha.surjective x
    obtain ⟨w, rfl⟩ := ha.surjective y
    exact congrArg a.hom (h₂.injective hxy)
  · intro y
    obtain ⟨x, hx⟩ := h₂.surjective y
    exact ⟨a.hom x, hx⟩

theorem moduleRestrict_unit_isIso_of_iso {M N : X.Modules} (e : M ≅ N)
    [IsIso ((Scheme.Modules.restrictAdjunction D.ι).unit.app N)] :
    IsIso ((Scheme.Modules.restrictAdjunction D.ι).unit.app M) := by
  let η := (Scheme.Modules.restrictAdjunction D.ι).unit
  have h : IsIso (η.app M ≫ ((Scheme.Modules.restrictFunctor D.ι) ⋙
      (Scheme.Modules.pushforward D.ι)).map e.hom) := by
    rw [← η.naturality e.hom]
    infer_instance
  exact IsIso.of_isIso_comp_right (η.app M)
    (((Scheme.Modules.restrictFunctor D.ι) ⋙ (Scheme.Modules.pushforward D.ι)).map e.hom)

#print axioms moduleRestriction_bijective_of_openImage
#print axioms moduleRestrict_unit_isIso_of_iso

end
end MumfordUpstream
