import Mathlib.AlgebraicGeometry.Modules.Tilde

/-! Linear maps on a basis of opens glue to a morphism of module sheaves. -/

namespace MumfordUpstream.ModuleSheafBasisGluing

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {X : Scheme.{0}} {ι : Type*} (W : ι → X.Opens) (hW : Opens.IsBasis (Set.range W))
  (M N : X.Modules)
  (f : ∀ i, M.val.obj (op (W i)) ⟶ N.val.obj (op (W i)))
  (hf : ∀ i j (h : W j ≤ W i) (x : M.val.obj (op (W i))),
    f j (M.val.map (homOfLE h).op x) = N.val.map (homOfLE h).op (f i x))

private def additiveBasisMap : (inducedFunctor W).op ⋙ M.presheaf ⟶ (inducedFunctor W).op ⋙ N.presheaf where
  app i := AddCommGrpCat.ofHom (f i.unop).hom.toAddMonoidHom
  naturality := by
    intro U V p
    apply ConcreteCategory.hom_ext
    intro x
    exact hf U.unop V.unop p.unop.hom.down.down x

private def additiveExtension : M.presheaf ⟶ N.presheaf :=
  TopCat.Sheaf.restrictHomEquivHom M.presheaf ⟨N.presheaf,N.isSheaf⟩ hW (additiveBasisMap W M N f hf)

private theorem additiveExtension_app (j : ι) (x : M.val.obj (op (W j))) :
    (additiveExtension W hW M N f hf).app (op (W j)) x = f j x := by
  exact ConcreteCategory.congr_hom
    (TopCat.Sheaf.extend_hom_app M.presheaf ⟨N.presheaf,N.isSheaf⟩ hW (additiveBasisMap W M N f hf) j) x

/-- Extend the compatible section maps on the basis. Linearity over the
structure sheaf follows by checking scalar multiplication on the same basis. -/
def glue : M ⟶ N := by
  let F := additiveExtension W hW M N f hf
  refine ⟨{ app := fun U => ?_, naturality := ?_ }⟩
  · let τ (x : M.val.obj U) : N.val.obj U := F.app U x
    refine ConcreteCategory.ofHom (C := ModuleCat _) {
      toFun := τ
      map_add' := fun x y => (F.app U).hom.map_add x y
      map_smul' := ?_ }
    intro r x
    apply TopCat.Presheaf.IsSheaf.section_ext N.isSheaf
    intro z hz
    obtain ⟨_,⟨_,⟨j,rfl⟩,rfl⟩,hZ,hU⟩ := hW.exists_subset_of_mem_open hz U.unop.2
    refine ⟨W j,hU,hZ,?_⟩
    let p : U ⟶ op (W j) := (homOfLE hU).op
    have hF (y : M.val.obj U) : N.val.map p (τ y) = f j (M.val.map p y) :=
      (ConcreteCategory.congr_hom (F.naturality p) y).symm.trans
        (additiveExtension_app W hW M N f hf j (M.val.map p y))
    change N.val.map p (τ (r • x)) = N.val.map p (r • τ x)
    rw [hF, M.val.map_smul, map_smul, N.val.map_smul, hF]
  · intro U V p
    apply ConcreteCategory.hom_ext
    intro x
    exact ConcreteCategory.congr_hom (F.naturality p) x

theorem glue_app (j : ι) (x : M.val.obj (op (W j))) : (glue W hW M N f hf).val.app (op (W j)) x = f j x := by
  change (additiveExtension W hW M N f hf).app (op (W j)) x = f j x
  exact additiveExtension_app W hW M N f hf j x

include hW in
/-- Morphisms of module sheaves are determined by their values on a basis. -/
theorem hom_ext {a b : M ⟶ N}
    (hs : ∀ i (x : M.val.obj (op (W i))), a.val.app (op (W i)) x = b.val.app (op (W i)) x) : a = b := by
  apply (Scheme.Modules.toPresheaf X).map_injective
  exact TopCat.Sheaf.hom_ext M.presheaf ⟨N.presheaf,N.isSheaf⟩ hW (fun i =>
    ConcreteCategory.hom_ext _ _ (hs i))

#print axioms glue_app
#print axioms hom_ext

end
end MumfordUpstream.ModuleSheafBasisGluing
