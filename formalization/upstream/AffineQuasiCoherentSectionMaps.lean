import Mathlib.AlgebraicGeometry.Modules.Tilde

/-! Lifting coordinate-module maps to actual affine module sheaves. -/

namespace MumfordUpstream.AffineQuasiCoherentSectionMaps

open AlgebraicGeometry CategoryTheory Opposite

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {A B : CommRingCat.{0}}

instance moduleSpecΓPreservesZeroMorphisms : (moduleSpecΓFunctor (R := A)).PreservesZeroMorphisms where
  map_zero _ _ := ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)

/-- Sections of an affine pushforward have the ordinary restricted
scalar structure on sections upstairs. -/
def pushforwardTopIso (φ : A ⟶ B) (M : (Spec B).Modules) :
    moduleSpecΓFunctor.obj ((Scheme.Modules.pushforward (Spec.map φ)).obj M) ≅
      (ModuleCat.restrictScalars φ.hom).obj (moduleSpecΓFunctor.obj M) :=
  (((sheafToPresheaf _ _) ⋙ (evaluation _ _).obj (op ⊤))).mapIso
    ((pushforwardCompModulesSpecToSheafIso φ).app M)

variable {M N : (Spec A).Modules}

/-- The morphism of module sheaves induced by an A-linear map of top
sections of the source, using the canonical affine counit. -/
def homOfSections (h : IsIso M.fromTildeΓ)
    (f : moduleSpecΓFunctor.obj M ⟶ moduleSpecΓFunctor.obj N) : M ⟶ N :=
  inv M.fromTildeΓ ≫ ((tilde.adjunction (R := A)).homEquiv _ _).symm f

theorem homOfSections_map (h : IsIso M.fromTildeΓ)
    (f : moduleSpecΓFunctor.obj M ⟶ moduleSpecΓFunctor.obj N) :
    moduleSpecΓFunctor.map (homOfSections h f) = f := by
  let adj := tilde.adjunction (R := A)
  let z := (adj.homEquiv (moduleSpecΓFunctor.obj M) N).symm f
  have he : adj.homEquiv (moduleSpecΓFunctor.obj M) N z = f := (adj.homEquiv _ _).apply_symm_apply _
  have hU : adj.unit.app (moduleSpecΓFunctor.obj M) ≫ moduleSpecΓFunctor.map M.fromTildeΓ =
      𝟙 (moduleSpecΓFunctor.obj M) := adj.right_triangle_components M
  rw [homOfSections, Functor.map_comp, Functor.map_inv]
  change inv (moduleSpecΓFunctor.map M.fromTildeΓ) ≫ moduleSpecΓFunctor.map z = f
  have huv : inv (moduleSpecΓFunctor.map M.fromTildeΓ) = adj.unit.app (moduleSpecΓFunctor.obj M) := by
    apply (cancel_mono (moduleSpecΓFunctor.map M.fromTildeΓ)).mp
    rw [IsIso.inv_hom_id, hU]
  rw [huv]
  exact (adj.homEquiv_unit _ _ z).symm.trans he

/-- Global sections determine a morphism out of an associated module sheaf. -/
theorem hom_ext_of_sections (h : IsIso M.fromTildeΓ) {f g : M ⟶ N}
    (e : moduleSpecΓFunctor.map f = moduleSpecΓFunctor.map g) : f = g := by
  let adj := tilde.adjunction (R := A)
  apply (cancel_epi M.fromTildeΓ).mp
  apply (adj.homEquiv (moduleSpecΓFunctor.obj M) N).injective
  rw [adj.homEquiv_naturality_right, adj.homEquiv_naturality_right, e]

#print axioms pushforwardTopIso
#print axioms homOfSections_map
#print axioms hom_ext_of_sections

end
end MumfordUpstream.AffineQuasiCoherentSectionMaps
