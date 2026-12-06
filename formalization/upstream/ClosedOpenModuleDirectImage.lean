import MumfordUpstream.CartierResidueOpenAlgebraSquare

/-! A commuting square with horizontal open immersions gives the
expected restriction of closed direct-image sections, using the
actual pushforward comparison and restriction adjunction. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory Opposite
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4500000
set_option maxRecDepth 10000

variable {X Y : Over complexBase} {C D : Scheme.{0}}
  (f : X ⟶ Y) [IsOpenImmersion f.left] (i : C ⟶ Y.left) (j : D ⟶ X.left)
  (u : D ⟶ C) (h : j ≫ f.left = u ≫ i)

private abbrev R (g : X.left ⟶ Y.left) [IsOpenImmersion g] := Scheme.Modules.restrictFunctor g
private abbrev P {A B : Scheme.{0}} (g : A ⟶ B) := Scheme.Modules.pushforward g

variable {M : C.Modules} {N : D.Modules} (m : M ⟶ (P u).obj N)

def closedOpenModuleDirectImage : (R f.left).obj ((P i).obj M) ⟶ (P j).obj N :=
  (Scheme.Modules.restrictAdjunction f.left).homEquiv _ _ |>.symm
    ((P i).map m ≫ (Scheme.Modules.pushforwardComp u i).hom.app N ≫
      (Scheme.Modules.pushforwardCongr h.symm).hom.app N ≫
      (Scheme.Modules.pushforwardComp j f.left).inv.app N)

theorem closedOpenModuleDirectImage_adjunct :
    (Scheme.Modules.restrictAdjunction f.left).homEquiv _ _ (closedOpenModuleDirectImage f i j u h m) =
      (P i).map m ≫ (Scheme.Modules.pushforwardComp u i).hom.app N ≫
        (Scheme.Modules.pushforwardCongr h.symm).hom.app N ≫
        (Scheme.Modules.pushforwardComp j f.left).inv.app N :=
  (Scheme.Modules.restrictAdjunction f.left).homEquiv _ _ |>.apply_symm_apply _

theorem closedOpenModuleDirectImage_app (U : X.left.Opens)
    (s : M.val.obj (op (i ⁻¹ᵁ (f.left ''ᵁ U)))) :
    (closedOpenModuleDirectImage f i j u h m).val.app (op U) s =
      N.val.map (homOfLE (closedOpenPreimage_le f i j u h U)).op
        (m.val.app (op (i ⁻¹ᵁ (f.left ''ᵁ U))) s) := by
  let V := f.left ''ᵁ U
  let φ := (P i).map m ≫ (Scheme.Modules.pushforwardComp u i).hom.app N ≫
    (Scheme.Modules.pushforwardCongr h.symm).hom.app N ≫
    (Scheme.Modules.pushforwardComp j f.left).inv.app N
  let c := (Scheme.Modules.restrictAdjunction f.left).counit.app ((P j).obj N)
  have he : closedOpenModuleDirectImage f i j u h m = (R f.left).map φ ≫ c :=
    (Scheme.Modules.restrictAdjunction f.left).homEquiv_counit _ _ _
  have hx := congrArg (fun a => a.val.app (op U) s) he
  refine hx.trans ?_
  let W₀ := j ⁻¹ᵁ U
  let W₁ := j ⁻¹ᵁ (f.left ⁻¹ᵁ V)
  let W₂ := u ⁻¹ᵁ (i ⁻¹ᵁ V)
  have e₁ : W₀ = W₁ := congrArg (fun W => j ⁻¹ᵁ W) (f.left.preimage_image_eq U).symm
  have e₂ : W₁ = W₂ := by
    change (j ≫ f.left) ⁻¹ᵁ V = (u ≫ i) ⁻¹ᵁ V
    rw [h]
  have hφ : φ.app V s = N.val.map (eqToHom e₂).op (m.val.app (op (i ⁻¹ᵁ V)) s) := by
    change (((Scheme.Modules.pushforwardComp j f.left).inv.app N).app V)
      ((((Scheme.Modules.pushforwardCongr h.symm).hom.app N).app V)
        ((((Scheme.Modules.pushforwardComp u i).hom.app N).app V) (m.val.app (op (i ⁻¹ᵁ V)) s))) = _
    simp only [Scheme.Modules.pushforwardComp_inv_app_app, Scheme.Modules.pushforwardComp_hom_app_app,
      Scheme.Modules.pushforwardCongr_hom_app_app]
    rfl
  have hc (x : N.val.obj (op W₁)) : c.app U x = N.val.map (eqToHom e₁).op x := by
    simp only [c, Scheme.Modules.restrictAdjunction_counit_app_app]
    rfl
  change c.app U (φ.app V s) = _
  rw [hφ,hc]
  exact (N.val.map_comp_apply (eqToHom e₂).op (eqToHom e₁).op _).symm.trans
    (N.val.congr_map_apply (Subsingleton.elim _ (homOfLE (closedOpenPreimage_le f i j u h U)).op) _)

#print axioms closedOpenModuleDirectImage_app

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
