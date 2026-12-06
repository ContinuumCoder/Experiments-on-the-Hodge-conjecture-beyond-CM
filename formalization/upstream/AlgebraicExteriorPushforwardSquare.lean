import MumfordUpstream.AlgebraicExteriorPushforwardComposition

/-! A commuting square of scheme maps gives the identical
pullback of ordinary exterior forms along its two paths. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory Opposite
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

private theorem exteriorModuleSheafToPushforward_congr {X Y : Over complexBase}
    {f g : X ⟶ Y} (h : f = g) (q : ℕ) :
    exteriorModuleSheafToPushforward f q ≫
      (Scheme.Modules.pushforwardCongr (congrArg Over.Hom.left h)).hom.app (exteriorModuleSheaf X q) =
        exteriorModuleSheafToPushforward g q := by
  subst g
  have h : (Scheme.Modules.pushforwardCongr (rfl : f.left = f.left)).hom.app
      (exteriorModuleSheaf X q) = 𝟙 _ := by
    apply Scheme.Modules.hom_ext
    intro U
    rw [Scheme.Modules.pushforwardCongr_hom_app_app]
    change (exteriorModuleSheaf X q).presheaf.map (𝟙 (op (f.left ⁻¹ᵁ U))) =
      𝟙 ((exteriorModuleSheaf X q).presheaf.obj (op (f.left ⁻¹ᵁ U)))
    exact (exteriorModuleSheaf X q).presheaf.map_id _
  rw [h,Category.comp_id]

variable {V W X Y : Over complexBase} (j : W ⟶ Y) (f : Y ⟶ X) (p : W ⟶ V) (i : V ⟶ X)

def exteriorPushforwardSquareIso (h : j ≫ f = p ≫ i) :
    Scheme.Modules.pushforward j.left ⋙ Scheme.Modules.pushforward f.left ≅
      Scheme.Modules.pushforward p.left ⋙ Scheme.Modules.pushforward i.left :=
  Scheme.Modules.pushforwardComp j.left f.left ≪≫
    Scheme.Modules.pushforwardCongr (congrArg Over.Hom.left h) ≪≫
      (Scheme.Modules.pushforwardComp p.left i.left).symm

theorem exteriorModuleSheafToPushforward_square (h : j ≫ f = p ≫ i) (q : ℕ) :
    exteriorModuleSheafToPushforward f q ≫
      (Scheme.Modules.pushforward f.left).map (exteriorModuleSheafToPushforward j q) ≫
      (exteriorPushforwardSquareIso j f p i h).hom.app (exteriorModuleSheaf W q) =
    exteriorModuleSheafToPushforward i q ≫
      (Scheme.Modules.pushforward i.left).map (exteriorModuleSheafToPushforward p q) := by
  let E := exteriorModuleSheaf W q
  let a := (Scheme.Modules.pushforwardComp j.left f.left).hom.app E
  let b := (Scheme.Modules.pushforwardComp p.left i.left).hom.app E
  let e := (Scheme.Modules.pushforwardCongr (congrArg Over.Hom.left h)).hom.app E
  apply (cancel_mono b).mp
  change (exteriorModuleSheafToPushforward f q ≫
    (Scheme.Modules.pushforward f.left).map (exteriorModuleSheafToPushforward j q) ≫
      a ≫ e ≫ (Scheme.Modules.pushforwardComp p.left i.left).inv.app E) ≫ b = _
  have hb : (Scheme.Modules.pushforwardComp p.left i.left).inv.app E ≫ b = 𝟙 _ :=
    (Scheme.Modules.pushforwardComp p.left i.left).inv_hom_id_app E
  have he : exteriorModuleSheafToPushforward (j ≫ f) q ≫ e =
      exteriorModuleSheafToPushforward (p ≫ i) q := exteriorModuleSheafToPushforward_congr h q
  simp only [Category.assoc,hb]
  rw [← Category.assoc _ a, ← Category.assoc (exteriorModuleSheafToPushforward f q),
    exteriorModuleSheafToPushforward_comp]
  calc
    _ = (exteriorModuleSheafToPushforward (j ≫ f) q ≫ e) ≫ 𝟙 _ :=
      (Category.assoc _ _ _).symm
    _ = exteriorModuleSheafToPushforward (p ≫ i) q := (Category.comp_id _).trans he
    _ = _ := (exteriorModuleSheafToPushforward_comp p i q).symm

#print axioms exteriorModuleSheafToPushforward_square

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
