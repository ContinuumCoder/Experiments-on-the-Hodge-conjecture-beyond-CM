import MumfordUpstream.AlgebraicExteriorPushforwardSquare
import MumfordUpstream.ModuleOpenRestrictionBasics

/-! Global sections of the actual open pushforward may be read on
the complement itself. This identifies adjoints and commuting squares
with their native section operations. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory Opposite
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

theorem moduleOpenAdjunct_app_top {X : Scheme.{0}} (V : X.Opens)
    {M : X.Modules} {N : V.toScheme.Modules} (r : M.restrict V.ι ⟶ N) (s : Γ(M,⊤)) :
    ((Scheme.Modules.restrictAdjunction V.ι).homEquiv _ _ r).app ⊤ s =
      r.app ⊤ (M.val.map (homOfLE le_top).op s) := by
  let a := Scheme.Modules.restrictAdjunction V.ι
  let p : Γ(M,V.ι ''ᵁ (⊤ : V.toScheme.Opens)) :=
    M.val.map (homOfLE le_top).op s
  have hTop : V.ι ⁻¹ᵁ (⊤ : X.Opens) = ⊤ := rfl
  have hU := Scheme.Modules.restrictAdjunction_unit_app_app (f := V.ι) M (⊤ : X.Opens)
  rw [a.homEquiv_unit]
  change r.app ⊤ ((a.unit.app M).app ⊤ s) = r.app ⊤ p
  apply congrArg (r.app ⊤)
  exact ConcreteCategory.congr_hom hU s

theorem pushforwardComp_hom_app_top {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (M : X.Modules) (s : Γ(M,⊤)) : ((Scheme.Modules.pushforwardComp f g).hom.app M).app ⊤ s = s := by
  rw [Scheme.Modules.pushforwardComp_hom_app_app]
  rfl

/-- Compose a module map with a map pushed forward along the same scheme morphism. -/
def modulePushforwardComposite {X Y : Scheme.{0}} (j : X ⟶ Y)
    {M : Y.Modules} {N P : X.Modules}
    (f : M ⟶ (Scheme.Modules.pushforward j).obj N) (g : N ⟶ P) :
    M ⟶ (Scheme.Modules.pushforward j).obj P :=
  f ≫ (Scheme.Modules.pushforward j).map g

theorem modulePushforwardComposite_app_top {X Y : Scheme.{0}} (j : X ⟶ Y)
    {M : Y.Modules} {N P : X.Modules}
    (f : M ⟶ (Scheme.Modules.pushforward j).obj N) (g : N ⟶ P) (s : Γ(M,⊤)) :
    (modulePushforwardComposite j f g).app ⊤ s = g.app ⊤ (f.app ⊤ s) := rfl

theorem modulePushforwardComposite_app_top_of_eq {X Y : Scheme.{0}} (j : X ⟶ Y)
    {M : Y.Modules} {N P : X.Modules}
    (f : M ⟶ (Scheme.Modules.pushforward j).obj N) (g : N ⟶ P)
    (k : M ⟶ (Scheme.Modules.pushforward j).obj P)
    (h : k = modulePushforwardComposite j f g) (s : Γ(M,⊤)) :
    k.app ⊤ s = g.app ⊤ (f.app ⊤ s) :=
  (ConcreteCategory.congr_hom (congrArg (fun v => v.app ⊤) h) s).trans
    (modulePushforwardComposite_app_top j f g s)

theorem modulePushforwardComposite_app_top_congr_left {X Y : Scheme.{0}} {j : X ⟶ Y}
    {M : Y.Modules} {N P : X.Modules}
    {f f' : M ⟶ (Scheme.Modules.pushforward j).obj N} {g : N ⟶ P}
    {k : M ⟶ (Scheme.Modules.pushforward j).obj P}
    (hk : k = modulePushforwardComposite j f g) (hf : f = f') (s : Γ(M,⊤)) :
    k.app ⊤ s = g.app ⊤ (f'.app ⊤ s) := by
  subst f'
  exact modulePushforwardComposite_app_top_of_eq j f g k hk s

theorem modulePushforwardComposite_app_top_eq_of_readout {X Y : Scheme.{0}} {j : X ⟶ Y}
    {M : Y.Modules} {N P : X.Modules}
    {f f' : M ⟶ (Scheme.Modules.pushforward j).obj N} {g : N ⟶ P}
    {k : M ⟶ (Scheme.Modules.pushforward j).obj P}
    (hk : k = modulePushforwardComposite j f g) (hf : f = f') (s : Γ(M,⊤))
    {t : Γ(P,⊤)} (ht : g.app ⊤ (f'.app ⊤ s) = t) : k.app ⊤ s = t :=
  (modulePushforwardComposite_app_top_congr_left hk hf s).trans ht

theorem pushforwardComp_inv_app_top {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (M : X.Modules) (s : Γ(M,⊤)) : ((Scheme.Modules.pushforwardComp f g).inv.app M).app ⊤ s = s := by
  rw [Scheme.Modules.pushforwardComp_inv_app_app]
  rfl

theorem pushforwardCongr_hom_app_top {X Y : Scheme.{0}} {f g : X ⟶ Y} (h : f = g)
    (M : X.Modules) (s : Γ(M,⊤)) : ((Scheme.Modules.pushforwardCongr h).hom.app M).app ⊤ s = s := by
  subst g
  rw [Scheme.Modules.pushforwardCongr_hom_app_app]
  change M.presheaf.map (𝟙 (op (⊤ : X.Opens))) s = s
  rw [M.presheaf.map_id]
  rfl

theorem exteriorPushforwardSquareIso_hom_app_top {V W X Y : Over complexBase}
    (j : W ⟶ Y) (f : Y ⟶ X) (p : W ⟶ V) (i : V ⟶ X) (h : j ≫ f = p ≫ i)
    (M : W.left.Modules) (s : Γ(M,⊤)) :
    ((exteriorPushforwardSquareIso j f p i h).hom.app M).app ⊤ s = s := by
  unfold exteriorPushforwardSquareIso
  simp only [Iso.trans_hom,Iso.symm_hom,NatTrans.comp_app]
  change ((Scheme.Modules.pushforwardComp p.left i.left).inv.app M).app ⊤
    (((Scheme.Modules.pushforwardCongr (congrArg Over.Hom.left h)).hom.app M).app ⊤
      (((Scheme.Modules.pushforwardComp j.left f.left).hom.app M).app ⊤ s)) = s
  rw [pushforwardComp_hom_app_top,pushforwardCongr_hom_app_top,pushforwardComp_inv_app_top]

#print axioms moduleOpenAdjunct_app_top
#print axioms exteriorPushforwardSquareIso_hom_app_top

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
