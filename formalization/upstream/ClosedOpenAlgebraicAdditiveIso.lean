import MumfordUpstream.ClosedOpenModuleDirectImageNaturality
import MumfordUpstream.TopologicalCochainPushforward

/-! Forgetting scalars in the closed/open comparison commutes with the
actual topological direct image of the restricted closed coefficient. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open MumfordUpstream.TopologicalCochainPushforward
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2300000

variable {X Y : Over complexBase} {C D : Scheme.{0}} (f : X ⟶ Y) [IsOpenImmersion f.left]
  (i : C ⟶ Y.left) (j : D ⟶ X.left) (u : D ⟶ C) (h : j ≫ f.left = u ≫ i)

private abbrev P {X Y : TopCat.{0}} (v : X ⟶ Y) := TopCat.Sheaf.pushforward AddCommGrpCat.{0} v
private abbrev M {X Y : Scheme.{0}} (u : X ⟶ Y) := Scheme.Modules.pushforward u
private abbrev F (X : Scheme.{0}) := SheafOfModules.toSheaf X.ringCatSheaf
private abbrev ToTop (X : Scheme.{0}) := X.toTopCat
private abbrev g {X Y : Scheme.{0}} (u : X ⟶ Y) : ToTop X ⟶ ToTop Y := u.base
private abbrev a := Scheme.Modules.restrictAdjunction f.left

private theorem path (f : X ⟶ Y) (i : C ⟶ Y.left) (j : D ⟶ X.left) (u : D ⟶ C)
    (h : j ≫ f.left = u ≫ i) : g u ≫ g i = g j ≫ g f.left :=
  (congrArg (fun v : D ⟶ Y.left => v.base) h).symm

def closedOpenAlgebraicAdditiveIso :
    P (g u) ⋙ P (g i) ≅ P (g j) ⋙ P (g f.left) :=
  additivePushforwardComposition (g u) (g i) ≪≫
    eqToIso (congrArg (fun v => P v) (path f i j u h)) ≪≫
    (additivePushforwardComposition (g j) (g f.left)).symm

private theorem pushforwardTransport_app {X Y : TopCat.{0}} {s t : X ⟶ Y} (e : s = t)
    (B : X.Sheaf AddCommGrpCat.{0}) (U : (Opens Y)ᵒᵖ) :
    ((eqToIso (congrArg (fun v => P v) e)).hom.app B).hom.app U =
      B.obj.map (eqToHom (congrArg (fun v : X ⟶ Y => op ((Opens.map v).obj U.unop)) e)) := by
  subst t
  simp only [eqToIso_refl,Iso.refl_hom,NatTrans.id_app,eqToHom_refl,B.obj.map_id]
  rfl

theorem closedOpenModuleDirectImage_adjunct_forget {A : C.Modules} {B : D.Modules}
    (m : A ⟶ (M u).obj B) :
    (F Y.left).map ((a f).homEquiv _ _ (closedOpenModuleDirectImage f i j u h m)) =
    (P (g i)).map ((F C).map m) ≫ (closedOpenAlgebraicAdditiveIso f i j u h).hom.app ((F D).obj B) := by
  rw [closedOpenModuleDirectImage_adjunct]
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  apply ConcreteCategory.hom_ext
  intro x
  let B₀ := (F D).obj B
  let V := op (i ⁻¹ᵁ U.unop)
  let y := m.val.app V x
  let z := (Scheme.Modules.pushforwardCongr h.symm).hom.app B
  let χ := (eqToIso (congrArg (fun v => P v) (path f i j u h))).hom.app B₀
  change (((Scheme.Modules.pushforwardComp j f.left).inv.app B).app U.unop)
    (z.app U.unop (((Scheme.Modules.pushforwardComp u i).hom.app B).app U.unop y)) =
      χ.hom.app U y
  simp only [z,Scheme.Modules.pushforwardComp_hom_app_app,Scheme.Modules.pushforwardCongr_hom_app_app,
    Scheme.Modules.pushforwardComp_inv_app_app]
  rw [pushforwardTransport_app (path f i j u h) B₀ U]
  let W₁ := op ((u ≫ i) ⁻¹ᵁ U.unop)
  let W₂ := op ((j ≫ f.left) ⁻¹ᵁ U.unop)
  let l : W₁ ⟶ W₂ := (eqToHom (congrArg (fun v : D ⟶ Y.left => v ⁻¹ᵁ U.unop) h)).op
  let r : W₁ ⟶ W₂ := eqToHom (congrArg (fun v : ToTop D ⟶ ToTop Y.left =>
    op ((Opens.map v).obj U.unop)) (path f i j u h))
  change (𝟙 (B.val.obj W₂)) (B.val.map l ((𝟙 (B.val.obj W₁)) y)) = B.val.map r y
  exact (congrArg (𝟙 (B.val.obj W₂)) (congrArg (B.val.map l)
      (ConcreteCategory.id_apply y))).trans <|
    (ConcreteCategory.id_apply (B.val.map l y)).trans
      (congrArg (fun w : W₁ ⟶ W₂ => B.val.map w y) (Subsingleton.elim l r))

#print axioms closedOpenModuleDirectImage_adjunct_forget

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf

