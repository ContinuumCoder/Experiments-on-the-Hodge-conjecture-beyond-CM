import MumfordUpstream.AdditiveHypercohomologyReindexedComposition

/-! Normalized degreewise maps of sheaves give the same maps on global
cochains after identifying global sections with sections over the top. -/

namespace MumfordUpstream.LastTermHypercohomologyPushforward

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite HomologicalComplex
open Mumford.DeligneIntersectionComplex
open MumfordUpstream.ZariskiLowDegreeLeray

noncomputable section
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000

private abbrev A := AddCommGrpCat.{0}
private abbrev C (T : TopCat.{0}) := T.Sheaf A
private abbrev Γ (T : TopCat.{0}) := Sheaf.Γ (Opens.grothendieckTopology T) A
private abbrev P {X Y : TopCat.{0}} (f : X ⟶ Y) := TopCat.Sheaf.pushforward A f
private abbrev σ (T : TopCat.{0}) := Sheaf.ΓNatIsoSheafSections (Opens.grothendieckTopology T) A isTerminalTop

local instance topReadoutSections (T : TopCat.{0}) : (Γ T).Additive :=
  (constantSheafΓAdj (Opens.grothendieckTopology T) A).right_adjoint_additive
local instance topReadoutPush {X Y : TopCat.{0}} (f : X ⟶ Y) : (P f).Additive := ⟨by intros; rfl⟩

theorem globalCochainAlongPushforward_topReadout {X Y : TopCat.{0}} (f : X ⟶ Y)
    {K : CochainComplex.Plus (C Y)} {L : CochainComplex.Plus (C X)}
    (u : K ⟶ (P f).mapCochainComplexPlus.obj L)
    (n : ℤ) {B : C X} {D : C Y}
    (b : L.obj.X n ⟶ B) (d : K.obj.X n ⟶ D) (r : D ⟶ (P f).obj B)
    (h : u.hom.f n ≫ (P f).map b = d ≫ r)
    (x : ((Γ Y).mapCochainComplexPlus.obj K).obj.X n) :
    ((σ X).hom.app B) ((Γ X).map b
      ((globalCochainAlongPushforward (P f) (Γ Y) (Γ X) (sheafPushforwardGlobalSectionsIso f) u).hom.f n x)) =
    r.hom.app (op ⊤) (((σ Y).hom.app D) ((Γ Y).map d x)) := by
  let E := sheafPushforwardGlobalSectionsIso f
  let p := (globalCochainAlongPushforward (P f) (Γ Y) (Γ X) E u).hom.f n
  let F := Γ Y
  let G := Γ X
  have hp : p = F.map (u.hom.f n) ≫ E.hom.app (L.obj.X n) := by
    change F.map (u.hom.f n) ≫
        ((mapCochainComplexPlusCompNatIso (P f) F E).hom.app L).hom.f n =
      F.map (u.hom.f n) ≫ E.hom.app (L.obj.X n)
    rw [mapCochainComplexPlusCompNatIso_hom_f]
  have hs : E.hom.app B ≫ (σ X).hom.app B = (σ Y).hom.app ((P f).obj B) := by
    change (((σ Y).hom.app ((P f).obj B) ≫ 𝟙 _) ≫ (σ X).inv.app B) ≫
      (σ X).hom.app B = _
    simp only [Category.assoc,Category.id_comp,Iso.inv_hom_id_app]
    exact Category.comp_id _
  have hr := (σ Y).hom.naturality r
  have hE := E.hom.naturality b
  have hh : p ≫ G.map b ≫ (σ X).hom.app B =
      F.map d ≫ (σ Y).hom.app D ≫ r.hom.app (op ⊤) := by
    rw [hp,Category.assoc,← Category.assoc (E.hom.app (L.obj.X n)),← hE]
    simp only [Category.assoc]
    rw [hs,← Category.assoc (F.map (u.hom.f n))]
    let t := (σ Y).hom.app ((P f).obj B)
    have hm : F.map (u.hom.f n) ≫ F.map ((P f).map b) = F.map d ≫ F.map r :=
      (F.map_comp (u.hom.f n) ((P f).map b)).symm.trans
        ((congrArg F.map h).trans (F.map_comp d r))
    exact (congrArg (· ≫ t) hm).trans
      ((Category.assoc (F.map d) (F.map r) t).trans (congrArg (F.map d ≫ ·) hr))
  exact ConcreteCategory.congr_hom hh x

#print axioms globalCochainAlongPushforward_topReadout

end
end MumfordUpstream.LastTermHypercohomologyPushforward
