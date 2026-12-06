import MumfordUpstream.PositiveCochainShiftComponent

/-! The two-stage direct image in the analytic residue comparison has
the corresponding coefficient map in each shifted degree. -/

namespace MumfordUpstream.ClosedZariskiHypercohomology

open CategoryTheory CategoryTheory.Limits TopologicalSpace HomologicalComplex
open Mumford.DeligneIntersectionComplex MumfordUpstream.TopologicalCochainPushforward
open MumfordUpstream.HypercohomologyCochainShift MumfordUpstream.PositiveCochainDerivedDirectImage
open MumfordUpstream.LastTermHypercohomologyPushforward

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000

private abbrev B := AddCommGrpCat.{0}
private abbrev A (T : TopCat.{0}) := T.Sheaf B
private abbrev P {X Y : TopCat.{0}} (f : X ⟶ Y) := TopCat.Sheaf.pushforward B f
local instance residueComponentPushAdd {X Y : TopCat.{0}} (f : X ⟶ Y) : (P f).Additive :=
  ⟨by intros; rfl⟩
private abbrev Pc {X Y : TopCat.{0}} (f : X ⟶ Y) := (P f).mapCochainComplexPlus

variable {X Y Z : TopCat.{0}} (i : X ⟶ Y) (a : Y ⟶ Z) {p : X ⟶ Z} (hp : i ≫ a = p)
  {K : CochainComplex.Plus (A Y)} {L : CochainComplex.Plus (A X)}
  (e : K ≅ (Pc i).obj L)

private abbrev c := additivePushforwardComposition i a ≪≫ eqToIso (congrArg (fun f => P f) hp)

theorem closedAnalyticResidueCompositionIso_component (k : ℤ) :
    (closedAnalyticResidueCompositionIso i a hp e).hom.hom.f k ≫
      (P p).map (plusCochainShiftComponentIso L (-1) k).hom =
    (P a).map (plusCochainShiftComponentIso K (-1) k).hom ≫
      (P a).map (e.hom.hom.f (k-1)) ≫ (c i a hp).hom.app (L.obj.X (k-1)) := by
  let r := (plusCochainShiftComponentIso L (-1) k).hom
  let x := (closedAnalyticResidueDescentIso i e).hom.hom.f k
  let z := (c i a hp).hom
  have hn : z.app ((L⟦(-1 : ℤ)⟧).obj.X k) ≫ (P p).map r =
    (P a).map ((P i).map r) ≫ z.app (L.obj.X (k-1)) := (z.naturality r).symm
  have hx : x ≫ (P i).map r =
    (plusCochainShiftComponentIso K (-1) k).hom ≫ e.hom.hom.f (k-1) :=
    cochainMapShiftIntoPushforward_component (P i) e.hom (-1) k
  change ((P a).map x ≫ z.app ((L⟦(-1 : ℤ)⟧).obj.X k)) ≫ (P p).map r = _
  rw [Category.assoc,hn,← (P a).map_comp_assoc,hx,(P a).map_comp,Category.assoc]

theorem closedShiftedResidueRestriction_component {C : CochainComplex.Plus (A Z)}
    (t : ((Pc a).obj K)⟦(-1 : ℤ)⟧ ≅ C) (u : K ⟶ (Pc i).obj L) (k : ℤ) :
    (closedShiftedResidueRestriction a i hp t u).hom.f k ≫
      (P p).map (plusCochainShiftComponentIso L (-1) k).hom =
    t.inv.hom.f k ≫ (plusCochainShiftComponentIso ((Pc a).obj K) (-1) k).hom ≫
      (P a).map (u.hom.f (k-1)) ≫ (c i a hp).hom.app (L.obj.X (k-1)) := by
  let v := additiveCochainPushforwardCompReindex hp (𝟙 ((Pc a).obj K)) u
  let w := cochainMapShiftIntoPushforward (P p) (-1) v
  let r := (plusCochainShiftComponentIso L (-1) k).hom
  have hw : w.hom.f k ≫ (P p).map r =
      (plusCochainShiftComponentIso ((Pc a).obj K) (-1) k).hom ≫ v.hom.f (k-1) :=
    cochainMapShiftIntoPushforward_component (P p) v (-1) k
  have hv : v.hom.f (k-1) =
      (P a).map (u.hom.f (k-1)) ≫ (c i a hp).hom.app (L.obj.X (k-1)) := by
    change 𝟙 _ ≫ (P a).map (u.hom.f (k-1)) ≫ (c i a hp).hom.app (L.obj.X (k-1)) = _
    exact Category.id_comp _
  change (t.inv.hom.f k ≫ w.hom.f k) ≫ (P p).map r = _
  rw [Category.assoc,hw,hv]

theorem closedAnalyticResidueRestriction_component_read
    {R : CochainComplex.Plus (A Z)} (v : R ⟶ (Pc p).obj (L⟦(-1 : ℤ)⟧)) (k : ℤ)
    {J : A X} (r : L.obj.X (k-1) ⟶ J) (s : K.obj.X (k-1) ⟶ (P i).obj J)
    (hs : e.hom.hom.f (k-1) ≫ (P i).map r = s) :
    (closedAnalyticResidueRestriction i a hp e v).hom.f k ≫
      (P a).map (plusCochainShiftComponentIso K (-1) k).hom ≫ (P a).map s =
    v.hom.f k ≫ (P p).map (plusCochainShiftComponentIso L (-1) k).hom ≫ (P p).map r ≫
      (c i a hp).inv.app J := by
  let f := closedAnalyticResidueCompositionIso i a hp e
  let w := (plusCochainShiftComponentIso L (-1) k).hom
  let t := (plusCochainShiftComponentIso K (-1) k).hom
  let g := c i a hp
  have hv : f.hom.hom.f k ≫ (P p).map w =
      (P a).map t ≫ (P a).map (e.hom.hom.f (k-1)) ≫ g.hom.app (L.obj.X (k-1)) :=
    closedAnalyticResidueCompositionIso_component i a hp e k
  have hr : g.hom.app (L.obj.X (k-1)) ≫ (P p).map r =
      (P a).map ((P i).map r) ≫ g.hom.app J := (g.hom.naturality r).symm
  have hI : g.hom.app J ≫ g.inv.app J = 𝟙 _ := (g.app J).hom_inv_id
  have ha : f.hom.hom.f k ≫ (P p).map w ≫ (P p).map r ≫ g.inv.app J =
      (P a).map t ≫ (P a).map s := by
    rw [← Category.assoc (f.hom.hom.f k),hv]
    simp only [Category.assoc]
    rw [← Category.assoc (g.hom.app (L.obj.X (k-1))),hr,Category.assoc]
    rw [hI]
    change (P a).map t ≫ (P a).map (e.hom.hom.f (k - 1)) ≫
      (P a).map ((P i).map r) ≫ 𝟙 ((P a).obj ((P i).obj J)) = _
    rw [Category.comp_id,← (P a).map_comp,hs]
  have hF : f.inv.hom.f k ≫ f.hom.hom.f k = 𝟙 _ :=
    congrArg (fun u => u.hom.f k) f.inv_hom_id
  change (v.hom.f k ≫ f.inv.hom.f k) ≫ (P a).map t ≫ (P a).map s = _
  rw [Category.assoc,← ha,← Category.assoc (f.inv.hom.f k), hF,Category.id_comp]

#print axioms closedAnalyticResidueCompositionIso_component
#print axioms closedShiftedResidueRestriction_component
#print axioms closedAnalyticResidueRestriction_component_read

end
end MumfordUpstream.ClosedZariskiHypercohomology
