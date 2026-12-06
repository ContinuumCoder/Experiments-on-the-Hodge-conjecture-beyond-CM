import MumfordUpstream.ClosedAnalyticResidueComponents
import MumfordUpstream.TwoTermSignedPlacementComponents

/-! Removing the signed placement and then reading the ordinary
coefficient commutes with closed direct image. -/

namespace MumfordUpstream.ClosedZariskiHypercohomology

open CategoryTheory CategoryTheory.Limits TopologicalSpace HomologicalComplex
open Mumford.DeligneIntersectionComplex MumfordUpstream.TopologicalCochainPushforward
open MumfordUpstream.HypercohomologyCochainShift MumfordUpstream.PositiveCochainDerivedDirectImage
open MumfordUpstream.LastTermHypercohomologyPushforward

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

private abbrev B := AddCommGrpCat.{0}
private abbrev A (T : TopCat.{0}) := T.Sheaf B
private abbrev P {X Y : TopCat.{0}} (f : X ⟶ Y) := TopCat.Sheaf.pushforward B f
local instance closedProjectionPushAdd {X Y : TopCat.{0}} (f : X ⟶ Y) : (P f).Additive :=
  ⟨by intros; rfl⟩
private abbrev Pc {X Y : TopCat.{0}} (f : X ⟶ Y) := (P f).mapCochainComplexPlus

variable {X Y Z : TopCat.{0}} (i : X ⟶ Y) (a : Y ⟶ Z) {p : X ⟶ Z} (hp : i ≫ a = p)
  {K : CochainComplex.Plus (A Y)} {L : CochainComplex.Plus (A X)} {C : CochainComplex.Plus (A Z)}
  (t : ((Pc a).obj K)⟦(-1 : ℤ)⟧ ≅ C) (u : K ⟶ (Pc i).obj L)

private abbrev c := additivePushforwardComposition i a ≪≫ eqToIso (congrArg (fun f => P f) hp)
private abbrev placement (k : ℤ) := t.inv.hom.f k ≫ (plusCochainShiftComponentIso ((Pc a).obj K) (-1) k).hom

theorem closedShiftedResidueRestriction_component_ordinary (k : ℤ)
    {M : A Y} {N : A X} (r : L.obj.X (k-1) ⟶ N) (s : K.obj.X (k-1) ≅ M)
    (x : M ⟶ (P i).obj N) (d : C.obj.X k ⟶ (P a).obj M)
    (hu : s.inv ≫ u.hom.f (k-1) ≫ (P i).map r = x)
    (ht : placement a t k ≫ (P a).map s.hom = d) :
    (closedShiftedResidueRestriction a i hp t u).hom.f k ≫
      (P p).map (plusCochainShiftComponentIso L (-1) k).hom ≫ (P p).map r =
    d ≫ (P a).map x ≫ (c i a hp).hom.app N := by
  let v := u.hom.f (k-1)
  let p₀ := placement a t k
  let c₀ := c i a hp
  have he : v ≫ (P i).map r = s.hom ≫ x := by
    exact (s.hom_inv_id_assoc (v ≫ (P i).map r)).symm.trans (congrArg (s.hom ≫ ·) hu)
  have hv := closedShiftedResidueRestriction_component i a hp t u k
  have hc := (c₀.hom.naturality r).symm
  change c₀.hom.app (L.obj.X (k-1)) ≫ (P p).map r =
    (P a).map ((P i).map r) ≫ c₀.hom.app N at hc
  rw [← Category.assoc, hv]
  change (p₀ ≫ (P a).map v ≫ c₀.hom.app (L.obj.X (k-1))) ≫ (P p).map r = _
  simp only [Category.assoc]
  rw [hc,← (P a).map_comp_assoc,he,(P a).map_comp_assoc,← Category.assoc p₀ ((P a).map s.hom),ht]

#print axioms closedShiftedResidueRestriction_component_ordinary

end
end MumfordUpstream.ClosedZariskiHypercohomology

