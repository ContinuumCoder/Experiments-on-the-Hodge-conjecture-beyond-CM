import MumfordUpstream.ClosedResidueShiftReadout

/-! Transfer the signed residue target along the actual closed map
before taking the cohomology of the compact restriction. -/

namespace MumfordUpstream.ClosedZariskiHypercohomology

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Mumford.DeligneIntersectionComplex
open MumfordUpstream.LastTermHypercohomologyPushforward
open MumfordUpstream.HypercohomologyCochainShift MumfordUpstream.TopologicalCochainPushforward
open MumfordUpstream.ComplexSheafPushforwardComparison MumfordUpstream.ZariskiLowDegreeLeray

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000

private abbrev B := AddCommGrpCat.{0}
private abbrev A (X : TopCat.{0}) := X.Sheaf B
private abbrev Γ (X : TopCat.{0}) := Sheaf.Γ (Opens.grothendieckTopology X) B
private abbrev P {X Y : TopCat.{0}} (f : X ⟶ Y) := TopCat.Sheaf.pushforward B f
local instance closedAnalyticShiftGrpDerived : HasDerivedCategory.{1} B := HasDerivedCategory.standard _
local instance closedAnalyticShiftSheafDerived (X : TopCat.{0}) : HasDerivedCategory.{1} (A X) :=
  HasDerivedCategory.standard _
local instance closedAnalyticShiftΓAdd (X : TopCat.{0}) : (Γ X).Additive :=
  (constantSheafΓAdj (Opens.grothendieckTopology X) B).right_adjoint_additive
local instance closedAnalyticShiftPushAdd {X Y : TopCat.{0}} (f : X ⟶ Y) : (P f).Additive := ⟨by intros; rfl⟩
local instance closedAnalyticShiftPushInj {X Y : TopCat.{0}} (f : X ⟶ Y) : (P f).PreservesInjectiveObjects :=
  sheafPushforward_preservesInjectiveObjects f

private abbrev Pc {X Y : TopCat.{0}} (f : X ⟶ Y) := (P f).mapCochainComplexPlus

variable {X Y Z : TopCat.{0}} (i : X ⟶ Y) (a : Y ⟶ Z) {p : X ⟶ Z} (hp : i ≫ a = p)
  {K : CochainComplex.Plus (A Y)} {L : CochainComplex.Plus (A X)} {R : CochainComplex.Plus (A Z)}
  (e : K ≅ (Pc i).obj L)

def closedAnalyticResidueDescentIso : K⟦(-1 : ℤ)⟧ ≅ (Pc i).obj (L⟦(-1 : ℤ)⟧) :=
  (shiftFunctor _ (-1 : ℤ)).mapIso e ≪≫ (((Pc i).commShiftIso (-1 : ℤ)).app L).symm

def closedAnalyticResidueCompositionIso :
    (Pc a).obj (K⟦(-1 : ℤ)⟧) ≅ (Pc p).obj (L⟦(-1 : ℤ)⟧) :=
  (Pc a).mapIso (closedAnalyticResidueDescentIso i e) ≪≫
    (mapCochainComplexPlusCompNatIso (P i) (P a)
      (additivePushforwardComposition i a ≪≫ eqToIso (congrArg (fun f => P f) hp))).app (L⟦(-1 : ℤ)⟧)

def closedAnalyticResidueRestriction (v : R ⟶ (Pc p).obj (L⟦(-1 : ℤ)⟧)) :
    R ⟶ (Pc a).obj (K⟦(-1 : ℤ)⟧) :=
  v ≫ (closedAnalyticResidueCompositionIso i a hp e).inv

theorem closedAnalyticResidueRestriction_readout
    (v : R ⟶ (Pc p).obj (L⟦(-1 : ℤ)⟧)) :
    hypercohomologyAlongPushforward (P a) (Γ Z) (Γ Y) (sheafPushforwardGlobalSectionsIso a) 5
        (closedAnalyticResidueRestriction i a hp e v) ≫
      hypercohomologyAlongPushforward (P i) (Γ Y) (Γ X) (sheafPushforwardGlobalSectionsIso i) 5
        (closedAnalyticResidueDescentIso i e).hom =
    hypercohomologyAlongPushforward (P p) (Γ Z) (Γ X) (sheafPushforwardGlobalSectionsIso p) 5 v := by
  rw [← additiveHypercohomologyAlongPushforward_compReindex hp]
  congr 1
  change (v ≫ (closedAnalyticResidueCompositionIso i a hp e).inv) ≫
    (closedAnalyticResidueCompositionIso i a hp e).hom = v
  rw [Category.assoc,Iso.inv_hom_id,Category.comp_id]

#print axioms closedAnalyticResidueRestriction_readout

end
end MumfordUpstream.ClosedZariskiHypercohomology
