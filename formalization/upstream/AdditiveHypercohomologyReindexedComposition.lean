import MumfordUpstream.AdditiveHypercohomologyPushforwardComposition
import MumfordUpstream.ZariskiLowDegreeLeray

/-! Derived section readouts respect a chosen equality identifying
the composite continuous map. -/

namespace MumfordUpstream.LastTermHypercohomologyPushforward

open CategoryTheory TopologicalSpace
open Mumford.DeligneIntersectionComplex
open MumfordUpstream.TopologicalCochainPushforward MumfordUpstream.ComplexSheafPushforwardComparison
open MumfordUpstream.ZariskiLowDegreeLeray

noncomputable section
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000

private abbrev A := AddCommGrpCat.{0}
private abbrev C (T : TopCat.{0}) := T.Sheaf A
private abbrev Γ (T : TopCat.{0}) := Sheaf.Γ (Opens.grothendieckTopology T) A
private abbrev P {U V : TopCat.{0}} (f : U ⟶ V) := TopCat.Sheaf.pushforward A f

local instance reindexDerived : HasDerivedCategory.{1} A := HasDerivedCategory.standard _
local instance reindexSheafDerived (T : TopCat.{0}) : HasDerivedCategory.{1} (C T) :=
  HasDerivedCategory.standard _
local instance reindexSection (T : TopCat.{0}) : (Γ T).Additive :=
  (constantSheafΓAdj (Opens.grothendieckTopology T) A).right_adjoint_additive
local instance reindexPushforward {U V : TopCat.{0}} (f : U ⟶ V) : (P f).Additive :=
  ⟨by intros; rfl⟩
local instance reindexInjective {U V : TopCat.{0}} (f : U ⟶ V) : (P f).PreservesInjectiveObjects :=
  sheafPushforward_preservesInjectiveObjects f

variable {X Y Z : TopCat.{0}} {f : X ⟶ Y} {g : Y ⟶ Z} {p : X ⟶ Z}

def additiveCochainPushforwardCompReindex (h : f ≫ g = p)
    {K : CochainComplex.Plus (C Z)} {L : CochainComplex.Plus (C Y)} {M : CochainComplex.Plus (C X)}
    (u : K ⟶ (P g).mapCochainComplexPlus.obj L)
    (v : L ⟶ (P f).mapCochainComplexPlus.obj M) :
    K ⟶ (P p).mapCochainComplexPlus.obj M :=
  u ≫ (P g).mapCochainComplexPlus.map v ≫
    (mapCochainComplexPlusCompNatIso (P f) (P g)
      (additivePushforwardComposition f g ≪≫ eqToIso (congrArg (fun a => P a) h))).hom.app M

theorem additiveHypercohomologyAlongPushforward_compReindex (h : f ≫ g = p) (n : ℤ)
    {K : CochainComplex.Plus (C Z)} {L : CochainComplex.Plus (C Y)} {M : CochainComplex.Plus (C X)}
    (u : K ⟶ (P g).mapCochainComplexPlus.obj L)
    (v : L ⟶ (P f).mapCochainComplexPlus.obj M) :
    hypercohomologyAlongPushforward (P p) (Γ Z) (Γ X)
        (sheafPushforwardGlobalSectionsIso p) n (additiveCochainPushforwardCompReindex h u v) =
      hypercohomologyAlongPushforward (P g) (Γ Z) (Γ Y) (sheafPushforwardGlobalSectionsIso g) n u ≫
        hypercohomologyAlongPushforward (P f) (Γ Y) (Γ X) (sheafPushforwardGlobalSectionsIso f) n v := by
  subst p
  have he : additivePushforwardComposition f g ≪≫
      eqToIso (congrArg (fun a => P a) (rfl : f ≫ g = f ≫ g)) =
        additivePushforwardComposition f g := by simp
  unfold additiveCochainPushforwardCompReindex
  rw [he]
  exact additiveHypercohomologyAlongPushforward_comp f g n u v

#print axioms additiveHypercohomologyAlongPushforward_compReindex

end
end MumfordUpstream.LastTermHypercohomologyPushforward
