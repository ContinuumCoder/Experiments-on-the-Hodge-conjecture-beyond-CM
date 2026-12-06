import MumfordUpstream.ClosedPushforwardCochainReadout
import MumfordUpstream.HypercohomologyCochainShift
import MumfordUpstream.AdditiveHypercohomologyReindexedComposition

/-! The signed closed residue placement transports restriction in
degree five to ordinary restriction in degree four. -/

namespace MumfordUpstream.ClosedZariskiHypercohomology

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open MumfordUpstream.LastTermHypercohomologyPushforward
open MumfordUpstream.HypercohomologyCochainShift
open MumfordUpstream.ComplexSheafPushforwardComparison
open MumfordUpstream.ZariskiLowDegreeLeray

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000

private abbrev B := AddCommGrpCat.{0}
private abbrev A (X : TopCat.{0}) := X.Sheaf B
private abbrev Γ (X : TopCat.{0}) := Sheaf.Γ (Opens.grothendieckTopology X) B
private abbrev P {X Y : TopCat.{0}} (f : X ⟶ Y) := TopCat.Sheaf.pushforward B f

local instance closedShiftGrpDerived : HasDerivedCategory.{1} B := HasDerivedCategory.standard _
local instance closedShiftSheafDerived (X : TopCat.{0}) : HasDerivedCategory.{1} (A X) :=
  HasDerivedCategory.standard _
local instance closedShiftΓAdd (X : TopCat.{0}) : (Γ X).Additive :=
  (constantSheafΓAdj (Opens.grothendieckTopology X) B).right_adjoint_additive
local instance closedShiftPushAdd {X Y : TopCat.{0}} (f : X ⟶ Y) : (P f).Additive := ⟨by intros; rfl⟩
local instance closedShiftPushInj {X Y : TopCat.{0}} (f : X ⟶ Y) : (P f).PreservesInjectiveObjects :=
  sheafPushforward_preservesInjectiveObjects f

private abbrev Q (X : TopCat.{0}) := DerivedCategory.Plus.Q (C := A X)
private abbrev H (n : ℤ) := DerivedCategory.Plus.homologyFunctor B n
private abbrev HC (X : TopCat.{0}) (n : ℤ) := Q X ⋙ (Γ X).rightDerivedFunctorPlus ⋙ H n
private abbrev Pc {X Y : TopCat.{0}} (f : X ⟶ Y) := (P f).mapCochainComplexPlus

variable {X Y Z : TopCat.{0}} (i : Y ⟶ Z) (j : X ⟶ Y) {p : X ⟶ Z} (hp : j ≫ i = p)
  {K : CochainComplex.Plus (A Y)} {L : CochainComplex.Plus (A X)} {R : CochainComplex.Plus (A Z)}
  (t : ((Pc i).obj K)⟦(-1 : ℤ)⟧ ≅ R) (u : K ⟶ (Pc j).obj L)

def closedShiftedResidueRestriction :
    R ⟶ (Pc p).obj (L⟦(-1 : ℤ)⟧) :=
  t.inv ≫ cochainMapShiftIntoPushforward (P p) (-1)
    (additiveCochainPushforwardCompReindex hp (𝟙 ((Pc i).obj K)) u)

theorem closedShiftedResidueRestriction_readout (hi : Topology.IsClosedEmbedding i) :
    hypercohomologyAlongPushforward (P p) (Γ Z) (Γ X) (sheafPushforwardGlobalSectionsIso p) 5
      (closedShiftedResidueRestriction i j hp t u) ≫
      (hypercohomologyCochainShiftIso (Γ X) (-1) 5 4 (by decide)).hom.app L =
    (HC Z 5).map t.inv ≫
      (hypercohomologyCochainShiftIso (Γ Z) (-1) 5 4 (by decide)).hom.app ((Pc i).obj K) ≫
      (H 4).map (closedPushforwardHypercohomologyIso i hi K).hom ≫
      hypercohomologyAlongPushforward (P j) (Γ Y) (Γ X) (sheafPushforwardGlobalSectionsIso j) 4 u := by
  let v := additiveCochainPushforwardCompReindex hp (𝟙 ((Pc i).obj K)) u
  let w := cochainMapShiftIntoPushforward (P p) (-1) v
  have h₁ := hypercohomologyAlongPushforward_precomp (P p) (Γ Z) (Γ X)
    (sheafPushforwardGlobalSectionsIso p) 5 t.inv w
  have h₂ := hypercohomologyAlongPushforward_shift (P p) (Γ Z) (Γ X)
    (sheafPushforwardGlobalSectionsIso p) (-1) 5 4 (by decide) v
  have h₃ := additiveHypercohomologyAlongPushforward_compReindex hp 4
    (𝟙 ((Pc i).obj K)) u
  change hypercohomologyAlongPushforward (P p) (Γ Z) (Γ X) (sheafPushforwardGlobalSectionsIso p) 5
    (t.inv ≫ w) ≫ _ = _
  rw [h₁,Category.assoc,h₂,h₃,closedPushforwardCochainReadout i hi K 4]

#print axioms closedShiftedResidueRestriction_readout

end
end MumfordUpstream.ClosedZariskiHypercohomology
