import MumfordUpstream.ClosedZariskiHypercohomology
import MumfordUpstream.LastTermHypercohomologyPushforward

/-! Reading cochains into a closed direct image agrees with the
canonical closed-pushforward cohomology isomorphism. -/

namespace MumfordUpstream.ClosedZariskiHypercohomology

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open MumfordUpstream.LastTermHypercohomologyPushforward
open MumfordUpstream.DerivedPushforwardCoefficient
open MumfordUpstream.ZariskiLowDegreeLeray
open Mumford.DeligneIntersectionComplex

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000

private abbrev B := AddCommGrpCat.{0}
private abbrev A (X : TopCat.{0}) := X.Sheaf B
private abbrev Γ (X : TopCat.{0}) := Sheaf.Γ (Opens.grothendieckTopology X) B
private abbrev P {X Y : TopCat.{0}} (f : X ⟶ Y) := TopCat.Sheaf.pushforward B f

local instance closedReadGrpDerived : HasDerivedCategory.{1} B := HasDerivedCategory.standard _
local instance closedReadSheafDerived (X : TopCat.{0}) : HasDerivedCategory.{1} (A X) :=
  HasDerivedCategory.standard _
local instance closedReadΓAdd (X : TopCat.{0}) : (Γ X).Additive :=
  (constantSheafΓAdj (Opens.grothendieckTopology X) B).right_adjoint_additive
local instance closedReadPushAdd {X Y : TopCat.{0}} (f : X ⟶ Y) : (P f).Additive := ⟨by intros; rfl⟩
local instance closedReadPushInj {X Y : TopCat.{0}} (f : X ⟶ Y) : (P f).PreservesInjectiveObjects :=
  sheafPushforward_preservesInjectiveObjects f

private abbrev Q (X : TopCat.{0}) := DerivedCategory.Plus.Q (C := A X)
private abbrev H (n : ℤ) := DerivedCategory.Plus.homologyFunctor B n

theorem closedPushforwardHypercohomologyIso_hom {X Y : TopCat.{0}} (f : X ⟶ Y)
    (hf : Topology.IsClosedEmbedding f) (K : CochainComplex.Plus (A X)) :
    (closedPushforwardHypercohomologyIso f hf K).hom =
      (Γ Y).rightDerivedFunctorPlus.map ((P f).rightDerivedFunctorPlusUnit.app K) ≫
        (derivedPushSectionsIso (P f) (Γ Y) (Γ X) (sheafPushforwardGlobalSectionsIso f)).hom.app ((Q X).obj K) := by
  change
    (Γ Y).rightDerivedFunctorPlus.map ((P f).rightDerivedFunctorPlusUnit.app K) ≫ _ = _
  rfl

theorem closedPushforwardCochainReadout {X Y : TopCat.{0}} (f : X ⟶ Y)
    (hf : Topology.IsClosedEmbedding f) (K : CochainComplex.Plus (A X)) (n : ℤ) :
    hypercohomologyAlongPushforward (P f) (Γ Y) (Γ X) (sheafPushforwardGlobalSectionsIso f) n
      (𝟙 ((P f).mapCochainComplexPlus.obj K)) =
    (H n).map (closedPushforwardHypercohomologyIso f hf K).hom := by
  rw [hypercohomologyAlongPushforward,(Q Y).map_id,Category.id_comp,
    closedPushforwardHypercohomologyIso_hom]

#print axioms closedPushforwardHypercohomologyIso_hom
#print axioms closedPushforwardCochainReadout

end
end MumfordUpstream.ClosedZariskiHypercohomology
