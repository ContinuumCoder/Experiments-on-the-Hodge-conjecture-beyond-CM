import MumfordUpstream.ClosedComplexModulePushforward
import MumfordUpstream.ComplexSheafPushforwardComparison

/-! The closed complex hypercohomology readout uses the same derived
direct image as the ordinary additive comparison. -/

namespace MumfordUpstream.ComplexClosedGlobalNormalization

open CategoryTheory CategoryTheory.Limits TopologicalSpace HomologicalComplex
open Mumford.DeligneIntersectionComplex
open MumfordUpstream.ClosedComplexModulePushforward MumfordUpstream.ComplexSheafPushforwardComparison
open MumfordUpstream.DerivedPushforwardCoefficient
open OAI.AlgebraicGeometry.Comparison.Betti

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000

private abbrev C := ModuleCat.{0} ℂ
private abbrev S (X : TopCat.{0}) := X.Sheaf C
private abbrev G (X : TopCat.{0}) := Sheaf.Γ (Opens.grothendieckTopology X) C
private abbrev P {X Y : TopCat.{0}} (f : X ⟶ Y) := TopCat.Sheaf.pushforward C f

local instance (X : TopCat.{0}) : HasDerivedCategory (S X) := HasDerivedCategory.standard _
local instance : HasDerivedCategory C := HasDerivedCategory.standard _
local instance (X : TopCat.{0}) : (G X).Additive :=
  (constantSheafΓAdj (Opens.grothendieckTopology X) C).right_adjoint_additive
local instance {X Y : TopCat.{0}} (f : X ⟶ Y) : (P f).Additive := ⟨by intros; rfl⟩
local instance {X Y : TopCat.{0}} (f : X ⟶ Y) : (P f).PreservesInjectiveObjects :=
  TopologicalSheafPullback.sheafDirectImageInjectives f

private abbrev Q (X : TopCat.{0}) := DerivedCategory.Plus.Q (C := S X)

theorem closedComplexHypercohomology_hom {X Y : TopCat.{0}} (f : X ⟶ Y)
    (hf : Topology.IsClosedEmbedding f) (K : CochainComplex.Plus (S X)) :
    (closedComplexModulePushforwardHypercohomologyIso f hf K).hom =
      (G Y).rightDerivedFunctorPlus.map ((P f).rightDerivedFunctorPlusUnit.app K) ≫
        (derivedPushSectionsIso (P f) (G Y) (G X) (complexPushforwardSectionsIso f)).hom.app ((Q X).obj K) := by
  simp only [closedComplexModulePushforwardHypercohomologyIso, derivedPushSectionsIso,
    Iso.trans_hom, Iso.app_hom, NatTrans.comp_app, Functor.mapIso_hom, asIso_hom, Category.assoc]
  rfl

theorem closedComplexHypercohomology_map_hom {X Y : TopCat.{0}} (f : X ⟶ Y)
    (hf : Topology.IsClosedEmbedding f) {K : CochainComplex.Plus (S X)}
    {M : CochainComplex.Plus (S Y)} (m : M ⟶ (P f).mapCochainComplexPlus.obj K) :
    (G Y).rightDerivedFunctorPlus.map ((Q Y).map m) ≫
        (closedComplexModulePushforwardHypercohomologyIso f hf K).hom = complexGlobalPushforwardMap f m := by
  rw [closedComplexHypercohomology_hom]
  exact ((G Y).rightDerivedFunctorPlus.map_comp_assoc _ _ _).symm

#print axioms closedComplexHypercohomology_hom
#print axioms closedComplexHypercohomology_map_hom

end
end MumfordUpstream.ComplexClosedGlobalNormalization
