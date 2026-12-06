import MumfordUpstream.HypercohomologyPushforwardComposition
import MumfordUpstream.ComplexSheafPushforwardComparison
import MumfordUpstream.TopologicalCochainPushforward

/-! Composition of derived global readouts on actual topological
direct images of additive sheaves. -/

namespace MumfordUpstream.LastTermHypercohomologyPushforward

open CategoryTheory TopologicalSpace
open Mumford.DeligneIntersectionComplex
open MumfordUpstream.ComplexSheafPushforwardComparison
open MumfordUpstream.TopologicalCochainPushforward
open OAI.AlgebraicGeometry.Comparison.Betti.Sheaf.PushforwardInjective.Cech

noncomputable section
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2300000

private abbrev A := AddCommGrpCat.{0}
private abbrev C (T : TopCat.{0}) := T.Sheaf A
private abbrev Γ (T : TopCat.{0}) := Sheaf.Γ (Opens.grothendieckTopology T) A
private abbrev P {U V : TopCat.{0}} (f : U ⟶ V) := TopCat.Sheaf.pushforward A f

local instance additiveCompositionDerived : HasDerivedCategory.{1} A := HasDerivedCategory.standard _
local instance additiveCompositionSheafDerived (T : TopCat.{0}) : HasDerivedCategory.{1} (C T) :=
  HasDerivedCategory.standard _
local instance additiveCompositionSection (T : TopCat.{0}) : (Γ T).Additive :=
  (constantSheafΓAdj (Opens.grothendieckTopology T) A).right_adjoint_additive
local instance additiveCompositionPushforward {U V : TopCat.{0}} (f : U ⟶ V) : (P f).Additive :=
  ⟨by intros; rfl⟩
local instance additiveCompositionInjective {U V : TopCat.{0}} (f : U ⟶ V) : (P f).PreservesInjectiveObjects :=
  additiveSheafPushforward_preservesInjectiveObjects f

variable {X Y Z : TopCat.{0}} (f : X ⟶ Y) (g : Y ⟶ Z)

private theorem additivePushforwardSectionsIso_composition (M : C X) :
    (Γ Z).map ((additivePushforwardComposition f g).hom.app M) ≫
      (additivePushforwardSectionsIso (f ≫ g)).hom.app M =
    (additivePushforwardSectionsIso g).hom.app ((P f).obj M) ≫ (additivePushforwardSectionsIso f).hom.app M := by
  simp only [additivePushforwardComposition,NatIso.ofComponents_hom_app,Iso.refl_hom,
    Category.id_comp,additivePushforwardSectionsIso,Iso.trans_hom,NatTrans.comp_app,
    Functor.isoWhiskerLeft_hom,Functor.whiskerLeft_app,Iso.symm_hom,Category.assoc]
  simp only [Iso.inv_hom_id_app_assoc]
  change (Γ Z).map (𝟙 ((P (f ≫ g)).obj M)) ≫ _ = _
  rw [(Γ Z).map_id,Category.id_comp]
  rfl

def additiveCochainPushforwardComp {K : CochainComplex.Plus (C Z)} {L : CochainComplex.Plus (C Y)}
    {M : CochainComplex.Plus (C X)} (u : K ⟶ (P g).mapCochainComplexPlus.obj L)
    (v : L ⟶ (P f).mapCochainComplexPlus.obj M) :
    K ⟶ (P (f ≫ g)).mapCochainComplexPlus.obj M :=
  u ≫ (P g).mapCochainComplexPlus.map v ≫
    (mapCochainComplexPlusCompNatIso (P f) (P g) (additivePushforwardComposition f g)).hom.app M

theorem additiveHypercohomologyAlongPushforward_comp (n : ℤ) {K : CochainComplex.Plus (C Z)}
    {L : CochainComplex.Plus (C Y)} {M : CochainComplex.Plus (C X)}
    (u : K ⟶ (P g).mapCochainComplexPlus.obj L) (v : L ⟶ (P f).mapCochainComplexPlus.obj M) :
    hypercohomologyAlongPushforward (P (f ≫ g)) (Γ Z) (Γ X)
        (additivePushforwardSectionsIso (f ≫ g)) n (additiveCochainPushforwardComp f g u v) =
    hypercohomologyAlongPushforward (P g) (Γ Z) (Γ Y) (additivePushforwardSectionsIso g) n u ≫
      hypercohomologyAlongPushforward (P f) (Γ Y) (Γ X) (additivePushforwardSectionsIso f) n v :=
  hypercohomologyAlongPushforward_comp (P f) (P g) (P (f ≫ g)) (Γ Z) (Γ Y) (Γ X)
    (additivePushforwardComposition f g) (additivePushforwardSectionsIso g)
    (additivePushforwardSectionsIso f) (additivePushforwardSectionsIso (f ≫ g))
    (additivePushforwardSectionsIso_composition f g) n u v

#print axioms additiveHypercohomologyAlongPushforward_comp

end
end MumfordUpstream.LastTermHypercohomologyPushforward
