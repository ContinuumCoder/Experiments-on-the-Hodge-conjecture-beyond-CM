import MumfordUpstream.CubicInjectiveOrientationDeck
import MumfordUpstream.AdditiveGlobalDeck
import MumfordUpstream.InvariantOpenSupportQuasiIso

/-! # The geometric deck map on the actual derived support model of the compact cubic -/

namespace MumfordUpstream.CubicAdditiveSupportDeck

open CategoryTheory CategoryTheory.Limits TopologicalSpace HomologicalComplex
open Mumford.DeligneIntersectionComplex
open MumfordUpstream.CubicAmbientTopology MumfordUpstream.CubicSingularOrientationDeck
open MumfordUpstream.SupportedInjectiveCohomologyDeck MumfordUpstream.SingularResolutionDeck
open MumfordUpstream.AdditiveGlobalDeck
open MumfordUpstream.InvariantOpenRelativeBettiDeck MumfordUpstream.InvariantOpenSupportQuasiIso
open OAI.AlgebraicTopology.Sheaf

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev ASh (X : TopCat.{0}) := X.Sheaf Ab
private abbrev X := ambientTop
private abbrev O := ambientComplement
private abbrev E : X ≅ X := TopCat.isoOfHomeo ambientSignHomeomorphism
private abbrev P := TopCat.Sheaf.pushforward Ab E.hom
local instance ambientHasDerived (T : TopCat.{0}) : HasDerivedCategory (ASh T) := HasDerivedCategory.standard _
local instance addDerived : HasDerivedCategory Ab := HasDerivedCategory.standard _
local instance P_additive : P.Additive where map_add := by intros; rfl

private def equiv : ASh X ≌ ASh X :=
  CategoryTheory.Equivalence.mk P (TopCat.Sheaf.pushforward Ab E.inv)
    (eqToIso (congrArg (TopCat.Sheaf.pushforward Ab) E.hom_inv_id.symm))
    (eqToIso (congrArg (TopCat.Sheaf.pushforward Ab) E.inv_hom_id))

local instance : P.IsEquivalence := equiv.isEquivalence_functor
private abbrev Pc := P.mapCochainComplexPlus
private abbrev D := P.rightDerivedFunctorPlus
private abbrev Q := DerivedCategory.Plus.Q (C := ASh X)
private abbrev Γ := FlasqueBoundedBelow.TopCat.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X

private abbrev K (U : Opens X) : CochainComplex.Plus (ASh X) :=
  ⟨supportedInjectiveComplex X U, ⟨0, inferInstance⟩⟩

/-- The proper geometric pullback between the actual supported injective
complexes, with domain and target supports fixed by the deck sign. -/
def compactSupportedInjectiveCochainDeck : K O ⟶ Pc.obj (K O) :=
  invariantOpenSupportedInjectiveDeck E O ambientDeck_preimage_complement

/-- The supported injective pullback is still a quasi-isomorphism after
using the equality of the two compact cubic complements. -/
theorem compactSupportedInjectiveCochainDeck_quasiIso :
    QuasiIso compactSupportedInjectiveCochainDeck.hom :=
  invariantOpenSupportedInjectiveDeck_quasiIso E O ambientDeck_preimage_complement

/-- The actual homeomorphic deck comparison on the derived compact support. -/
def compactAdditiveSupportedDeckIso : Q.obj (K O) ≅ D.obj (Q.obj (K O)) := by
  let a := compactSupportedInjectiveCochainDeck
  let u := P.rightDerivedFunctorPlusUnit.app (K O)
  let : IsIso (Q.map a) :=
    Localization.inverts Q (CochainComplex.Plus.quasiIso _) a compactSupportedInjectiveCochainDeck_quasiIso
  let : IsIso u := isIso_rightDerivedUnit_of_exact P (K O)
  exact asIso (Q.map a ≫ u)

/-- The geometric map of global sections computes the normalized derived
support pullback before taking any cohomology degree. -/
theorem compactAdditiveSupportedDeckIso_global :
    Γ.rightDerivedFunctorPlusUnit.app (K O) ≫ Γ.rightDerivedFunctorPlus.map compactAdditiveSupportedDeckIso.hom ≫
      (additiveDerivedGlobalPushforwardIso E).hom.app (Q.obj (K O)) =
    (DerivedCategory.Plus.Q (C := Ab)).map (Γ.mapCochainComplexPlus.map compactSupportedInjectiveCochainDeck) ≫
      Γ.rightDerivedFunctorPlusUnit.app (K O) :=
  additiveDerivedGlobal_geometricPullback E compactSupportedInjectiveCochainDeck

#print axioms compactAdditiveSupportedDeckIso
#print axioms compactAdditiveSupportedDeckIso_global

end

end MumfordUpstream.CubicAdditiveSupportDeck
