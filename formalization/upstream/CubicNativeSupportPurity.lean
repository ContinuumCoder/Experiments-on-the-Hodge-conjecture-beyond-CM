import MumfordUpstream.AmbientBettiComparison
import MumfordUpstream.CubicInjectiveSupport
import MumfordUpstream.CubicAmbientPointBoundary

/-! # Regular stalks of the native rational support complex -/

namespace MumfordUpstream.CubicNativeSupportPurity

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Mumford.DeligneIntersectionComplex Mumford.DerivedOpenSupport
open Mumford.RationalCoefficientSheaves
open MumfordUpstream.CubicAmbientTopology MumfordUpstream.CubicProjectiveTopology
open MumfordUpstream.CubicInjectiveSupport MumfordUpstream.LocalSupportInjective
open MumfordUpstream.AmbientBettiComparison

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private abbrev Ab := AddCommGrpCat.{0}
private abbrev UQ : ModuleCat.{0} ℚ ⥤ Ab := forget₂ _ _

local instance rationalHasDerived (X : TopCat.{0}) : HasDerivedCategory (RationalSheaves X) :=
  HasDerivedCategory.standard _
local instance additiveHasDerived (X : TopCat.{0}) : HasDerivedCategory (X.Sheaf Ab) :=
  HasDerivedCategory.standard _
local instance addPushforwardAdditive {Y X : TopCat.{0}} (j : Y ⟶ X) :
    (TopCat.Sheaf.pushforward Ab j).Additive where
  map_add := by intros; rfl

private def exactDerivedCohomologyIso {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
    [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (P : DerivedCategory.Plus C) (n : ℤ) :
    (DerivedCategory.Plus.homologyFunctor D n).obj (F.rightDerivedFunctorPlus.obj P) ≅
      F.obj ((DerivedCategory.Plus.homologyFunctor C n).obj P) := by
  let q := DerivedCategory.Plus.Q (C := C)
  let q' := DerivedCategory.Plus.Q (C := D)
  letI := Localization.essSurj q (CochainComplex.Plus.quasiIso C)
  let J := q.objPreimage P
  let L := F.mapCochainComplexPlus.obj J
  let e := q.objObjPreimageIso P
  have hs := isIso_rightDerivedUnit_of_exact F J
  let f : q'.obj L ≅ F.rightDerivedFunctorPlus.obj P :=
    (@asIso _ _ _ _ (F.rightDerivedFunctorPlusUnit.app J) hs) ≪≫ F.rightDerivedFunctorPlus.mapIso e
  exact (DerivedCategory.Plus.homologyFunctor D n).mapIso f.symm ≪≫
    (DerivedCategory.homologyFunctorFactors D n).app L.obj ≪≫ (J.obj.sc n).mapHomologyIso F ≪≫
    F.mapIso ((DerivedCategory.homologyFunctorFactors C n).symm.app J.obj ≪≫
      (DerivedCategory.Plus.homologyFunctor C n).mapIso e)

private abbrev j := ambientComplementInclusion

private abbrev nativeSupportCohomologySheaf (n : ℤ) :=
  (DerivedCategory.Plus.homologyFunctor (RationalSheaves ambientTop) n).obj (rationalSupportSheafComplex j)

private def higherSupportSheafForgetIso (n : ℤ) (hn : 1 < n) :=
  let A := constantRationalComplex ((Opens.toTopCat ambientTop).obj ambientComplement)
  let F := rationalSheafForget ambientTop
  let H := DerivedCategory.Plus.homologyFunctor (ambientTop.Sheaf Ab) (n - 1)
  let P := (TopCat.Sheaf.pushforward Ab j).rightDerivedFunctorPlus
  let e := (rationalSheafForgetDerivedPushforwardIso j).app A ≪≫
    P.mapIso (rightDerivedSingleTransport (rationalSheafForget _) (rationalSheafForgetConstantIso _) 0)
  F.mapIso (localComplementToSupportIso j n hn).symm ≪≫
    (exactDerivedCohomologyIso F (untruncatedDeligneComplex j) (n - 1)).symm ≪≫ H.mapIso e ≪≫
    additiveDirectImageToInjectiveSupportIso ambientTop ambientComplement n hn

/-- The actual rational support stalk on the compact ambient space. -/
abbrev compactWitnessNativeSupportStalk (a : CompactWitness) (n : ℕ) :=
  (rationalStalkFunctor (witnessInclusion a)).obj (nativeSupportCohomologySheaf n)

/-- The ambient complement stalk and the native support stalk agree by the localization boundary. -/
def compactWitnessComplementPointSupportIso (a : CompactWitness) (n : ℕ) (hn : 1 < n) :
    ambientComplementPoint j (n : ℤ) (witnessInclusion a) ≅ compactWitnessNativeSupportStalk a n :=
  (rationalStalkFunctor (X := ambientTop) (witnessInclusion a)).mapIso
    (localComplementToSupportIso j (n : ℤ) (by exact_mod_cast hn))

/-- In degrees at least two, the native rational support stalk is computed by
the actual supported injective resolution. -/
def compactWitnessNativeSupportStalkForgetIso (a : CompactWitness) (n : ℕ) (hn : 1 < n) :
    UQ.obj (compactWitnessNativeSupportStalk a n) ≅ compactWitnessInjectiveSupportStalk a n :=
  rationalStalkForgetIso (witnessInclusion a) (nativeSupportCohomologySheaf n) ≪≫
    (TopCat.Sheaf.forget Ab ambientTop ⋙ TopCat.Presheaf.stalkFunctor Ab (witnessInclusion a)).mapIso
      (higherSupportSheafForgetIso n (by exact_mod_cast hn))

/-- The actual rational support cohomology stalk is one-dimensional at each
regular point in the real normal degree. -/
def compactWitnessNativeSupportStalk_twoIso (a : CompactWitness) (ha : a ∈ compactWitnessRegularOpen) :
    compactWitnessNativeSupportStalk a 2 ≅ ModuleCat.of ℚ ℚ :=
  rationalIsoOfAdditiveIso (compactWitnessNativeSupportStalkForgetIso a 2 (by decide) ≪≫
    compactWitnessInjectiveSupportStalk_twoIso a ha)

/-- All support cohomology stalks above degree two vanish at every regular point. -/
theorem compactWitnessNativeSupportStalk_isZero (a : CompactWitness) (ha : a ∈ compactWitnessRegularOpen)
    (n : ℕ) (hn : 2 < n) : IsZero (compactWitnessNativeSupportStalk a n) := by
  have h := (compactWitnessNativeSupportStalkForgetIso a n (by omega)).isZero_iff.mpr
    (compactWitnessInjectiveSupportStalk_isZero a ha n (by omega))
  exact (IsZero.iff_id_eq_zero _).2 (UQ.map_injective (h.eq_of_src _ _))

#print axioms compactWitnessNativeSupportStalk_twoIso
#print axioms compactWitnessNativeSupportStalk_isZero

end

end MumfordUpstream.CubicNativeSupportPurity
