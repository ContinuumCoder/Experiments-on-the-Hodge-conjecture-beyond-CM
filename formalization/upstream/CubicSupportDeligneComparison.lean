import MumfordUpstream.CubicSupportExcision
import MumfordUpstream.CubicRegularSupportedComplex
import MumfordUpstream.DerivedExactTruncation
import MumfordUpstream.AmbientBettiComparison

/-! # The additive supported injective model and the intrinsic rational Deligne complex -/

namespace MumfordUpstream.CubicSupportDeligneComparison

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology
open Mumford.DeligneIntersectionComplex Mumford.RationalCoefficientSheaves
open MumfordUpstream.CubicAmbientTopology MumfordUpstream.CubicProjectiveTopology
open MumfordUpstream.CubicRegularAmbient MumfordUpstream.RationalTopologicalDirectImage
open MumfordUpstream.CubicSupportExcision MumfordUpstream.CubicRegularSupportedComplex
open MumfordUpstream.DerivedExactTruncation
open MumfordUpstream.AmbientBettiComparison
open OAI.AlgebraicTopology.Support OAI.AlgebraicTopology.Sheaf
open OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private abbrev Ab := AddCommGrpCat.{0}
private abbrev QMod := ModuleCat.{0} ℚ
private abbrev UQ : QMod ⥤ Ab := forget₂ _ _
private abbrev ASh (X : TopCat.{0}) := X.Sheaf Ab

local instance rationalHasDerived (X : TopCat.{0}) : HasDerivedCategory (RationalSheaves X) := HasDerivedCategory.standard _
local instance additiveHasDerived (X : TopCat.{0}) : HasDerivedCategory (ASh X) := HasDerivedCategory.standard _
local instance moduleHasDerived : HasDerivedCategory QMod := HasDerivedCategory.standard _
local instance groupHasDerived : HasDerivedCategory Ab := HasDerivedCategory.standard _

local instance rationalPushforwardAdditive {X Y : TopCat.{0}} (f : X ⟶ Y) : (rationalSheafPushforward f).Additive where
  map_add := by intros; apply Sheaf.hom_ext; rfl

local instance additivePushforwardAdditive {X Y : TopCat.{0}} (f : X ⟶ Y) : (TopCat.Sheaf.pushforward Ab f).Additive where
  map_add := by intros; rfl

local instance rationalGammaAdditive (X : TopCat.{0}) : (rationalGlobalSections X).Additive := by
  let T := (sheafSections (Opens.grothendieckTopology X) QMod).obj (Opposite.op (⊤ : Opens X))
  let : T.Additive := ⟨by intros; rfl⟩
  exact Functor.additive_of_iso (rationalGlobalSections_topIso X).symm

private abbrev A := ambientTop
private abbrev U := ambientRegularTop
private abbrev Z := compactWitnessTop
private abbrev S := cubicRegularTop
private abbrev j := compactWitnessRegularInclusion
private abbrev k := ambientRegularOpen.inclusion'
private abbrev i := regularCubicInclusion
private def I : Z ⟶ A := TopCat.ofHom ⟨witnessInclusion, witnessInclusion_isClosedEmbedding.continuous⟩
private abbrev const := constantRationalSheaf S

private abbrev tQ (X : TopCat.{0}) := DerivedCategory.Plus.TStructure.t (C := RationalSheaves X)
private abbrev tAb (X : TopCat.{0}) := DerivedCategory.Plus.TStructure.t (C := ASh X)

private def derivedPushforwardSquare {S U Z A : TopCat.{0}}
    (i : S ⟶ U) (k : U ⟶ A) (j : S ⟶ Z) (I : Z ⟶ A) (hSquare : i ≫ k = j ≫ I) :
    derivedRationalPushforward i ⋙ derivedRationalPushforward k ≅
      derivedRationalPushforward j ⋙ derivedRationalPushforward I := by
  let : (rationalSheafPushforward i).PreservesInjectiveObjects := rationalPushforward_preservesInjectives i
  let : (rationalSheafPushforward j).PreservesInjectiveObjects := rationalPushforward_preservesInjectives j
  exact (rightDerivedCompositionIsoOfPreservesInjectives (rationalSheafPushforward i) (rationalSheafPushforward k)).symm ≪≫
    rightDerivedNatIso (rationalSheafPushforwardCompIso i k ≪≫
      eqToIso (congrArg rationalSheafPushforward hSquare) ≪≫
      (rationalSheafPushforwardCompIso j I).symm) ≪≫
    rightDerivedCompositionIsoOfPreservesInjectives (rationalSheafPushforward j) (rationalSheafPushforward I)

/-- The ambient lower direct image of the regular constants is the closed
direct image of the intrinsic Deligne complex shifted to the normal degree. -/
def rationalDeligneIsoOfRegularSquare {S U Z A : TopCat.{0}}
    (i : S ⟶ U) (k : U ⟶ A) (j : S ⟶ Z) (I : Z ⟶ A)
    (hj : IsOpenEmbedding j) (hi : IsClosedEmbedding i) (hI : IsClosedEmbedding I) (hSquare : i ≫ k = j ≫ I) :
    ((tQ A).truncLE 5).obj ((derivedRationalPushforward k).obj
      ((DerivedCategory.Plus.singleFunctor (RationalSheaves U) 2).obj
        ((rationalSheafPushforward i).obj (constantRationalSheaf S)))) ≅
    (derivedRationalPushforward I).obj ((deligneComplex j hj 4)⟦(-2 : ℤ)⟧) := by
  let F := rationalSheafPushforward i
  let G := rationalSheafPushforward I
  let Gi := rationalClosedPushforward_exact i hi
  let GI := rationalClosedPushforward_exact I hI
  let : PreservesFiniteLimits F := Gi.1
  let : PreservesFiniteColimits F := Gi.2
  let : PreservesFiniteLimits G := GI.1
  let : PreservesFiniteColimits G := GI.2
  let C₀ := constantRationalComplex S
  let C₂ := (DerivedCategory.Plus.singleFunctor (RationalSheaves S) 2).obj (constantRationalSheaf S)
  let R := derivedRationalPushforward j
  let e₀ : C₂ ≅ C₀⟦(-2 : ℤ)⟧ :=
    (((DerivedCategory.Plus.singleFunctors (RationalSheaves S)).shiftIso (-2 : ℤ) 2 0 (by norm_num)).app
      (constantRationalSheaf S)).symm
  let e₁ := rightDerivedSingleTransport F (Iso.refl (F.obj (constantRationalSheaf S))) 2
  let e₂ := rightDerivedExactTruncLEIso G (R.obj C₂) 5
  let e₃ := R.mapIso e₀ ≪≫ (R.commShiftIso (-2 : ℤ)).app C₀
  let e₄ := lowerTruncationShiftIso (R.obj C₀) 3 (-2) 5 (by norm_num)
  exact ((tQ A).truncLE 5).mapIso ((derivedRationalPushforward k).mapIso e₁.symm ≪≫
      (derivedPushforwardSquare i k j I hSquare).app C₂) ≪≫ e₂.symm ≪≫
    G.rightDerivedFunctorPlus.mapIso (((tQ Z).truncLE 5).mapIso e₃ ≪≫ e₄.symm)

/-- The regular-square comparison for the compact witness. -/
def rationalOpenSupportDeligneIso :
    ((tQ A).truncLE 5).obj ((derivedRationalPushforward k).obj
      ((DerivedCategory.Plus.singleFunctor (RationalSheaves U) 2).obj ((rationalSheafPushforward i).obj const))) ≅
    (derivedRationalPushforward I).obj (compactWitnessDeligneComplex⟦(-2 : ℤ)⟧) :=
  rationalDeligneIsoOfRegularSquare i k j I compactWitnessRegularInclusion_isOpenEmbedding
    regularCubicInclusion_isClosedEmbedding witnessInclusion_isClosedEmbedding regularCubicInclusion_square

private abbrev resolution := SingularFlasqueModel.Singular.rationalConstantInjectiveComplex A
private abbrev K : CochainComplex.Plus (ASh A) := ⟨resolution, ⟨0, inferInstance⟩⟩

/-- The actual supported injective model, before imposing lower truncation or taking sections. -/
abbrev compactCubicAdditiveSupportModel : DerivedCategory.Plus (ASh A) :=
  DerivedCategory.Plus.Q.obj ((sheafSectionsSupportedOutside A ambientComplement).mapCochainComplexPlus.obj K)

/-- The truncated additive supported injective model equals the underlying additive
complex of the closed direct image of the intrinsic rational Deligne complex, shifted
into the real normal degree. -/
def compactCubicAdditiveModelDeligneIso :
    ((tAb A).truncLE 5).obj compactCubicAdditiveSupportModel ≅
      (rationalSheafForget A).rightDerivedFunctorPlus.obj
        ((derivedRationalPushforward I).obj (compactWitnessDeligneComplex⟦(-2 : ℤ)⟧)) := by
  let F := rationalSheafForget A
  let G := rationalSheafForget U
  let T := (DerivedCategory.Plus.singleFunctor (RationalSheaves U) 2).obj ((rationalSheafPushforward i).obj const)
  let Q := (TopCat.Sheaf.pushforward Ab k).rightDerivedFunctorPlus
  let e := (rationalSheafForgetPushforwardIso i).app const ≪≫
    (TopCat.Sheaf.pushforward Ab i).mapIso (rationalSheafForgetConstantIso S)
  let e₀ := rightDerivedSingleTransport G e 2
  let e₁ := (rationalSheafForgetDerivedPushforwardIso k).app T
  let e₂ := rightDerivedExactTruncLEIso F ((derivedRationalPushforward k).obj T) 5
  exact compactCubicSupportExcisionIso ≪≫ ((tAb A).truncLE 5).mapIso
    (Q.mapIso (compactCubicRegularSupportedComplexIso ≪≫ e₀.symm) ≪≫ e₁.symm) ≪≫
    e₂.symm ≪≫ F.rightDerivedFunctorPlus.mapIso rationalOpenSupportDeligneIso

def derivedSectionsPushforwardIso {X Y : TopCat.{0}} (f : X ⟶ Y) :
    derivedRationalPushforward f ⋙ derivedRationalGlobalSections Y ≅ derivedRationalGlobalSections X := by
  let : (rationalSheafPushforward f).PreservesInjectiveObjects := rationalPushforward_preservesInjectives f
  exact (rightDerivedCompositionIsoOfPreservesInjectives (rationalSheafPushforward f) (rationalGlobalSections Y)).symm ≪≫
    rightDerivedNatIso (rationalGlobalSections_pushforwardIso f)

private abbrev additiveDerivedGlobal (X : TopCat.{0}) :=
  (OAI.AlgebraicTopology.Sheaf.FlasqueBoundedBelow.TopCat.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X).rightDerivedFunctorPlus

/-- Degree-six hypercohomology of the truncated supported injective model is
the intrinsic degree-four rational intersection cohomology, viewed as an additive group. -/
def compactCubicModelHypercohomologyDeligneIso :
    (DerivedCategory.Plus.homologyFunctor Ab 6).obj ((additiveDerivedGlobal A).obj
      (((tAb A).truncLE 5).obj compactCubicAdditiveSupportModel)) ≅
      UQ.obj (rationalIntersectionCohomology j compactWitnessRegularInclusion_isOpenEmbedding 4 4) := by
  let L := compactWitnessDeligneComplex
  let B := (derivedRationalPushforward I).obj (L⟦(-2 : ℤ)⟧)
  let D := (rationalGlobalSections Z).rightDerivedFunctorPlus
  let H := DerivedCategory.Plus.homologyFunctor Ab 6
  let e := (additiveDerivedGlobal A).mapIso compactCubicAdditiveModelDeligneIso ≪≫
    ((forgetDerivedGammaIso A).app B).symm ≪≫ UQ.rightDerivedFunctorPlus.mapIso
      ((derivedSectionsPushforwardIso I).app (L⟦(-2 : ℤ)⟧) ≪≫
        (((rationalGlobalSections Z).rightDerivedFunctorPlus).commShiftIso (-2 : ℤ)).app L)
  exact H.mapIso e ≪≫ exactDerivedCohomologyIso UQ ((D.obj L)⟦(-2 : ℤ)⟧) 6 ≪≫ UQ.mapIso
    (((DerivedCategory.Plus.homologyFunctor QMod 0).shiftIso (-2 : ℤ) 6 4 (by norm_num)).app (D.obj L))

#print axioms rationalOpenSupportDeligneIso
#print axioms rationalDeligneIsoOfRegularSquare
#print axioms compactCubicAdditiveModelDeligneIso
#print axioms compactCubicModelHypercohomologyDeligneIso

end

end MumfordUpstream.CubicSupportDeligneComparison
