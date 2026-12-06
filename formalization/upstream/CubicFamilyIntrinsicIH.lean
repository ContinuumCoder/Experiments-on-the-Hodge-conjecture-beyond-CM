import MumfordUpstream.CubicFamilySupportComplex
import MumfordUpstream.NativeSupportInjectiveModel

/-! The intrinsic rational intersection cohomology of the moving cubic
is the kernel of the actual ambient support maps at its two singular points. -/

namespace MumfordUpstream.CubicAmbientTopology

open CategoryTheory CategoryTheory.Limits TopologicalSpace Set
open Mumford.CubicPlaneConfiguration Mumford.DeligneIntersectionComplex Mumford.DerivedOpenSupport
open Mumford.RationalCoefficientSheaves
open MumfordUpstream.AmbientBettiComparison MumfordUpstream.DerivedExactTruncation
open MumfordUpstream.CubicSupportExcision MumfordUpstream.CubicSupportDeligneComparison
open MumfordUpstream.RationalTopologicalDirectImage MumfordUpstream.NativeSupportInjectiveModel

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev QMod := ModuleCat.{0} ℚ
private abbrev UQ : QMod ⥤ Ab := forget₂ _ _
private abbrev ASh (X : TopCat.{0}) := X.Sheaf Ab

local instance familyIHRationalHasDerived (X : TopCat.{0}) : HasDerivedCategory (RationalSheaves X) := HasDerivedCategory.standard _
local instance familyIHAdditiveHasDerived (X : TopCat.{0}) : HasDerivedCategory (ASh X) := HasDerivedCategory.standard _
local instance familyIHRationalAmbientDerived : HasDerivedCategory (RationalSheaves ambientTop) :=
  HasDerivedCategory.standard _
local instance familyIHAdditiveAmbientDerived : HasDerivedCategory (ASh ambientTop) :=
  HasDerivedCategory.standard _
local instance familyIHModuleHasDerived : HasDerivedCategory QMod := HasDerivedCategory.standard _
local instance familyIHGroupHasDerived : HasDerivedCategory Ab := HasDerivedCategory.standard _
local instance familyIHPushforwardAdditive {X Y : TopCat.{0}} (j : X ⟶ Y) : (TopCat.Sheaf.pushforward Ab j).Additive where
  map_add := by intros; rfl
local instance familyIHForgetAdditive (X : TopCat.{0}) : (rationalSheafForget X).Additive where
  map_add := by intros; rfl
local instance familyIHAmbientForgetAdditive : (rationalSheafForget ambientTop).Additive where
  map_add := by intros; rfl
local instance familyIHGlobalAdditive (X : TopCat.{0}) : (rationalGlobalSections X).Additive := by
  let T := (sheafSections (Opens.grothendieckTopology X) QMod).obj (Opposite.op (⊤ : Opens X))
  let : T.Additive := ⟨by intros; rfl⟩
  exact Functor.additive_of_iso (rationalGlobalSections_topIso X).symm

local instance familyIHAdditiveGlobal (X : TopCat.{0}) :
    (OAI.AlgebraicTopology.Sheaf.FlasqueBoundedBelow.TopCat.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X).Additive :=
  OAI.AlgebraicTopology.Sheaf.FlasqueBoundedBelow.TopCat.IsFlasque.BoundedBelowComplex.globalSectionsFunctor_additive

private abbrev addGlobal (X : TopCat.{0}) :=
  (OAI.AlgebraicTopology.Sheaf.FlasqueBoundedBelow.TopCat.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X).rightDerivedFunctorPlus

variable (q : CubicPlaneParameter)
variable (hJ : cubicProjectiveJacobianLocus (coefficients q.rows q.2) = range (movingSectionAmbientPoint q.rows q.2))

theorem cubicFamilyComplement_le_regular (h : range (movingSectionAmbientPoint q.rows q.2) ⊆
    cubicAnalyticLocus (coefficients q.rows q.2)) : cubicFamilyComplement q ≤ cubicFamilyAmbientRegular q := by
  intro x hx hy
  exact hx ((cubicFamilyClosedInclusion_range q).symm ▸ h hy)

include hJ in
private theorem sectionRange_subset_cubic : range (movingSectionAmbientPoint q.rows q.2) ⊆
    cubicAnalyticLocus (coefficients q.rows q.2) := by
  rw [← hJ]
  intro x hx a ha
  exact ((mem_cubicProjectiveJacobianLocus (coefficients q.rows q.2) x).mp hx a ha).1

def cubicFamilyAdditiveSupportDeligneIso :
    (DerivedCategory.Plus.TStructure.t.truncLE 5).obj (supportedInjectiveModel ambientTop (cubicFamilyComplement q)) ≅
      (rationalSheafForget ambientTop).rightDerivedFunctorPlus.obj
        ((derivedRationalPushforward (cubicFamilyClosedInclusion q)).obj
          ((deligneComplex (cubicFamilyOpenInclusion q) (cubicFamilyOpenInclusion_isOpenEmbedding q) 4)⟦(-2 : ℤ)⟧)) := by
  let A := ambientTop
  let U := cubicFamilyAmbientRegularTop q
  let W := cubicFamilyRegularTop q
  let : HasDerivedCategory (RationalSheaves A) := HasDerivedCategory.standard _
  let : HasDerivedCategory (ASh A) := HasDerivedCategory.standard _
  let : HasDerivedCategory (RationalSheaves U) := HasDerivedCategory.standard _
  let : HasDerivedCategory (ASh U) := HasDerivedCategory.standard _
  let i := cubicFamilyRegularClosedInclusion q
  let k := (cubicFamilyAmbientRegular q).inclusion'
  let : (TopCat.Sheaf.pushforward Ab k).Additive := ⟨by intros; rfl⟩
  let R := (TopCat.Sheaf.pushforward Ab k).rightDerivedFunctorPlus
  let F := rationalSheafForget A
  let G := rationalSheafForget U
  let : F.Additive := ⟨by intros; rfl⟩
  let : G.Additive := ⟨by intros; rfl⟩
  let : F.IsRightAdjoint := rationalSheafForgetRightAdjoint A
  let : F.IsLeftAdjoint := rationalSheafForgetLeftAdjoint A
  let T := (DerivedCategory.Plus.singleFunctor (RationalSheaves U) 2).obj ((rationalSheafPushforward i).obj (constantRationalSheaf W))
  let e := (rationalSheafForgetPushforwardIso i).app (constantRationalSheaf W) ≪≫
    (TopCat.Sheaf.pushforward Ab i).mapIso (rationalSheafForgetConstantIso W)
  let e₀ := rightDerivedSingleTransport G e 2
  let e₁ := (rationalSheafForgetDerivedPushforwardIso k).app T
  let e₂ := rightDerivedExactTruncLEIso F ((derivedRationalPushforward k).obj T) 5
  let ex := finiteSupportExcisionIso (range (movingSectionAmbientPoint q.rows q.2)) (finite_range _)
    (cubicFamilyComplement q) (cubicFamilyComplement_le_regular q (sectionRange_subset_cubic q hJ))
  let regular := cubicFamilyRegularSupportedComplexIso q (le_of_eq hJ)
  exact ex ≪≫ (DerivedCategory.Plus.TStructure.t.truncLE 5).mapIso (R.mapIso (regular ≪≫ e₀.symm) ≪≫ e₁.symm) ≪≫
    e₂.symm ≪≫ F.rightDerivedFunctorPlus.mapIso (cubicFamilyRegularDeligneIso q)

/-- The same actual supported injective model computes intrinsic
intersection cohomology after forgetting rational scalars. -/
def cubicFamilyAdditiveLowerSupportIH4Iso :
    (DerivedCategory.Plus.homologyFunctor Ab 6).obj ((addGlobal ambientTop).obj
      ((DerivedCategory.Plus.TStructure.t.truncLE 5).obj (supportedInjectiveModel ambientTop (cubicFamilyComplement q)))) ≅
      UQ.obj (cubicFamilyIntersectionCohomology q 4) := by
  let A := ambientTop
  let Z := cubicFamilyTop q
  let : HasDerivedCategory (RationalSheaves A) := HasDerivedCategory.standard _
  let : HasDerivedCategory (ASh A) := HasDerivedCategory.standard _
  let : HasDerivedCategory (RationalSheaves Z) := HasDerivedCategory.standard _
  let I := cubicFamilyClosedInclusion q
  let L := deligneComplex (cubicFamilyOpenInclusion q) (cubicFamilyOpenInclusion_isOpenEmbedding q) 4
  let B := (derivedRationalPushforward I).obj (L⟦(-2 : ℤ)⟧)
  let D := derivedRationalGlobalSections Z
  let : D.CommShift ℤ := by dsimp [D,derivedRationalGlobalSections]; infer_instance
  let H := DerivedCategory.Plus.homologyFunctor Ab 6
  let f := (addGlobal A).mapIso (cubicFamilyAdditiveSupportDeligneIso q hJ) ≪≫
    ((forgetDerivedGammaIso A).app B).symm ≪≫ UQ.rightDerivedFunctorPlus.mapIso
      ((derivedSectionsPushforwardIso I).app (L⟦(-2 : ℤ)⟧) ≪≫ (D.commShiftIso (-2 : ℤ)).app L)
  exact H.mapIso f ≪≫ exactDerivedCohomologyIso UQ ((D.obj L)⟦(-2 : ℤ)⟧) 6 ≪≫
    UQ.mapIso (((DerivedCategory.Plus.homologyFunctor QMod 0).shiftIso (-2 : ℤ) 6 4 (by norm_num)).app (D.obj L))

/-- Actual intersection cohomology in degree four is computed by the
degree-six lower truncated support complex in the ambient bundle. -/
def cubicFamilyIH4SupportTruncationIso : cubicFamilyIntersectionCohomology q 4 ≅
    (rationalHypercohomology ambientTop 6).obj (rationalSupportTruncation (cubicFamilyComplementInclusion q) 6) := by
  let A := ambientTop
  let H := DerivedCategory.Plus.homologyFunctor Ab 6
  let K := rationalSupportTruncation (cubicFamilyComplementInclusion q) 6
  let e := rationalSupportTruncationInjectiveModelForgetIso A (cubicFamilyComplement q) 6
  let r := exactDerivedCohomologyIso UQ ((derivedRationalGlobalSections A).obj K) 6
  exact rationalIsoOfAdditiveIso ((cubicFamilyAdditiveLowerSupportIH4Iso q hJ).symm ≪≫
    H.mapIso ((addGlobal A).mapIso e.symm ≪≫ ((forgetDerivedGammaIso A).app K).symm) ≪≫ r)

/-- The moving cubic's rational IH is computed by the joint kernel of the
actual degree-six maps from ambient support to the two relative germs. -/
def cubicFamilyIH4PointKernelEquiv : cubicFamilyIntersectionCohomology q 4 ≃ₗ[ℚ]
    (LinearMap.pi fun j => (supportCohomologyToAmbientPoint (cubicFamilyComplementInclusion q)
      (cubicFamilyComplementInclusion_isOpenEmbedding q) 6 (by decide) (movingSectionAmbientPoint q.rows q.2 j)).hom).ker :=
  (cubicFamilyIH4SupportTruncationIso q hJ).toLinearEquiv.trans (cubicFamilySupportTruncationPointKernelEquiv q (le_of_eq hJ))

#print axioms cubicFamilyIH4SupportTruncationIso
#print axioms cubicFamilyAdditiveLowerSupportIH4Iso
#print axioms cubicFamilyIH4PointKernelEquiv

end

end MumfordUpstream.CubicAmbientTopology
