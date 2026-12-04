import MumfordUpstream.CubicIntrinsicSupportMapNormalization

/-! The normalized ordinary Betti realization of the shifted closed
Deligne complex and of the complex with support. -/

namespace MumfordUpstream.IsolatedHypersurfaceBettiSupport

open CategoryTheory TopologicalSpace
open Mumford.DeligneIntersectionComplex Mumford.RationalCoefficientSheaves
open MumfordUpstream.RationalDerivedGlobalRectangle MumfordUpstream.RationalDerivedGlobalScalarDeck
open MumfordUpstream.DerivedExactCohomologyFunctor MumfordUpstream.DerivedCompositeShift
open MumfordUpstream.DerivedGlobalDeckShift MumfordUpstream.InvariantOpenDerivedSupportBetti
open MumfordUpstream.SupportedInjectiveCohomologyDeck
open OAI.AlgebraicTopology.Sheaf
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev C := ModuleCat.{0} ℚ
private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev V : C ⥤ Ab := forget₂ _ _
private abbrev AS (Y : TopCat.{0}) := Y.Sheaf Ab
private abbrev Γ (Y : TopCat.{0}) := FlasqueBoundedBelow.TopCat.IsFlasque.BoundedBelowComplex.globalSectionsFunctor Y

local instance nativeDerivedAdditiveSheaves (Y : TopCat.{0}) :
    HasDerivedCategory (AS Y) := HasDerivedCategory.standard _
local instance nativeDerivedRationalSheaves (Y : TopCat.{0}) :
    HasDerivedCategory (RationalSheaves Y) := HasDerivedCategory.standard _
local instance nativeDerivedAdditiveGroups : HasDerivedCategory Ab := HasDerivedCategory.standard _
local instance nativeDerivedRationalModules : HasDerivedCategory C := HasDerivedCategory.standard _
private abbrev H (n : ℤ) := DerivedCategory.Plus.homologyFunctor Ab n
local instance (priority := 2000) nativeShiftOfRightDerived {A B : Type*}
    [Category A] [Category B] [Abelian A] [Abelian B] [HasDerivedCategory A] [HasDerivedCategory B]
    [EnoughInjectives A] (F : A ⥤ B) [F.Additive] : F.rightDerivedFunctorPlus.CommShift ℤ :=
  standardRightDerivedCommShift F

variable {Y Z R : TopCat.{0}} (i : Z ⟶ Y) (j : R ⟶ Z) (hj : Topology.IsOpenEmbedding j)

private abbrev D (d : ℕ) := (derivedRationalPushforward i).obj (deligneComplex j hj d)
private abbrev forgetRational (W : TopCat.{0}) := (rationalSheafForget W).rightDerivedFunctorPlus
private abbrev G (W : TopCat.{0}) := (Γ W).rightDerivedFunctorPlus

/-- Put the codimension-one Gysin shift on the closed direct image
of the given rational Deligne complex. -/
abbrev shiftedIntersectionComplex (d : ℕ) := ((forgetRational Y).obj (D i j hj d))⟦(-2 : ℤ)⟧

/-- The ambient derived complex with support outside the actual open. -/
abbrev ambientSupportedComplex (O : Opens Y) :=
  (DerivedCategory.Plus.Q (C := AS Y)).obj
    (⟨supportedInjectiveComplex Y O, ⟨0, inferInstance⟩⟩ : CochainComplex.Plus (AS Y))

/-- The shifted direct image recovers the same intrinsic Deligne
intersection cohomology after forgetting scalars. -/
def shiftedIntersectionBettiIso (d : ℕ) (n : ℤ) :
    (H (n + 2)).obj ((G Y).obj (shiftedIntersectionComplex i j hj d)) ≅
      V.obj (rationalIntersectionCohomology j hj d n) := by
  let A := (forgetRational Y).obj (D i j hj d)
  let S := G Y
  let h :=
    (H (n + 2)).mapIso ((S.commShiftIso (-2 : ℤ)).app A) ≪≫
      ((H 0).shiftIso (-2 : ℤ) (n + 2) n (by omega)).app (S.obj A)
  let β := (rationalDerivedGlobalScalarIso Y).app (D i j hj d)
  let ξ := (derivedExactCohomologyNatIso V n).app
    ((derivedRationalGlobalSections Y).obj (D i j hj d))
  let e := (DerivedCategory.Plus.homologyFunctor C n).mapIso
    ((rationalDerivedSectionsImageIso i).app (deligneComplex j hj d))
  exact h ≪≫ ((H n).mapIso β.symm ≪≫ ξ) ≪≫ V.mapIso e

variable [T2Space Y] [∀ W : Opens Y, ParacompactSpace W] (O : Opens Y)
  (hBasis : ∀ (x : Y) (W : Opens Y), x ∈ W →
    ∃ V₀ : Opens Y, x ∈ V₀ ∧ ContractibleSpace V₀ ∧ V₀ ≤ W)

/-- The underlying rational cohomology map of an actual support
morphism between the shifted intrinsic object and ambient support. -/
def supportRationalMap (d n : ℕ)
    (f : shiftedIntersectionComplex i j hj d ⟶ ambientSupportedComplex O) :
    rationalIntersectionCohomology j hj d n →ₗ[ℚ]
      relativeSingularCohomology Q Y (O : Set Y) (n + 2) :=
  AddMonoidHom.toRatLinearMap
    (show rationalIntersectionCohomology j hj d n →+
      relativeSingularCohomology Q Y (O : Set Y) (n + 2) from
      ((shiftedIntersectionBettiIso i j hj d n).inv ≫
        (H ((n + 2 : ℕ) : ℤ)).map ((G Y).map f) ≫
        (relativeBettiDerivedSupportIso Y O (n + 2) hBasis).inv).hom)

open MumfordUpstream.CubicIntrinsicOddComplement
open MumfordUpstream.CubicIntrinsicShiftedImageDeck MumfordUpstream.CubicSupportDeligneComparison
open MumfordUpstream.CubicAmbientTopology MumfordUpstream.CubicAmbientSeparation
open MumfordUpstream.CubicProjectiveTopology MumfordUpstream.CubicRelativePurity

private abbrev witnessInclusionMap : compactWitnessTop ⟶ ambientTop :=
  TopCat.ofHom ⟨witnessInclusion, witnessInclusion_isClosedEmbedding.continuous⟩

local instance witnessAmbientT2 : T2Space ambientTop := compactAmbient_t2Space
local instance witnessAmbientOpenParacompact : ∀ W : Opens ambientTop, ParacompactSpace W :=
  compactAmbient_open_paracompact

/-- The general Betti realization specializes to the comparison used
in the compact witness's fixed pole calculation. -/
theorem compactWitness_supportRationalMap
    (f : compactShiftedAdditiveImage ⟶ compactCubicAdditiveSupportModel) :
    supportRationalMap witnessInclusionMap compactWitnessRegularInclusion
      compactWitnessRegularInclusion_isOpenEmbedding ambientComplement
      compactAmbient_contractibleOpenBasis 4 4 f = cubicIntrinsicSupportRationalMap f := rfl

#print axioms shiftedIntersectionBettiIso
#print axioms compactWitness_supportRationalMap

end
end MumfordUpstream.IsolatedHypersurfaceBettiSupport
