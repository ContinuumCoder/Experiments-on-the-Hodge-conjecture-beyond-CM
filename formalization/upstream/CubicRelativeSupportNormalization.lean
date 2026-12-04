import MumfordUpstream.CubicNormalSupportSheaf
import MumfordUpstream.LocalSupportInjective
import MumfordUpstream.CubicAmbientSeparation

/-! # Coefficient normalization of the compact cubic's relative cohomology sheaf -/

namespace MumfordUpstream.CubicRelativeSupportNormalization

open CategoryTheory CategoryTheory.Limits TopologicalSpace Set
open Mumford.RationalCoefficientSheaves
open MumfordUpstream.CubicAmbientTopology MumfordUpstream.CubicRelativePurity
open MumfordUpstream.CubicAmbientSeparation
open MumfordUpstream.CubicDivisorLocalOrientation MumfordUpstream.RelativeCohomologyComparison
open MumfordUpstream.LocalSupportInjective
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeOpenSupport
open OAI.AlgebraicTopology.Support.RelativeCohomologySheaf.Singular

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev C := ModuleCat.{0} ℚ
private abbrev Ab := AddCommGrpCat.{0}
private abbrev UQ : C ⥤ Ab := forget₂ _ _
private abbrev UZ : ModuleCat.{0} ℤ ⥤ Ab := forget₂ _ _
private abbrev X := ambientTop
private abbrev Y := Set.range witnessInclusion
private abbrev J := Opens.grothendieckTopology X

local instance : UQ.IsLeftAdjoint :=
  ((ModuleCat.restrictCoextendScalarsAdj (Int.castRingHom ℚ)).comp UZ.asEquivalence.toAdjunction).isLeftAdjoint

local instance : UQ.IsRightAdjoint :=
  (UZ.asEquivalence.symm.toAdjunction.comp (ModuleCat.extendRestrictScalarsAdj (Int.castRingHom ℚ))).isRightAdjoint

/-- Forgetting scalars identifies the relative singular cohomology sheaf
with the pinned additive relative cohomology sheaf. -/
def ambientRelativeCohomologySheafForgetIso (S : Set X) (n : ℕ) :
    (rationalSheafForget X).obj ((presheafToSheaf J C).obj (relativeCohomologyPresheaf Q X Sᶜ n)) ≅
      supportRelativeCohomologySheaf X S n := by
  let P := relativeCohomologyPresheaf Q X Sᶜ n
  let e := (sheafComposeNatIso J UQ (sheafificationAdjunction J C) (sheafificationAdjunction J Ab)).app P
  exact e.symm ≪≫ (presheafToSheaf J Ab).mapIso (supportRelativePresheafIso X S n)

def ambientDivisorCohomologySheafForgetIso (n : ℕ) :
    (rationalSheafForget X).obj (ambientDivisorCohomologySheaf n) ≅ supportRelativeCohomologySheaf X Y n :=
  ambientRelativeCohomologySheafForgetIso Y n

/-- The supported degree-`n` cohomology sheaf of the ambient injective resolution
is the actual local relative rational cohomology sheaf after forgetting scalars. -/
def ambientSupportedCohomologySheafIsoFor (S : Set X) (hS : IsClosed S) (n : ℕ) :=
  (@injectiveSupportCohomologySheafIsoRelative X compactAmbient_t2Space compactAmbient_open_paracompact
    compactAmbient_contractibleOpenBasis S hS n) ≪≫ (ambientRelativeCohomologySheafForgetIso S n).symm

def ambientSupportedCohomologySheafIso (n : ℕ) :=
  ambientSupportedCohomologySheafIsoFor Y witnessInclusion_isClosedEmbedding.isClosed_range n

#print axioms ambientSupportedCohomologySheafIso

end

end MumfordUpstream.CubicRelativeSupportNormalization
