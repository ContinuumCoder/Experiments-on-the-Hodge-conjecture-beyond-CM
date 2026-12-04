import MumfordUpstream.NativeSupportInjectiveModel
import MumfordUpstream.CubicSupportDeligneComparison
import MumfordUpstream.CubicSupportPointKernel

/-! # The intrinsic rational intersection cohomology is the ambient support-to-point kernel -/

namespace MumfordUpstream.CubicNativeIHPointKernel

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Mumford.DeligneIntersectionComplex Mumford.DerivedOpenSupport
open MumfordUpstream.CubicAmbientTopology MumfordUpstream.CubicProjectiveTopology
open MumfordUpstream.CubicSupportDeligneComparison MumfordUpstream.NativeSupportInjectiveModel
open MumfordUpstream.AmbientBettiComparison MumfordUpstream.DerivedExactTruncation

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

private abbrev A := ambientTop
private abbrev K := rationalSupportTruncation ambientComplementInclusion 6
private abbrev IH := rationalIntersectionCohomology compactWitnessRegularInclusion
  compactWitnessRegularInclusion_isOpenEmbedding 4 4

private abbrev addGlobal :=
  (OAI.AlgebraicTopology.Sheaf.FlasqueBoundedBelow.TopCat.IsFlasque.BoundedBelowComplex.globalSectionsFunctor A).rightDerivedFunctorPlus

/-- The actual rational intersection cohomology in degree four is the
hypercohomology in degree six of the native rational truncated support complex. -/
def compactCubicIH4NativeSupportTruncationIso : IH ≅ (rationalHypercohomology A 6).obj K := by
  let H := DerivedCategory.Plus.homologyFunctor Ab 6
  let e := rationalSupportTruncationInjectiveModelForgetIso A ambientComplement 6
  let r := exactDerivedCohomologyIso UQ ((derivedRationalGlobalSections A).obj K) 6
  exact rationalIsoOfAdditiveIso (compactCubicModelHypercohomologyDeligneIso.symm ≪≫
    H.mapIso (addGlobal.mapIso e.symm ≪≫ ((forgetDerivedGammaIso A).app K).symm) ≪≫ r)

/-- The intrinsic degree-four rational intersection cohomology of the compact cubic
identifies with the kernel of the actual support-to-two-points map. -/
def compactCubicIH4AmbientPointKernelEquiv : IH ≃ₗ[ℚ] compactWitnessSupportToAmbientPoints.ker :=
  compactCubicIH4NativeSupportTruncationIso.toLinearEquiv.trans compactWitnessSupportTruncationPointKernelEquiv

#print axioms compactCubicIH4AmbientPointKernelEquiv

end

end MumfordUpstream.CubicNativeIHPointKernel
