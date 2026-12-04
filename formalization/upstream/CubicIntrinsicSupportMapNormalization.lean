import MumfordUpstream.CubicIntrinsicOddComplement

/-! The intrinsic complex relative map used in the pole argument is the
coefficient extension of the global degree-six map of the positive
normal morphism into the ambient supported complex. -/

namespace MumfordUpstream.CubicIntrinsicOddComplement

open CategoryTheory TopologicalSpace
open MumfordUpstream.CubicAmbientTopology MumfordUpstream.CubicProjectiveTopology
open MumfordUpstream.CubicGeometricSupportBetti MumfordUpstream.CubicIntrinsicIHRelativeDeck
open MumfordUpstream.CubicIntrinsicShiftedImageDeck MumfordUpstream.CubicNormalizedIntrinsicDeck
open MumfordUpstream.CubicSupportDeligneComparison MumfordUpstream.RelativeBettiCoefficientExtension
open MumfordUpstream.CubicAnalyticJets
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open OAI.AlgebraicTopology.Sheaf

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev Γ := FlasqueBoundedBelow.TopCat.IsFlasque.BoundedBelowComplex.globalSectionsFunctor ambientTop

local instance cubicIntrinsicSupportSheafDerived : HasDerivedCategory (ambientTop.Sheaf Ab) := HasDerivedCategory.standard _
local instance cubicIntrinsicSupportAbDerived : HasDerivedCategory Ab := HasDerivedCategory.standard _
local instance cubicIntrinsicSupportGammaAdditive : Γ.Additive where map_add := by intros; rfl

private abbrev D := compactShiftedAdditiveImage
private abbrev S := compactCubicAdditiveSupportModel
private abbrev H := DerivedCategory.Plus.homologyFunctor Ab 6
private abbrev G := Γ.rightDerivedFunctorPlus
private abbrev t := DerivedCategory.Plus.TStructure.t (C := ambientTop.Sheaf Ab)
private abbrev rationalRelative := relativeSingularCohomology (ModuleCat.of ℚ ℚ) ambientTop
  (ambientComplement : Set ambientTop) 6

/-- The ordinary degree-six Betti map of a morphism from the shifted
intersection complex into the full complex with supports. -/
def cubicIntrinsicSupportRationalMap (f : D ⟶ S) : compactWitnessIH4 →ₗ[ℚ] rationalRelative :=
  AddMonoidHom.toRatLinearMap (show compactWitnessIH4 →+ rationalRelative from
    (compactShiftedAdditiveImageH6Iso.inv ≫ H.map (G.map f) ≫
      (compactRelativeBettiToDerivedSupportIso 6).inv).hom)

/-- On complex coefficients the actual relative pole argument uses the
global map of the normalized positive support comparison. -/
theorem compactIntrinsicComplexIH4ToRelative_eq_of_normal_support (f : D ⟶ S)
    (hf : f = compactNormalizedIntrinsicSupportIso.inv ≫ (t.truncLEι 5).app S) :
    compactIntrinsicComplexIH4ToRelative =
      (relativeCohomologyCoefficientMap ℂ ambientTop (ambientComplement : Set ambientTop) 6).comp
        ((cubicIntrinsicSupportRationalMap f).baseChange ℂ) := by
  have hr :
      compactWitnessIH4ToRelative compactIntrinsicIH4RelativeGermKernelEquiv =
        cubicIntrinsicSupportRationalMap f := by
    apply LinearMap.ext
    intro x
    rw [hf]
    exact compactIntrinsicIH4RelativeGermKernelEquiv_apply_val x
  unfold compactIntrinsicComplexIH4ToRelative compactWitnessComplexIH4ToRelative
  rw [show compactWitnessIH4ToRelative compactIntrinsicIH4RelativeGermKernelEquiv = _ from hr]

#print axioms compactIntrinsicComplexIH4ToRelative_eq_of_normal_support

end
end MumfordUpstream.CubicIntrinsicOddComplement
