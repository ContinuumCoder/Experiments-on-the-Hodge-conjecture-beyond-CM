import MumfordUpstream.CubicWitnessNativeCompactLogOpenBetti
import MumfordUpstream.CubicWitnessRegularLogGlobalBetti
import MumfordUpstream.CubicWitnessRelaxedDegreeFiveReadoutValue

/-! On the original scheme complement the compact logarithmic lift
has the Betti value of the same pole, in ordinary localization. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory TopologicalSpace
open CubicAlgebraicAmbient CubicAmbientSeparation
open Mumford.CubicPlaneConfiguration
open MumfordUpstream.ComplexSupportInjective MumfordUpstream.AdditiveDerivedGammaEvaluation
open MumfordUpstream.PositiveCochainDerivedDirectImage
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicTopology.Cohomology.Singular OAI.AlgebraicTopology.Cohomology.Singular.ChartLocalContractible
open OAI.AlgebraicTopology.Sheaf

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2900000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev C := ModuleCat.of ℂ ℂ
private abbrev UC : ModuleCat.{0} ℂ ⥤ Ab := forget₂ _ _
private abbrev Y := witnessRegularAmbientOver
private abbrev T := schemeComplexPointsFunctor.obj Y
private abbrev A := T.Sheaf Ab
private abbrev U := witnessRegularLocalizationOpen
private abbrev S := (Opens.toTopCat T).obj U
private abbrev E := FlasqueBoundedBelow.TopCat.IsFlasque.BoundedBelowComplex.globalSectionsFunctor T
local instance compactOpeningDerived : HasDerivedCategory A := HasDerivedCategory.standard _
local instance compactOpeningCoefficientsDerived : HasDerivedCategory Ab := HasDerivedCategory.standard _
local instance compactOpeningEvaluationAdd : E.Additive := ⟨by intros; rfl⟩
local instance compactOpeningAmbientIntegral : IsIntegral compactAmbientSchemeOver.left := cubicAmbientScheme_isIntegral
local instance compactOpeningAmbientNonempty : Nonempty Y.left :=
  Nonempty.map witnessRegularDivisorInclusion.left (inferInstance : Nonempty witnessOriginalRegularOver.left)
local instance compactOpeningRegularIntegral : IsIntegral Y.left := isIntegral_of_isOpenImmersion witnessRegularAmbientInclusion.left
local instance compactOpeningMetric (V : Opens T) : MetrizableSpace ((Opens.toTopCat T).obj V) := by
  let : MetrizableSpace CubicAmbientTopology.CompactAmbient := compactAmbient_metrizableSpace
  let : MetrizableSpace T := witnessRegularAmbientPointHomeomorph.symm.isEmbedding.metrizableSpace
  exact Topology.IsEmbedding.subtypeVal.metrizableSpace
local instance compactOpeningPath (V : Opens T) : LocallyPathConnectedSpace ((Opens.toTopCat T).obj V) :=
  @IsOpen.locallyPathConnectedSpace T _
    (locallyPathConnectedSpace_of_chartedSpace (RegularSmoothness.NativeModel Y) (schemeComplexPoints Y))
    V V.isOpen
local instance compactOpeningContractible (V : Opens T) :
    StronglyLocallyContractibleSpace ((Opens.toTopCat T).obj V) :=
  stronglyLocallyContractibleSpace_opens_of_chartedSpace
    (RegularSmoothness.NativeModel Y) (schemeComplexPoints Y) V

private abbrev H := DerivedCategory.Plus.homologyFunctor Ab 5
private abbrev G := E.rightDerivedFunctorPlus ⋙ H
private abbrev M := (DerivedCategory.Plus.Q (C := A)).obj (positiveComplex witnessRegularAnalyticLogCochain)
private abbrev α := H.map ((derivedGammaEvaluationIso T).hom.app M)
private abbrev π := UC.map (Functor.singularCohomologyPullback C witnessRegularSchemeTopComplementMap 5)
private abbrev β := complexRelativeComplementDerivedReadout T U 5

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)
  (hForm : WitnessResidueNormalEquations h₀ h₁ hA hdet D)

private abbrev x := witnessCompactRegularNativeLogHypercohomology h₀ h₁ hA hdet D hD hForm
private abbrev sourceOf {A B : Ab} (_ : A ⟶ B) := A

theorem witnessCompactRegularLogToLocalization_Betti (w : sourceOf (x h₀ h₁ hA hdet D hD hForm)) :
    G.map witnessRegularLogLocalizationMap (α (x h₀ h₁ hA hdet D hD hForm w)) =
      β (π (witnessCompactLiftOriginalPoleReadout h₀ h₁ hA hdet D hD hForm w)) := by
  let z := x h₀ h₁ hA hdet D hD hForm w
  let hTop := witnessRelaxedActualDegreeFiveReadout h₀ h₁ hA hdet D hD hForm
  have hLog := ConcreteCategory.congr_hom witnessRegularLogGlobal_relativeBetti z
  have hOrdinary := witnessCompactRegularNativeLogHypercohomology_ordinary_Betti h₀ h₁ hA hdet D hD hForm w
  have hPole := witnessStrictFullOriginalBetti_eq_poleReadout h₀ h₁ hA hdet D hD hForm hTop w
  exact hLog.trans (congrArg (fun s => β (π s)) (hOrdinary.trans hPole))

#print axioms witnessCompactRegularLogToLocalization_Betti

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
