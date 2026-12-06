import MumfordUpstream.CubicWitnessCompactResidueDerivedGamma

/-! The closed residue of a compact logarithmic lift in the same
derived global sections used for the regular localization triangle. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory TopologicalSpace
open CubicAlgebraicAmbient CubicAlgebraicFormsModel MumfordUpstream.AlgebraicExteriorModuleSheaf
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open MumfordUpstream.PositiveCochainDerivedDirectImage
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3800000
set_option maxRecDepth 15000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev Y := witnessRegularAmbientOver
private abbrev W := schemeComplexPointsFunctor.obj Y
private abbrev D₀ := witnessOriginalRegularOver
private abbrev j := witnessOriginalComplementInRegular
private abbrev i := witnessRegularDivisorInclusion.left.ker.subschemeι
private abbrev hI := witnessOriginalRegularLogBoundary_invertible
private abbrev hU := witnessOriginalRegularLog_disjoint

local instance compactDerivedLiftNonempty : Nonempty Y.left :=
  Nonempty.map witnessRegularDivisorInclusion.left (inferInstance : Nonempty D₀.left)
local instance compactDerivedLiftAmbientIntegral : IsIntegral compactAmbientSchemeOver.left := cubicAmbientScheme_isIntegral
local instance compactDerivedLiftIntegral : IsIntegral Y.left :=
  isIntegral_of_isOpenImmersion witnessRegularAmbientInclusion.left
local instance compactDerivedLiftLogMono (q : ℕ) : Mono (analyticCartierLogOrdinaryTermMap j i hI hU q) :=
  witnessRegularAnalyticLogOrdinary_mono q

private abbrev L := positiveComplex witnessRegularAnalyticLogCochain
private abbrev K := positiveComplex witnessRegularAnalyticClosedCochains

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)
  (hForm : WitnessResidueNormalEquations h₀ h₁ hA hdet D)

private abbrev f := witnessRegularAnalytificationToCompactZariski h₀ h₁ hA hdet D hD
private abbrev P := TopCat.Sheaf.pushforward Ab (f h₀ h₁ hA hdet D hD)
local instance compactDerivedLiftPushZero : (P h₀ h₁ hA hdet D hD).PreservesZeroMorphisms := ⟨by intros; rfl⟩
local instance compactDerivedLiftPushAdd : (P h₀ h₁ hA hdet D hD).Additive := ⟨by intros; rfl⟩
private abbrev A := witnessCompactLogToNativeRegularAnalytic h₀ h₁ hA hdet D hD hForm
private abbrev u := witnessCompactRegularNativeLogHypercohomology h₀ h₁ hA hdet D hD hForm
private abbrev τ := witnessCompactClosedRegularAnalyticRestriction h₀ h₁ hA hdet D hD hForm
private abbrev g := (witnessCompactResidueTwoTermSequence h₀ h₁ hA hdet D hD hForm).g
private abbrev sourceOf {X Y : Ab} (_ : X ⟶ Y) := X

set_option linter.defProp false in
def witnessCompactResidueDerivedGamma_of_square (ρ : L ⟶ K⟦(-1 : ℤ)⟧)
    (hρ : A h₀ h₁ hA hdet D hD hForm ≫ (P h₀ h₁ hA hdet D hD).mapCochainComplexPlus.map ρ =
      g h₀ h₁ hA hdet D hD hForm ≫ τ h₀ h₁ hA hdet D hD hForm)
    (w : sourceOf (u h₀ h₁ hA hdet D hD hForm)) :=
  witnessRegularResidueDerivedGamma_of_closedReadout ρ (u h₀ h₁ hA hdet D hD hForm w)
    (witnessCompactLiftOriginalResidueReadout h₀ h₁ hA hdet D hD hForm w)
    (witnessCompactRegularNativeLogHypercohomology_residue h₀ h₁ hA hdet D hD hForm
      (A h₀ h₁ hA hdet D hD hForm) ρ hρ w)

#print axioms witnessCompactResidueDerivedGamma_of_square

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
