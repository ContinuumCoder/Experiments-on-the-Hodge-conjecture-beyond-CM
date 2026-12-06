import MumfordUpstream.CubicWitnessNativeResidueSquareReadout
import MumfordUpstream.CubicWitnessCompactResidueDerivedLift

/-! The normalized residue coefficients determine the derived global sections readout. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace HomologicalComplex
open CubicAlgebraicAmbient CubicAlgebraicFormsModel MumfordUpstream.AlgebraicExteriorModuleSheaf
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open MumfordUpstream.PositiveCochainDerivedDirectImage MumfordUpstream.TwoTermResidueSequence
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

private abbrev B := AddCommGrpCat.{0}
private abbrev X := witnessRegularAmbientOver
private abbrev Y := witnessOriginalRegularOver
private abbrev i := witnessRegularDivisorInclusion.left
private abbrev j := witnessOriginalComplementInRegular
private abbrev I := i.ker
private abbrev hI := witnessOriginalRegularLogBoundary_invertible
private abbrev disjoint := witnessOriginalRegularLog_disjoint
private abbrev hD := witnessRegularLogBoundary_disjoint
private abbrev P {A C : TopCat.{0}} (f : A ⟶ C) := TopCat.Sheaf.pushforward B f
local instance derivedCoefficientPushAdd {A C : TopCat.{0}} (f : A ⟶ C) : (P f).Additive :=
  ⟨by intros; rfl⟩
local instance derivedCoefficientPushZero {A C : TopCat.{0}} (f : A ⟶ C) : (P f).PreservesZeroMorphisms :=
  ⟨by intros; rfl⟩
local instance derivedCoefficientNonempty : Nonempty X.left := Nonempty.map i (inferInstance : Nonempty Y.left)
local instance derivedCoefficientCompactIntegral : IsIntegral compactAmbientSchemeOver.left := cubicAmbientScheme_isIntegral
local instance derivedCoefficientAmbientIntegral : IsIntegral X.left :=
  isIntegral_of_isOpenImmersion witnessRegularAmbientInclusion.left
local instance derivedCoefficientMono (q : ℕ) : Mono (analyticCartierLogOrdinaryTermMap j I.subschemeι hI hD q) :=
  witnessRegularAnalyticLogOrdinary_mono q
local instance derivedCoefficientMono' (q : ℕ) : Mono (analyticCartierLogOrdinaryTermMap j I.subschemeι hI disjoint q) :=
  witnessRegularAnalyticLogOrdinary_mono q

private abbrev hd := witnessRegularAnalyticLogDifferential
private abbrev L := witnessRegularAnalyticLogCochains hd
private abbrev K := witnessRegularAnalyticClosedCochains
private abbrev a := witnessRegularAnalyticOrdinaryLogInclusion hd

variable (r : ∀ q : ℕ, L.X (q+1) ⟶ K.X q)
  (hr₀ : L.d 0 1 ≫ r 0 = 0)
  (hr : ∀ q, L.d (q+1) (q+2) ≫ r (q+1) = r q ≫ (-K.d q (q+1)))
  (har : ∀ q, a.f (q+1) ≫ r q = 0)

private abbrev ρ := (witnessRegularAnalyticResidueSequence hd r hr₀ hr har).g

private abbrev equalityRight {T : Type*} {s t : T} (_ : s = t) := t

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hHom : ∀ j i, (D j i).IsHomogeneous 2)
  (hForm : WitnessResidueNormalEquations h₀ h₁ hA hdet D)

private abbrev f := witnessRegularAnalytificationToCompactZariski h₀ h₁ hA hdet D hHom
private abbrev P₀ := P (f h₀ h₁ hA hdet D hHom)
local instance derivedCoefficientPushforwardAdditive : (P₀ h₀ h₁ hA hdet D hHom).Additive :=
  derivedCoefficientPushAdd _
local instance derivedCoefficientPushforwardZero : (P₀ h₀ h₁ hA hdet D hHom).PreservesZeroMorphisms :=
  derivedCoefficientPushZero _
private abbrev hL₄ (h₃ : r 3 = witnessRegularAnalyticResidueNative 3) :=
  witnessCompactResidueLeftCoefficient_four r hr₀ hr har h₀ h₁ hA hdet D hHom hForm h₃
private abbrev hL₅ (h₄ : r 4 = witnessRegularAnalyticResidueNative 4) :=
  witnessCompactResidueLeftCoefficient_five r hr₀ hr har h₀ h₁ hA hdet D hHom hForm h₄
private abbrev hR₄ := witnessCompactResidueRightCoefficient_four h₀ h₁ hA hdet D hHom hForm
private abbrev hR₅ := witnessCompactResidueRightCoefficient_five h₀ h₁ hA hdet D hHom hForm


private abbrev sourceOf {A C : B} (_ : A ⟶ C) := A

set_option linter.defProp false in
def witnessCompactNativeResidueDerivedGamma_of_coefficients
    (hr₃ : r 3 = witnessRegularAnalyticResidueNative 3)
    (hr₄ : r 4 = witnessRegularAnalyticResidueNative 4)
    (hc₃ : equalityRight (hL₄ r hr₀ hr har h₀ h₁ hA hdet D hHom hForm hr₃) =
      equalityRight (hR₄ h₀ h₁ hA hdet D hHom hForm))
    (hc₄ : equalityRight (hL₅ r hr₀ hr har h₀ h₁ hA hdet D hHom hForm hr₄) =
      equalityRight (hR₅ h₀ h₁ hA hdet D hHom hForm))
    (w : sourceOf (witnessCompactRegularNativeLogHypercohomology h₀ h₁ hA hdet D hHom hForm)) :=
  witnessCompactResidueDerivedGamma_of_square h₀ h₁ hA hdet D hHom hForm (ρ r hr₀ hr har)
    (witnessCompactNativeResidueSquare_of_coefficients r hr₀ hr har h₀ h₁ hA hdet D hHom hForm hr₃ hr₄ hc₃ hc₄) w

#print axioms witnessCompactNativeResidueDerivedGamma_of_coefficients

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
