import MumfordUpstream.CubicWitnessNativeResidueGamma
import MumfordUpstream.CubicWitnessResidueThomBettiReadout

/-! The compact logarithmic residue in derived global sections. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open CubicAlgebraicAmbient CubicAlgebraicFormsModel MumfordUpstream.AlgebraicExteriorModuleSheaf
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration

noncomputable section
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

private abbrev X := witnessRegularAmbientOver
private abbrev D0 := witnessOriginalRegularOver
private abbrev i := witnessRegularDivisorInclusion.left
private abbrev j := witnessOriginalComplementInRegular
local instance nativeThomGammaCompactIntegral : IsIntegral compactAmbientSchemeOver.left := cubicAmbientScheme_isIntegral
local instance nativeThomGammaRegularNonempty : Nonempty X.left :=
  Nonempty.map i (inferInstance : Nonempty D0.left)

local instance nativeThomGammaRegularIntegral : IsIntegral X.left :=
  isIntegral_of_isOpenImmersion witnessRegularAmbientInclusion.left
private abbrev hI := witnessOriginalRegularLogBoundary_invertible
private abbrev hJ := witnessOriginalRegularLog_disjoint
local instance nativeThomGammaRegularMono (q : ℕ) : Mono (analyticCartierLogOrdinaryTermMap j i.ker.subschemeι hI hJ q) :=
  witnessRegularAnalyticLogOrdinary_mono q

private abbrev hd := witnessRegularAnalyticLogDifferential
private abbrev L := witnessRegularAnalyticLogCochains hd
private abbrev K := witnessRegularAnalyticClosedCochains
private abbrev a := witnessRegularAnalyticOrdinaryLogInclusion hd

variable (r : ∀ q : ℕ, L.X (q+1) ⟶ K.X q)
  (hr₀ : L.d 0 1 ≫ r 0 = 0)
  (hr : ∀ q, L.d (q+1) (q+2) ≫ r (q+1) = r q ≫ (-K.d q (q+1)))
  (har : ∀ q, a.f (q+1) ≫ r q = 0)
  (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hHom : ∀ j i, (D j i).IsHomogeneous 2)
  (hForm : WitnessResidueNormalEquations h₀ h₁ hA hdet D)

private theorem replaceReadout {A B : AddCommGrpCat.{0}} {β β' : A ≅ B} (h : β = β')
    {w : A} {x : B} (e : x = β.hom w) : x = β'.hom w := by
  cases h
  exact e

set_option linter.defProp false in
def witnessCompactNativeResidueDerivedThom
    (hr₃ : r 3 = witnessRegularAnalyticResidueNative 3)
    (hr₄ : r 4 = witnessRegularAnalyticResidueNative 4) w :=
  replaceReadout witnessRegularClosedBetti_eq_shiftedThom
    (witnessCompactNativeResidueDerivedGamma r hr₀ hr har h₀ h₁ hA hdet D hHom hForm hr₃ hr₄ w)

#print axioms witnessCompactNativeResidueDerivedThom

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
