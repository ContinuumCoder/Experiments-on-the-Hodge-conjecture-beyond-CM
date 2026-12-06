import MumfordUpstream.ClosedOpenCanonicalStructure
import MumfordUpstream.CubicWitnessRegularClosedSchemeNormalization
/-! Closed-open coefficient normalization for the actual regular square
of the cubic. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory TopologicalSpace HomologicalComplex
open CubicAlgebraicAmbient CubicAlgebraicFormsModel MumfordUpstream.AlgebraicExteriorModuleSheaf
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5700000
set_option maxRecDepth 15500

private abbrev X := witnessRegularAmbientOver
private abbrev D₁ := witnessOriginalRegularOver
private abbrev j₁ := witnessRegularDivisorInclusion

local instance canonicalClosedSchemeNonempty : Nonempty X.left :=
  Nonempty.map j₁.left (inferInstance : Nonempty D₁.left)
local instance canonicalClosedSchemeAmbientIntegral : IsIntegral compactAmbientSchemeOver.left := cubicAmbientScheme_isIntegral
local instance canonicalClosedSchemeIntegral : IsIntegral X.left :=
  isIntegral_of_isOpenImmersion witnessRegularAmbientInclusion.left

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)

private abbrev Y : Over complexBase := Over.mk (witnessModificationStructure h₀ h₁ hA hdet D hD)
private abbrev f := witnessRegularAmbientToModification h₀ h₁ hA hdet D hD
private abbrev i := witnessGlobalAlgebraicStrictInclusion h₀ h₁ hA hdet D hD
private abbrev u := witnessOriginalRegularInStrict h₀ h₁ hA hdet D hD
private abbrev hS := witnessOriginalRegularDivisorSquare h₀ h₁ hA hdet D hD
private abbrev hI := witnessStrictBoundaryIdeal_isInvertible h₀ h₁ hA hdet D hD
private abbrev hU := witnessStrictBoundary_disjoint_originalRegular h₀ h₁ hA hdet D hD

set_option linter.defProp false in
def witnessCompactRegularClosedCoefficient_transportCanonical (q : ℕ) :=
  closedOpenAnalyticLogOrdinaryCoefficient_canonicalStructure (f h₀ h₁ hA hdet D hD)
    (i h₀ h₁ hA hdet D hD) j₁ (u h₀ h₁ hA hdet D hD) (hS h₀ h₁ hA hdet D hD)
    (hI h₀ h₁ hA hdet D hD) (hU h₀ h₁ hA hdet D hD) q
    (witnessRegularClosedAnalyticPath h₀ h₁ hA hdet D hD)

#print axioms witnessCompactRegularClosedCoefficient_transportCanonical

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
