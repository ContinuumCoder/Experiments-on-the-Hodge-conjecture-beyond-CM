import MumfordUpstream.CubicWitnessRegularResidueModule
import MumfordUpstream.AnalyticPrincipalResidueOnChart

/-! The regular cubic residue uses the normalized principal coefficient. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory
open CubicAlgebraicAmbient MumfordUpstream.AlgebraicExteriorModuleSheaf
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
set_option maxRecDepth 14000

private abbrev Y := witnessRegularAmbientOver
private abbrev D := witnessOriginalRegularOver
private abbrev i := witnessRegularDivisorInclusion.left
private abbrev X := analyticResidueDivisorOver i
private abbrev hI := witnessRegularCartier_isInvertible
private abbrev hT := witnessRegularResidueTotal_isInvertible
private abbrev hD := witnessRegularResidueBoundary_isInvertible
private abbrev hE := unitIdeal_isInvertible Y.left
private abbrev hB := witnessRegularCartierResidueBasis
private abbrev hA := witnessRegularAdditionalBasis

local instance regularResidueNormalizationAmbientNonempty : Nonempty Y.left :=
  Nonempty.map i (inferInstance : Nonempty D.left)
local instance regularResidueNormalizationCompactIntegral : IsIntegral compactAmbientSchemeOver.left :=
  cubicAmbientScheme_isIntegral
local instance regularResidueNormalizationAmbientIntegral : IsIntegral Y.left :=
  isIntegral_of_isOpenImmersion witnessRegularAmbientInclusion.left
local instance regularResidueNormalizationComposedSmooth : Smooth (i ≫ Y.hom) :=
  (Over.w witnessRegularDivisorInclusion).symm ▸ (inferInstance : Smooth D.hom)

private theorem integralOverMk {S : Scheme.{0}} (f : S ⟶ complexBase) (h : IsIntegral S) :
    IsIntegral (Over.mk f).left := h
private theorem smoothOverMk {S : Scheme.{0}} (f : S ⟶ complexBase) (h : Smooth f) :
    Smooth (Over.mk f).hom := h

local instance regularResidueNormalizationClosedIntegral : IsIntegral X.left :=
  @integralOverMk D.left (i ≫ Y.hom) (inferInstance : IsIntegral D.left)
local instance regularResidueNormalizationClosedSmooth : Smooth X.hom :=
  @smoothOverMk D.left (i ≫ Y.hom) regularResidueNormalizationComposedSmooth

theorem witnessRegularAnalyticResidueModule_principal (q : ℕ) :
    witnessRegularAnalyticResidueModule q = principalAnalyticCartierResidue i hI hT hD hE hB hA q := by
  unfold witnessRegularAnalyticResidueModule principalAnalyticCartierResidue
  rw [witnessRegularResidueLogCoefficientIso_inv]

#print axioms witnessRegularAnalyticResidueModule_principal

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
