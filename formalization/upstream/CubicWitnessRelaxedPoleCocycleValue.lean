import MumfordUpstream.CubicWitnessNativePoleCommonBetti

/-! The representative integrated on the common complement is exactly the
analytic readout of the relaxed global top section. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open CubicAlgebraicAmbient CubicAlgebraicDivisorGlobal CubicAlgebraicFormsModel
open CubicAlgebraicAnalyticEquations (witnessCoefficients)
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open MumfordUpstream.AlgebraicExteriorModuleSheaf MumfordUpstream.NativeHolomorphicExteriorPullback
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3800000
set_option maxRecDepth 10000

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)

private abbrev C := cubicDivisorToAmbient witnessCoefficients
private abbrev hC := cartierIdealModule_isInvertible C
  (CubicAmbientSimplePoleVanishing.globalCubicCartier witnessCoefficients)
private abbrev V := witnessOriginalAlgebraicComplement
private abbrev U := Open.AffineIsoEvaluation.analyticOpen witnessOriginalComplementOver ⊤
private abbrev p := witnessModificationComplementProjection h₀ h₁ hA hdet D hD
private abbrev J := witnessGlobalAlgebraicStrictInclusion h₀ h₁ hA hdet D hD
private abbrev Cartier {T Z : Scheme.{0}} (i : Z ⟶ T) :=
  OAI.AlgebraicGeometry.Divisors.LineBundles.Cartier.IdealBundle.Cycles.HasRegularPrincipalImageIdeals i

local instance relaxedCocycleOriginalIntegral :
    IsIntegral (Over.mk (V.ι ≫ compactAmbientSchemeOver.hom)).left := witnessOriginalComplementOver_integral
local instance relaxedCocycleOriginalSmooth :
    Smooth (Over.mk (V.ι ≫ compactAmbientSchemeOver.hom)).hom := witnessOriginalComplementOver_smooth

/-- The cocycle on the common complement is the pullback by the actual
map of the global native holomorphic pole form. -/
theorem witnessNativePoleCocycleOnCommonOpen_val
    (hJ : Cartier (J h₀ h₁ hA hdet D hD))
    (u : Γ(witnessRelaxedDoublePoleModule h₀ h₁ hA hdet D hD,⊤)) :
    (holomorphicExteriorToPushforward (p h₀ h₁ hA hdet D hD) 5).val.app (op U)
      (ordinaryDoublePoleGlobalHolomorphic compactAmbientSchemeOver C V
        witnessOriginalAlgebraicComplement_disjoint hC 5
        (witnessRelaxedFiveOriginalNativeSection h₀ h₁ hA hdet D hD hJ u)) =
    (witnessNativePoleCocycleOnCommonOpen h₀ h₁ hA hdet D hD hJ u).val := by
  rfl

#print axioms witnessNativePoleCocycleOnCommonOpen_val

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
