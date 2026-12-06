import MumfordUpstream.AnalyticNativeResidueScalar
import MumfordUpstream.ClosedResidueCochainScalar

/-! The literal regular cubic residue map preserves its complex scalar. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory
open CubicAlgebraicAmbient MumfordUpstream.AlgebraicExteriorModuleSheaf
open OAI.AlgebraicGeometry.Comparison.Betti OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option maxHeartbeats 0
set_option maxRecDepth 12000

private abbrev Y := witnessRegularAmbientOver
private abbrev D := witnessOriginalRegularOver
private abbrev i := witnessRegularDivisorInclusion
local instance nativeResidueScalarAmbientNonempty : Nonempty Y.left := Nonempty.map i.left (inferInstance : Nonempty D.left)
local instance nativeResidueScalarAmbientCompactIntegral : IsIntegral compactAmbientSchemeOver.left := cubicAmbientScheme_isIntegral
local instance nativeResidueScalarAmbientIntegral : IsIntegral Y.left := isIntegral_of_isOpenImmersion witnessRegularAmbientInclusion.left

theorem witnessRegularAnalyticResidueNative_scalar (q : ℕ) (s : ℂ) :
    analyticCartierLogScalarTerm i.left.ker.subschemeι witnessRegularCartier_isInvertible (q+1) s ≫
        witnessRegularAnalyticResidueNative q =
      witnessRegularAnalyticResidueNative q ≫ (witnessRegularAnalyticClosedScalar s).f q := by
  unfold witnessRegularAnalyticResidueNative
  exact analyticNativeResidue_scalar i i.left.ker.subschemeι witnessRegularCartier_isInvertible q s
    (ρ := witnessRegularAnalyticResidueModule q) (r := witnessRegularAnalyticResidue q)
    (witnessRegularAnalyticResidue_module q)

#print axioms witnessRegularAnalyticResidueNative_scalar

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
