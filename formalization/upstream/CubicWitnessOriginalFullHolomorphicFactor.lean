import MumfordUpstream.CubicWitnessRegularAnalyticSquare
import MumfordUpstream.NativeHolomorphicModuleForgetPullback

/-! Passing through the analytic top open and its inverse projection
is the native scheme pullback on the original full complement. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory TopologicalSpace
open CubicAlgebraicFormsModel
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open MumfordUpstream.NativeHolomorphicSheafPullback MumfordUpstream.NativeHolomorphicExteriorPullback
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open scoped Manifold ContDiff

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3500000
set_option maxRecDepth 12000

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)

private abbrev U := witnessModificationComplementOver h₀ h₁ hA hdet D hD
private abbrev p := witnessModificationComplementProjection h₀ h₁ hA hdet D hD
private abbrev g := witnessOriginalFullToCommonTop h₀ h₁ hA hdet D hD
private abbrev hg := witnessOriginalFullToCommonTop_holomorphic h₀ h₁ hA hdet D hD
private abbrev W := Open.AffineIsoEvaluation.analyticOpen (U h₀ h₁ hA hdet D hD) ⊤
private abbrev R := RegularSmoothness.NativeModel (U h₀ h₁ hA hdet D hD)
private abbrev s := (Subtype.val : W h₀ h₁ hA hdet D hD → schemeComplexPoints (U h₀ h₁ hA hdet D hD))
private theorem hs :
    ContMDiff 𝓘(ℂ,R h₀ h₁ hA hdet D hD) 𝓘(ℂ,R h₀ h₁ hA hdet D hD) ∞ (s h₀ h₁ hA hdet D hD) :=
  contMDiff_subtype_val

private abbrev v := schemeComplexPoints.map (inv (p h₀ h₁ hA hdet D hD))
private abbrev hv := OAI.AlgebraicGeometry.ComplexPoints.Analytic.IntrinsicSmoothSchemeMaps.contMDiff_nativeScheme_map
  (inv (p h₀ h₁ hA hdet D hD)) ∞
private abbrev P {S T : TopCat.{0}} (f : S ⟶ T) := TopCat.Sheaf.pushforward (ModuleCat.{0} ℂ) f

theorem witnessOriginalFullHolomorphicPullback_factor (q : ℕ) :
    (holomorphicSheafDirectPullback (v h₀ h₁ hA hdet D hD) (hv h₀ h₁ hA hdet D hD)).f q =
      (holomorphicSheafDirectPullback (s h₀ h₁ hA hdet D hD) (hs h₀ h₁ hA hdet D hD)).f q ≫
        (P (holomorphicTopHom (s h₀ h₁ hA hdet D hD) (hs h₀ h₁ hA hdet D hD))).map
          ((holomorphicSheafDirectPullback (g h₀ h₁ hA hdet D hD) (hg h₀ h₁ hA hdet D hD)).f q) :=
  holomorphicSheafDirectPullback_comp_f (g h₀ h₁ hA hdet D hD) (hg h₀ h₁ hA hdet D hD)
    (s h₀ h₁ hA hdet D hD) (hs h₀ h₁ hA hdet D hD) q

#print axioms witnessOriginalFullHolomorphicPullback_factor

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
