import MumfordUpstream.CubicWitnessOriginalFullHolomorphicFactor
import MumfordUpstream.CubicWitnessOrdinaryToAnalyticCommonOpen
import MumfordUpstream.OrdinaryAnalyticAdditiveNaturality

/-! Ordinary analytic coefficients on the common complement pull back
to the original full complement through the actual scheme isomorphism. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory TopologicalSpace
open CubicAlgebraicAmbient CubicAlgebraicFormsModel
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open MumfordUpstream.NativeHolomorphicSheafPullback MumfordUpstream.NativeHolomorphicExteriorPullback
open MumfordUpstream.AdditiveHolomorphicBettiReadout AlgebraicExteriorModuleSheaf
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open scoped Manifold ContDiff

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4200000
set_option maxRecDepth 12500

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)

private abbrev W := witnessModificationComplementOver h₀ h₁ hA hdet D hD
private abbrev V := witnessOriginalComplementOver
private abbrev e := inv (witnessModificationComplementProjection h₀ h₁ hA hdet D hD)
private abbrev a (Z : Over complexBase) := Analytification.Base.analytificationMap Z
private abbrev T (Z : Over complexBase) := TopCat.of (schemeComplexPoints Z)
private abbrev S (Z : Over complexBase) := SheafOfModules.toSheaf Z.left.ringCatSheaf
private abbrev H (Z : Over complexBase) [IsIntegral Z.left] [Smooth Z.hom] :=
  Holomorphic.SheafComplex.sheafComplex (RegularSmoothness.NativeModel Z) (T Z)
private abbrev P {T Y : TopCat.{0}} (f : T ⟶ Y) := TopCat.Sheaf.pushforward AddCommGrpCat.{0} f
private abbrev g := schemeComplexPoints.map (e h₀ h₁ hA hdet D hD)
private abbrev hg := OAI.AlgebraicGeometry.ComplexPoints.Analytic.IntrinsicSmoothSchemeMaps.contMDiff_nativeScheme_map
  (e h₀ h₁ hA hdet D hD) ∞

private abbrev c (Z : Over complexBase) [IsIntegral Z.left] [Smooth Z.hom] (q : ℕ) :=
  (Exterior.ModuleForget.exteriorFormsModuleSheafForgetIso Z q).hom ≫
    (complexSheafUnderlying Z.left.toTopCat).map
      ((Algebraic.HolomorphicSheafMap.algebraicToHolomorphicSheafMap Z).f q)

theorem witnessOriginalFullExteriorNaturality (q : ℕ) :
    witnessFullComplementAnalyticExteriorMap h₀ h₁ hA hdet D hD q ≫
      (P (a (W h₀ h₁ hA hdet D hD))).map
        ((complexSheafUnderlying (T (W h₀ h₁ hA hdet D hD))).map
          ((holomorphicSheafDirectPullback (g h₀ h₁ hA hdet D hD) (hg h₀ h₁ hA hdet D hD)).f q)) ≫
      (additiveAnalytificationPushforwardSquare (e h₀ h₁ hA hdet D hD)).hom.app
        ((complexSheafUnderlying (T V)).obj ((H V).X q)) =
      (S (W h₀ h₁ hA hdet D hD)).map
        (exteriorModuleSheafToPushforward (e h₀ h₁ hA hdet D hD) q) ≫
      (P (e h₀ h₁ hA hdet D hD).left.base).map (c V q) := by
  let W₀ := W h₀ h₁ hA hdet D hD
  let e₀ := e h₀ h₁ hA hdet D hD
  have h₁' : (S W₀).map (AnalyticPoleComplementMap.ordinaryAnalyticFormUnit W₀ q) ≫
      (P (a W₀)).map (Holomorphic.ModuleForget.holomorphicModuleSheafForgetIso
        (RegularSmoothness.NativeModel W₀) (T W₀) q).hom = c W₀ q :=
    ordinaryAnalyticFormUnit_forget W₀ q
  have h₂' : (S V).map (AnalyticPoleComplementMap.ordinaryAnalyticFormUnit V q) ≫
      (P (a V)).map (Holomorphic.ModuleForget.holomorphicModuleSheafForgetIso
        (RegularSmoothness.NativeModel V) (T V) q).hom = c V q :=
    ordinaryAnalyticFormUnit_forget V q
  have h := ordinaryAnalyticFormUnit_forget_naturality e₀ q
  let z := (P (a W₀)).map
      ((complexSheafUnderlying (T W₀)).map
        ((holomorphicSheafDirectPullback (g h₀ h₁ hA hdet D hD) (hg h₀ h₁ hA hdet D hD)).f q)) ≫
    (additiveAnalytificationPushforwardSquare e₀).hom.app
      ((complexSheafUnderlying (T V)).obj ((H V).X q))
  change c W₀ q ≫ z = _
  exact (congrArg (· ≫ z) h₁'.symm).trans (h.trans (congrArg (fun t =>
    (S W₀).map (exteriorModuleSheafToPushforward e₀ q) ≫ (P e₀.left.base).map t) h₂'))

#print axioms witnessOriginalFullExteriorNaturality

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
