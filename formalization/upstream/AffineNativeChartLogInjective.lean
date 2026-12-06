import MumfordUpstream.AffineAnalyticCartierNumeratorSections
import MumfordUpstream.HolomorphicPuncturedChartRestriction
import MumfordUpstream.NativePrincipalComplementChartForms

/-! On every actual normalized affine chart, the logarithmic realization
on its punctured complement is injective. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace KaehlerDifferential Module
open Mumford.Cubic MumfordUpstream.AffineNativeForms
open MumfordUpstream.HolomorphicFormChartTransport MumfordUpstream.LogarithmicMeridian
open MumfordUpstream.NativeHolomorphicExteriorPullback
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open scoped ContDiff Manifold

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000

variable (A : Type) [CommRing A] [Algebra ℂ A] [Module.Free A Ω[A⁄ℂ]] (g : A)
  [IsIntegral (affineOver A).left] [Smooth (affineOver A).hom]
  [IsIntegral (affineOver (hypersurfaceRing g)).left] [Smooth (affineOver (hypersurfaceRing g)).hom]

private abbrev Y := affineOver A
private abbrev D := affineDivisorSchemeInclusion A g
private abbrev E (X : Over complexBase) [IsIntegral X.left] [Smooth X.hom] := RegularSmoothness.NativeModel X

variable {U : Over complexBase} [IsIntegral U.left] [Smooth U.hom]
  (j : U ⟶ Y A) [IsOpenImmersion j.left]
  {N : Type} [NormedAddCommGroup N] [NormedSpace ℂ N] [NormedSpace ℝ N]
  [IsScalarTower ℝ ℂ N] [FiniteDimensional ℂ N] [FiniteDimensional ℝ N]
  (Q : OpenPartialHomeomorph (schemeComplexPoints (Y A)) (N × ℂ))
  (hQ : ContMDiffOn 𝓘(ℂ,E (Y A)) 𝓘(ℂ,N × ℂ) ω Q Q.source)
  (hQ' : ContMDiffOn 𝓘(ℂ,N × ℂ) 𝓘(ℂ,E (Y A)) ω Q.symm Q.target)
  (hComplement : ∀ z ∈ Q.source, (Q z).2 ≠ 0 ↔ z ∈ Set.range (schemeComplexPoints.map j))
  (hEquation : ∀ z ∈ Q.source, (Q z).2 = RegularFunctions.globalEvaluation z (affineTopEquation A g))

private abbrev S := (⟨Q.source,Q.open_source⟩ : Opens (schemeComplexPoints (Y A)))
private abbrev T := (⟨Q.target,Q.open_target⟩ : Opens (N × ℂ))

variable {ι : Type} [Fintype ι] [LinearOrder ι]

include hQ hQ' hComplement hEquation in
theorem affineNativeChartLog_sections_injective (b : Basis ι A Ω[A⁄ℂ]) (i : ι)
    (q : ℕ) (hg : IsRegular g) (hNormal : KaehlerDifferential.D ℂ A g = b i)
    (h : ∀ x, D A g x ∉ j.left.opensRange) :
    Function.Injective ((analyticCartierLogComplementMap j (D A g) q
      (affineDivisorSchemeInclusion_invertible A g hg) h).val.app (op (S A Q))) := by
  let e := normalizedAmbientChartDiffeomorph A Q hQ hQ'
  let c := normalizedComplementChartDiffeomorph A j Q hQ hQ' hComplement
  let R := HolomorphicPullback.pullback e.symm e.symm.contMDiff q
  have hE : Function.Injective R :=
    Function.LeftInverse.injective (holomorphicPullback_diffeomorph_symm e.symm q)
  let hLe : normalChartPuncturedOpen (T A Q) ≤ T A Q := fun _ hz => hz.1
  let L := HolomorphicPullback.pullback (Opens.inclusion hLe)
    (contMDiff_inclusion (I := 𝓘(ℂ,N × ℂ)) (n := ∞) hLe) q
  have hL : Function.Injective L := holomorphicPuncturedChart_pullback_injective (T A Q) q
  intro x y hxy
  apply affineAnalyticCartierNumerator_sections_injective A g b i q hg hNormal (S A Q)
  apply hE
  apply hL
  let C := HolomorphicPullback.pullback c.symm c.symm.contMDiff q
  have hx := analyticAffineLogFraction_chart A j Q hQ hQ' hComplement q g hg h hEquation x
  have hy := analyticAffineLogFraction_chart A j Q hQ hQ' hComplement q g hg h hEquation y
  exact hx.symm.trans ((congrArg (fun w => chartNormalCoordinate (normalChartPuncturedOpen (T A Q)) • C w)
    hxy).trans hy)

#print axioms affineNativeChartLog_sections_injective

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
