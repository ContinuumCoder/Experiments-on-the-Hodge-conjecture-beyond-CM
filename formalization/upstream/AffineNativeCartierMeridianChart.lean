import MumfordUpstream.AffineCartierMeridianNumerator
import MumfordUpstream.AnalyticNormalCoordinateCovector
import MumfordUpstream.NativePrincipalComplementChartForms

/-! The actual algebraic section dg/g in its native normalized
Cartier chart is the analytic residue-one meridian, with period 2πi. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace KaehlerDifferential
open Mumford.Cubic MumfordUpstream.AffineNativeForms
open MumfordUpstream.HolomorphicFreeModuleGenerators MumfordUpstream.LogarithmicMeridian
open MumfordUpstream.NativeHolomorphicExteriorPullback
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.Sheaves
open OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open scoped ContDiff Manifold

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2800000
set_option maxRecDepth 16000

attribute [local instance] sectionAlgebra

variable (A : Type) [CommRing A] [Algebra ℂ A] [Module.Free A Ω[A⁄ℂ]]
  [IsIntegral (affineOver A).left] [Smooth (affineOver A).hom]

private abbrev Y := affineOver A
private abbrev D (g : A) := affineDivisorSchemeInclusion A g
private abbrev E (X : Over complexBase) [IsIntegral X.left] [Smooth X.hom] := RegularSmoothness.NativeModel X

variable {U : Over complexBase} [IsIntegral U.left] [Smooth U.hom]
  (j : U ⟶ Y A) [IsOpenImmersion j.left]
  {N : Type} [NormedAddCommGroup N] [NormedSpace ℂ N] [NormedSpace ℝ N]
  [IsScalarTower ℝ ℂ N] [FiniteDimensional ℂ N]
  (Q : OpenPartialHomeomorph (schemeComplexPoints (Y A)) (N × ℂ))
  (hQ : ContMDiffOn 𝓘(ℂ,E (Y A)) 𝓘(ℂ,N × ℂ) ω Q Q.source)
  (hQ' : ContMDiffOn 𝓘(ℂ,N × ℂ) 𝓘(ℂ,E (Y A)) ω Q.symm Q.target)

private abbrev S := (⟨Q.source,Q.open_source⟩ : Opens (schemeComplexPoints (Y A)))
private abbrev T := (⟨Q.target,Q.open_target⟩ : Opens (N × ℂ))
private abbrev P := normalChartPuncturedOpen (T A Q)
private abbrev R := principalComplementChartSource j Q
private abbrev κ : ℂ := 2 * (Real.pi : ℂ) * Complex.I

theorem affineNativeCartierMeridian_numerator_chart (g : A) (hg : IsRegular g)
    (hEquation : ∀ z ∈ Q.source, (Q z).2 = RegularFunctions.globalEvaluation z (affineTopEquation A g)) :
    let e := normalizedAmbientChartDiffeomorph A Q hQ hQ'
    let a := analyticUnitSectionOn (Y A) (S A Q) (affineLogNumeratorSection A 1 g hg (nativeLogMeridian g))
    HolomorphicPullback.pullback e.symm e.symm.contMDiff 1
        ((affineAnalyticCartierNumerator A g 1 hg).val.app (op (S A Q)) a) =
      analyticChartHolomorphicForm (T A Q) 1 chartMeridianNumerator
        (chartMeridianNumerator_analytic (T A Q)) := by
  intro e a
  rw [affineAnalyticCartierNumerator_apply_unitOn,affineTopLogNumeratorEquiv_symm_meridian_symbol]
  let c := analyticChartGlobalEvaluation (Y A) (T A Q) (S A Q) e.symm e.symm.contMDiff
  have heq (x : T A Q) : c (affineTopEquation A g) x = x.val.2 := by
    exact (analyticChartGlobalEvaluation_value (Y A) (T A Q) (S A Q) e.symm e.symm.contMDiff _ x).trans
      ((hEquation (e.symm x).val (e.symm x).property).symm.trans
        (congrArg (fun z : T A Q => z.val.2) (e.apply_symm_apply x)))
  let w := Algebraic.Forms.formSymbol Γ((Y A).left,⊤)
    (Fin.cons 1 (fun _ : Fin 1 => affineTopEquation A g))
  exact (nativeExteriorRealizationOn_chart (Y A) (T A Q) (S A Q) e.symm e.symm.contMDiff 1 w).trans
    (holomorphicFormMap_normalChart_symbol (T A Q) c
      (analyticChartGlobalEvaluation_holomorphic (Y A) (T A Q) (S A Q) e.symm e.symm.contMDiff) _ heq)

theorem affineNativeCartierMeridian_chart (g : A) (hg : IsRegular g)
    (h : ∀ x, D A g x ∉ j.left.opensRange)
    (hEquation : ∀ z ∈ Q.source, (Q z).2 = RegularFunctions.globalEvaluation z (affineTopEquation A g))
    (hComplement : ∀ z ∈ Q.source, (Q z).2 ≠ 0 ↔ z ∈ Set.range (schemeComplexPoints.map j)) :
    let c := normalizedComplementChartDiffeomorph A j Q hQ hQ' hComplement
    let a := analyticUnitSectionOn (Y A) (S A Q) (affineLogNumeratorSection A 1 g hg (nativeLogMeridian g))
    let v : DeRhamComplex.forms (E U) (R A j Q) 1 :=
      (analyticCartierLogComplementMap j (D A g) 1 (affineDivisorSchemeInclusion_invertible A g hg) h).val.app
        (op (S A Q)) a
    HolomorphicPullback.pullback c.symm c.symm.contMDiff 1 v =
      κ • HolomorphicPullback.pullback (normalCoordinateProjection (T A Q))
        (normalCoordinateProjection_smooth (T A Q)) 1 normalizedHolomorphicMeridian := by
  intro c a v
  have hn : HolomorphicPullback.pullback c.symm c.symm.contMDiff 1 v =
      holomorphicChartFraction (T A Q) 1 chartMeridianNumerator (chartMeridianNumerator_analytic (T A Q)) := by
    apply analyticChartHolomorphicFraction_eq (T A Q) 1 chartMeridianNumerator (chartMeridianNumerator_analytic (T A Q))
    have he := affineNativeCartierMeridian_numerator_chart A Q hQ hQ' g hg hEquation
    have hc := analyticAffineLogFraction_chart A j Q hQ hQ' hComplement 1 g hg h hEquation a
    let hLe : P A Q ≤ T A Q := fun _ hz => hz.1
    let p := HolomorphicPullback.pullback (Opens.inclusion hLe)
      (contMDiff_inclusion (I := 𝓘(ℂ,N × ℂ)) (n := ∞) hLe) 1
    exact hc.trans (congrArg p he)
  exact hn.trans (chartMeridianFraction_eq_period_pullback (T A Q))

#print axioms affineNativeCartierMeridian_chart

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
