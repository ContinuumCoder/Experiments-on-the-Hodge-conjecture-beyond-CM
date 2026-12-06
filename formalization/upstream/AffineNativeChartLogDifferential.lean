import MumfordUpstream.AffineAnalyticCartierNumeratorSections
import MumfordUpstream.NativeChartLogFractionDifferential
import MumfordUpstream.NativePrincipalComplementChartForms
import MumfordUpstream.NativePrincipalDivisorChartForms

/-! On an adapted affine normal chart, the actual analytified log
sections are preserved by native exterior differentiation. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace KaehlerDifferential Module
open Mumford.Cubic MumfordUpstream.AffineNativeForms
open MumfordUpstream.HolomorphicFormChartTransport MumfordUpstream.LogarithmicMeridian
open MumfordUpstream.NativeHolomorphicExteriorPullback
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.CycleClass.Thom.SmoothAffineGlobalCoordinates.Constructions.Spec
open OAI.AlgebraicGeometry.Foundations.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.Foundations.Scheme.SmoothDomainDimension.Algebraic
open OAI.Analysis.DifferentialForms.Manifold
open scoped ContDiff Manifold

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000

attribute [local instance] ComplexCharts.complexManifold_isRealSmooth

variable (A : Type) [CommRing A] [Algebra ℂ A] [IsDomain A] [Algebra.Smooth ℂ A]
  [Module.Free A Ω[A⁄ℂ]] (g : A) [IsDomain (hypersurfaceRing g)] [Algebra.Smooth ℂ (hypersurfaceRing g)]

private abbrev Y := AffineComplexPoints.affineSchemeOver ℂ A
private abbrev D := affineDivisorSchemeInclusion A g
private abbrev E (X : Over complexBase) [IsIntegral X.left] [Smooth X.hom] :=
  RegularSmoothness.NativeModel X

local instance affineLogAmbientIsIntegral : IsIntegral (affineOver A).left :=
  inferInstanceAs (IsIntegral (Y A).left)

local instance affineLogAmbientSmooth : Smooth (affineOver A).hom :=
  inferInstanceAs (Smooth (Y A).hom)

local instance affineLogDivisorIsIntegral : IsIntegral (affineOver (hypersurfaceRing g)).left :=
  inferInstanceAs (IsIntegral (AffineComplexPoints.affineSchemeOver ℂ (hypersurfaceRing g)).left)

local instance affineLogDivisorSmooth : Smooth (affineOver (hypersurfaceRing g)).hom :=
  inferInstanceAs (Smooth (AffineComplexPoints.affineSchemeOver ℂ (hypersurfaceRing g)).hom)

variable {U : Over complexBase} [IsIntegral U.left] [Smooth U.hom]
  (j : U ⟶ Y A) [IsOpenImmersion j.left]
  {N : Type} [NormedAddCommGroup N] [NormedSpace ℂ N] [NormedSpace ℝ N]
  [IsScalarTower ℝ ℂ N] [FiniteDimensional ℂ N] [FiniteDimensional ℝ N]
  (Q : OpenPartialHomeomorph (schemeComplexPoints (Y A)) (N × ℂ))
  (hQ : ContMDiffOn 𝓘(ℂ,E (Y A)) 𝓘(ℂ,N × ℂ) ω Q Q.source)
  (hQ' : ContMDiffOn 𝓘(ℂ,N × ℂ) 𝓘(ℂ,E (Y A)) ω Q.symm Q.target)
  (hComplement : ∀ z ∈ Q.source, (Q z).2 ≠ 0 ↔ z ∈ Set.range (schemeComplexPoints.map j))
  (hEquation : ∀ z ∈ Q.source, (Q z).2 = RegularFunctions.globalEvaluation z (affineTopEquation A g))
  (hDim : Module.finrank ℂ N = genericDifferentialRank ℂ (hypersurfaceRing g))

private abbrev S := principalAmbientChartOpen A Q
private abbrev T := principalNormalChartOpen A Q
private abbrev R := principalComplementChartSource j Q

private abbrev logOn (q : ℕ) (hg : IsRegular g) :=
  ((StructureMorphism.algebraicModuleHolomorphicAnalytification (Y A)).obj
    (affineCartierLogModule A q g hg)).val.obj (op (S A Q))

private abbrev logImage (q : ℕ) (hg : IsRegular g) (h : ∀ x, D A g x ∉ j.left.opensRange)
    (a : logOn A g Q q hg) : DeRhamComplex.forms (E U) (R A j Q) q :=
  (analyticCartierLogComplementMap j (D A g) q (affineDivisorSchemeInclusion_invertible A g hg) h).val.app
    (op (S A Q)) a

variable {ι : Type} [Fintype ι] [LinearOrder ι]

include hDim hEquation hQ hQ' hComplement in
/-- The exterior derivative of the native complement form of an actual
log section is the complement form of an actual section on the same chart. -/
theorem affineNativeChartLog_differential_mem_range (b : Basis ι A Ω[A⁄ℂ]) (i : ι)
    (q : ℕ) (hg : IsRegular g) (hNormal : KaehlerDifferential.D ℂ A g = b i)
    (h : ∀ x, D A g x ∉ j.left.opensRange) (a : logOn A g Q q hg) :
    ∃ a' : logOn A g Q (q+1) hg,
      logImage A g j Q (q+1) hg h a' =
        DeRhamComplex.differential (E U) (R A j Q) q (logImage A g j Q q hg h a) := by
  let e := normalizedAmbientChartDiffeomorph A Q hQ hQ'
  let c := normalizedComplementChartDiffeomorph A j Q hQ hQ' hComplement
  let aN := affineAnalyticCartierNumerator A g q hg
  let w : DeRhamComplex.forms (E (Y A)) (S A Q) q := aN.val.app (op (S A Q)) a
  let W := HolomorphicPullback.pullback e.symm e.symm.contMDiff q w
  obtain ⟨F,hF,hW⟩ := exists_analyticChartHolomorphicCoefficients (T A Q) q W
  have hR : (affineAnalyticHypersurfaceRestriction A g q).val.app (op (S A Q)) w = 0 :=
    ConcreteCategory.congr_hom
      (congrArg (fun u => u.val.app (op (S A Q)))
        (affineAnalyticNumeratorRestriction A g b i q hg hNormal).zero) a
  have hK := (nativePrincipalDivisorRestriction_chart_eq_zero_iff A g Q hEquation hQ hQ' hDim q w).mp hR
  have hK' : nativeNormalZeroRestriction (T A Q) q (analyticChartHolomorphicForm (T A Q) q F hF) = 0 :=
    (congrArg (nativeNormalZeroRestriction (T A Q) q) hW).trans hK
  obtain ⟨G,hG,hGzero,hDiff⟩ := nativeChartLogFractionDifferential (T A Q) q F hF hK'
  let G0 := analyticChartHolomorphicForm (T A Q) (q+1) G hG
  let w' := HolomorphicPullback.pullback e e.contMDiff (q+1) G0
  have he' : HolomorphicPullback.pullback e.symm e.symm.contMDiff (q+1) w' = G0 :=
    holomorphicPullback_diffeomorph_symm e (q+1) G0
  have hR' : (affineAnalyticHypersurfaceRestriction A g (q+1)).val.app (op (S A Q)) w' = 0 := by
    apply (nativePrincipalDivisorRestriction_chart_eq_zero_iff A g Q hEquation hQ hQ' hDim (q+1) w').mpr
    exact (congrArg (nativeNormalZeroRestriction (T A Q) (q+1)) he').trans hGzero
  obtain ⟨a',ha'⟩ := exists_affineAnalyticCartierNumerator_section A g b i (q+1) hg hNormal (S A Q) w' hR'
  have hA : HolomorphicPullback.pullback c.symm c.symm.contMDiff q (logImage A g j Q q hg h a) =
      holomorphicChartFraction (T A Q) q F hF := by
    apply analyticChartHolomorphicFraction_eq
    rw [hW]
    exact analyticAffineLogFraction_chart A j Q hQ hQ' hComplement q g hg h hEquation a
  have hA' : HolomorphicPullback.pullback c.symm c.symm.contMDiff (q+1) (logImage A g j Q (q+1) hg h a') =
      holomorphicChartFraction (T A Q) (q+1) G hG := by
    apply analyticChartHolomorphicFraction_eq (T A Q) (q+1) G hG
    let hLe : normalChartPuncturedOpen (T A Q) ≤ T A Q := fun _ hz => hz.1
    let L := HolomorphicPullback.pullback (Opens.inclusion hLe)
      (contMDiff_inclusion (I := 𝓘(ℂ,N × ℂ)) (n := ∞) hLe) (q+1)
    have hn := (congrArg (HolomorphicPullback.pullback e.symm e.symm.contMDiff (q+1)) ha').trans he'
    exact (analyticAffineLogFraction_chart A j Q hQ hQ' hComplement (q+1) g hg h hEquation a').trans
      (congrArg L hn)
  refine ⟨a',?_⟩
  have hC : Function.Injective (HolomorphicPullback.pullback c.symm c.symm.contMDiff (q+1)) :=
    Function.LeftInverse.injective (holomorphicPullback_diffeomorph_symm c.symm (q+1))
  apply hC
  exact hA'.trans (hDiff.symm.trans
    ((congrArg (DeRhamComplex.differential (N × ℂ) (normalChartPuncturedOpen (T A Q)) q) hA.symm).trans
      (HolomorphicPullback.pullback_differential c.symm c.symm.contMDiff q (logImage A g j Q q hg h a))))

#print axioms affineNativeChartLog_differential_mem_range

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
