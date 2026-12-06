import MumfordUpstream.AffineAnalyticCartierNumeratorSections
import MumfordUpstream.NativeChartLogFractionDifferential
import MumfordUpstream.NativePrincipalComplementChartForms
import MumfordUpstream.NativePrincipalDivisorChartForms
import MumfordUpstream.NativeChartResidueDifferentialUnique
import MumfordUpstream.NativeHolomorphicNormalResidue

/-! Normal-coordinate fractions and actual affine analytified log
sections have precisely the same image on a normalized chart. -/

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
set_option maxHeartbeats 2700000
set_option maxRecDepth 16000

attribute [local instance] ComplexCharts.complexManifold_isRealSmooth

variable (A : Type) [CommRing A] [Algebra ℂ A] [IsDomain A] [Algebra.Smooth ℂ A]
  [Module.Free A Ω[A⁄ℂ]] (g : A) [IsDomain (hypersurfaceRing g)] [Algebra.Smooth ℂ (hypersurfaceRing g)]

private abbrev Y := AffineComplexPoints.affineSchemeOver ℂ A
private abbrev D := affineDivisorSchemeInclusion A g
private abbrev E (X : Over complexBase) [IsIntegral X.left] [Smooth X.hom] := RegularSmoothness.NativeModel X

local instance affineFractionAmbientIntegral : IsIntegral (affineOver A).left :=
  inferInstanceAs (IsIntegral (Y A).left)
local instance affineFractionAmbientSmooth : Smooth (affineOver A).hom :=
  inferInstanceAs (Smooth (Y A).hom)
local instance affineFractionDivisorIntegral : IsIntegral (affineOver (hypersurfaceRing g)).left :=
  inferInstanceAs (IsIntegral (AffineComplexPoints.affineSchemeOver ℂ (hypersurfaceRing g)).left)
local instance affineFractionDivisorSmooth : Smooth (affineOver (hypersurfaceRing g)).hom :=
  inferInstanceAs (Smooth (AffineComplexPoints.affineSchemeOver ℂ (hypersurfaceRing g)).hom)

variable {U : Over complexBase} [IsIntegral U.left] [Smooth U.hom] (j : U ⟶ Y A) [IsOpenImmersion j.left]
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
private abbrev P := normalChartPuncturedOpen (T A Q)
private abbrev R := principalComplementChartSource j Q
private abbrev WForm (q : ℕ) := (N × ℂ) [⋀^Fin q]→L[ℂ] ℂ

private abbrev logOn (q : ℕ) (hg : IsRegular g) :=
  ((StructureMorphism.algebraicModuleHolomorphicAnalytification (Y A)).obj
    (affineCartierLogModule A q g hg)).val.obj (op (S A Q))
private abbrev image (q : ℕ) (hg : IsRegular g) (h : ∀ x, D A g x ∉ j.left.opensRange)
    (a : logOn A g Q q hg) : DeRhamComplex.forms (E U) (R A j Q) q :=
  (analyticCartierLogComplementMap j (D A g) q (affineDivisorSchemeInclusion_invertible A g hg) h).val.app
    (op (S A Q)) a

/-- The actual holomorphic numerator, transported to the normal chart. -/
def affineNativeNormalNumerator (q : ℕ) (hg : IsRegular g) (a : logOn A g Q q hg) :
    DeRhamComplex.forms (N × ℂ) (T A Q) q :=
  let e := normalizedAmbientChartDiffeomorph A Q hQ hQ'
  HolomorphicPullback.pullback e.symm e.symm.contMDiff q
    ((affineAnalyticCartierNumerator A g q hg).val.app (op (S A Q)) a)

variable {ι : Type} [Fintype ι] [LinearOrder ι]
  (b : Basis ι A Ω[A⁄ℂ]) (k : ι) (q : ℕ) (hg : IsRegular g)
  (hNormal : KaehlerDifferential.D ℂ A g = b k)
  (h : ∀ x, D A g x ∉ j.left.opensRange)

include hNormal hEquation hQ hQ' hComplement hDim in
theorem affineNativeChartLog_numerator_coefficients (a : logOn A g Q q hg) :
    let c := normalizedComplementChartDiffeomorph A j Q hQ hQ' hComplement
    ∃ (W : N × ℂ → WForm (N := N) q) (hW : AnalyticOnNhd ℂ W (T A Q)),
      analyticChartHolomorphicForm (T A Q) q W hW = affineNativeNormalNumerator A g Q hQ hQ' q hg a ∧
      nativeNormalZeroRestriction (T A Q) q (analyticChartHolomorphicForm (T A Q) q W hW) = 0 ∧
      HolomorphicPullback.pullback c.symm c.symm.contMDiff q (image A g j Q q hg h a) =
        holomorphicChartFraction (T A Q) q W hW := by
  intro c
  let e := normalizedAmbientChartDiffeomorph A Q hQ hQ'
  let w : DeRhamComplex.forms (E (Y A)) (S A Q) q :=
    (affineAnalyticCartierNumerator A g q hg).val.app (op (S A Q)) a
  obtain ⟨W,hW,hG⟩ := exists_analyticChartHolomorphicCoefficients (T A Q) q
    (HolomorphicPullback.pullback e.symm e.symm.contMDiff q w)
  have hR : (affineAnalyticHypersurfaceRestriction A g q).val.app (op (S A Q)) w = 0 :=
    ConcreteCategory.congr_hom
      (congrArg (fun u => u.val.app (op (S A Q))) (affineAnalyticNumeratorRestriction A g b k q hg hNormal).zero) a
  have hK := (nativePrincipalDivisorRestriction_chart_eq_zero_iff A g Q hEquation hQ hQ' hDim q w).mp hR
  refine ⟨W,hW,hG,(congrArg (nativeNormalZeroRestriction (T A Q) q) hG).trans hK,?_⟩
  apply analyticChartHolomorphicFraction_eq
  rw [hG]
  exact analyticAffineLogFraction_chart A j Q hQ hQ' hComplement q g hg h hEquation a

include hNormal hEquation hQ hQ' hComplement hDim in
theorem affineNativeChartLog_section_as_fraction (a : logOn A g Q q hg) :
    let c := normalizedComplementChartDiffeomorph A j Q hQ hQ' hComplement
    ∃ (W : N × ℂ → WForm (N := N) q) (hW : AnalyticOnNhd ℂ W (T A Q)),
      nativeNormalZeroRestriction (T A Q) q (analyticChartHolomorphicForm (T A Q) q W hW) = 0 ∧
      HolomorphicPullback.pullback c.symm c.symm.contMDiff q (image A g j Q q hg h a) =
        holomorphicChartFraction (T A Q) q W hW := by
  obtain ⟨W,hW,_,hK,hW'⟩ := affineNativeChartLog_numerator_coefficients A g j Q hQ hQ' hComplement
    hEquation hDim b k q hg hNormal h a
  exact ⟨W,hW,hK,hW'⟩

include hNormal hEquation hQ hQ' hComplement hDim in
theorem exists_affineNativeChartLog_section_of_fraction
    (W : N × ℂ → WForm (N := N) q) (hW : AnalyticOnNhd ℂ W (T A Q))
    (hK : nativeNormalZeroRestriction (T A Q) q (analyticChartHolomorphicForm (T A Q) q W hW) = 0) :
    let c := normalizedComplementChartDiffeomorph A j Q hQ hQ' hComplement
    ∃ a : logOn A g Q q hg,
      HolomorphicPullback.pullback c.symm c.symm.contMDiff q (image A g j Q q hg h a) =
        holomorphicChartFraction (T A Q) q W hW := by
  intro c
  let e := normalizedAmbientChartDiffeomorph A Q hQ hQ'
  let G := analyticChartHolomorphicForm (T A Q) q W hW
  let w := HolomorphicPullback.pullback e e.contMDiff q G
  have he : HolomorphicPullback.pullback e.symm e.symm.contMDiff q w = G :=
    holomorphicPullback_diffeomorph_symm e q G
  have hR : (affineAnalyticHypersurfaceRestriction A g q).val.app (op (S A Q)) w = 0 :=
    (nativePrincipalDivisorRestriction_chart_eq_zero_iff A g Q hEquation hQ hQ' hDim q w).mpr
      ((congrArg (nativeNormalZeroRestriction (T A Q) q) he).trans hK)
  obtain ⟨a,ha⟩ := exists_affineAnalyticCartierNumerator_section A g b k q hg hNormal (S A Q) w hR
  refine ⟨a,?_⟩
  apply analyticChartHolomorphicFraction_eq (T A Q) q W hW
  let hLe : P A Q ≤ T A Q := fun _ hz => hz.1
  let L := HolomorphicPullback.pullback (Opens.inclusion hLe)
    (contMDiff_inclusion (I := 𝓘(ℂ,N × ℂ)) (n := ∞) hLe) q
  have hn := (congrArg (HolomorphicPullback.pullback e.symm e.symm.contMDiff q) ha).trans he
  exact (analyticAffineLogFraction_chart A j Q hQ hQ' hComplement q g hg h hEquation a).trans (congrArg L hn)

#print axioms affineNativeChartLog_section_as_fraction
#print axioms exists_affineNativeChartLog_section_of_fraction

include hNormal hEquation hQ hQ' hComplement hDim in
/-- Normal-coordinate residue anticommutes with the derivative of the
actual log sections, as read in the complement cochain complex. -/
theorem affineNativeChartLog_signed_residue (a : logOn A g Q (q+1) hg)
    (a' : logOn A g Q (q+2) hg)
    (hD : image A g j Q (q+2) hg h a' =
      DeRhamComplex.differential (E U) (R A j Q) (q+1) (image A g j Q (q+1) hg h a)) :
    let c := normalizedComplementChartDiffeomorph A j Q hQ hQ' hComplement
    ∃ (F : N × ℂ → WForm (N := N) (q+1)) (hF : AnalyticOnNhd ℂ F (T A Q))
      (G : N × ℂ → WForm (N := N) (q+2)) (hG : AnalyticOnNhd ℂ G (T A Q)),
      HolomorphicPullback.pullback c.symm c.symm.contMDiff (q+1) (image A g j Q (q+1) hg h a) =
        holomorphicChartFraction (T A Q) (q+1) F hF ∧
      HolomorphicPullback.pullback c.symm c.symm.contMDiff (q+2) (image A g j Q (q+2) hg h a') =
        holomorphicChartFraction (T A Q) (q+2) G hG ∧
      analyticHolomorphicNormalResidue (T A Q) (q+1) G hG =
        -DeRhamComplex.differential N (normalZeroOpen (T A Q)) q
          (analyticHolomorphicNormalResidue (T A Q) q F hF) := by
  intro c
  obtain ⟨F,hF,hK,hFa⟩ := affineNativeChartLog_section_as_fraction A g j Q hQ hQ' hComplement
    hEquation hDim b k (q+1) hg hNormal h a
  obtain ⟨G,hG,_,hGa⟩ := affineNativeChartLog_section_as_fraction A g j Q hQ hQ' hComplement
    hEquation hDim b k (q+2) hg hNormal h a'
  refine ⟨F,hF,G,hG,hFa,hGa,?_⟩
  refine nativeChartLogFraction_signed_residue_of_differential (T A Q) q F hF G hG hK ?_
  let p := HolomorphicPullback.pullback c.symm c.symm.contMDiff (q+2)
  let d := DeRhamComplex.differential (N × ℂ) (P A Q) (q+1)
  have hτ := HolomorphicPullback.pullback_differential c.symm c.symm.contMDiff (q+1)
    (image A g j Q (q+1) hg h a)
  exact (congrArg d hFa.symm).trans (hτ.trans ((congrArg p hD.symm).trans hGa))

#print axioms affineNativeChartLog_signed_residue

include hNormal hEquation hQ hQ' hComplement hDim in
/-- The contraction of the actual normalized numerator anticommutes with
the exterior differential on the holomorphic complement. -/
theorem affineNativeChartLog_nativeResidue_signed (a : logOn A g Q (q+1) hg)
    (a' : logOn A g Q (q+2) hg)
    (hD : image A g j Q (q+2) hg h a' =
      DeRhamComplex.differential (E U) (R A j Q) (q+1) (image A g j Q (q+1) hg h a)) :
    nativeHolomorphicNormalResidue (T A Q) (q+1) (affineNativeNormalNumerator A g Q hQ hQ' (q+2) hg a') =
      -DeRhamComplex.differential N (normalZeroOpen (T A Q)) q
        (nativeHolomorphicNormalResidue (T A Q) q (affineNativeNormalNumerator A g Q hQ hQ' (q+1) hg a)) := by
  let c := normalizedComplementChartDiffeomorph A j Q hQ hQ' hComplement
  obtain ⟨F,hF,hFa,hK,hf⟩ := affineNativeChartLog_numerator_coefficients A g j Q hQ hQ' hComplement
    hEquation hDim b k (q+1) hg hNormal h a
  obtain ⟨G,hG,hGa,_,hg'⟩ := affineNativeChartLog_numerator_coefficients A g j Q hQ hQ' hComplement
    hEquation hDim b k (q+2) hg hNormal h a'
  let p := HolomorphicPullback.pullback c.symm c.symm.contMDiff (q+2)
  let d := DeRhamComplex.differential (N × ℂ) (P A Q) (q+1)
  have hτ := HolomorphicPullback.pullback_differential c.symm c.symm.contMDiff (q+1)
    (image A g j Q (q+1) hg h a)
  have hd := (congrArg d hf.symm).trans (hτ.trans ((congrArg p hD.symm).trans hg'))
  have h₀ := nativeChartLogFraction_signed_residue_of_differential (T A Q) q F hF G hG hK hd
  erw [← hFa,← hGa,nativeHolomorphicNormalResidue_of_coefficients,nativeHolomorphicNormalResidue_of_coefficients]
  exact h₀

#print axioms affineNativeChartLog_nativeResidue_signed

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
