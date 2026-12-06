import MumfordUpstream.CubicWitnessAlgebraicPoleChartDomain
import MumfordUpstream.OrdinaryDoublePoleHolomorphicFraction
import MumfordUpstream.CubicWitnessTopPoleClassAssembly
import MumfordUpstream.CubicWitnessPivotTopVolume

/-! The original ambient algebraic top coefficient gives an ordinary
analytic double pole on every chart of the compact witness. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite MonoidalCategory
open CubicAlgebraicAmbient CubicAlgebraicDivisorGlobal CubicAlgebraicFormsModel
open CubicAmbientTopology CubicCompactPivotChart AlgebraicExteriorModuleSheaf
open CubicAlgebraicAnalyticEquations (witnessCoefficients)
open OAI.AlgebraicGeometry.Comparison.Betti Open
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.SheafCohomology.Projective
open OAI.Analysis.DifferentialForms.Manifold
open MumfordUpstream.CubicProjectiveExteriorSections
open scoped ContDiff Manifold

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5700000

local instance witnessOrdinaryPoleMonoidal (X : Scheme.{0}) : MonoidalCategory X.Modules :=
  Monoidal.Scheme.Modules.monoidalCategory X

attribute [local instance] ComplexCharts.complexManifold_isRealSmooth

private abbrev Z := compactAmbientSchemeOver
private abbrev V := witnessOriginalAlgebraicComplement
private abbrev Y := witnessOriginalComplementOver
private abbrev c := cubicDivisorToAmbient witnessCoefficients
private abbrev j := witnessOriginalComplementInclusion
private abbrev P := Dual.Scheme.Modules.dualObj (SchemeIdealModule.BundleCycles.schemeIdealModule c)
abbrev witnessOriginalNativeDoublePoleModule := exteriorModuleSheaf Z 5 ⊗ (P ⊗ P)
private abbrev Q := witnessOriginalNativeDoublePoleModule
private abbrev O (a : AmbientChartIndex) : Z.left.affineOpens := ambientPivotAffineOpen a.1 a.2
private abbrev U (a : AmbientChartIndex) := witnessPivotAnalyticDomain a
private abbrev W (a : AmbientChartIndex) := witnessPivotNativeOpen a
private abbrev T (a : AmbientChartIndex) := witnessPivotAnalyticPuncture a
private abbrev t (a : AmbientChartIndex) : Γ(Z.left,(O a).1) := originalPivotLocalEquation a.1 a.2
private abbrev ht (a : AmbientChartIndex) := originalPivotLocalEquation_kernel a.1 a.2
private abbrev hreg (a : AmbientChartIndex) := originalPivotLocalEquation_regular a.1 a.2

private instance witnessOrdinaryPoleNativeIntegral : IsIntegral (Over.mk (V.ι ≫ Z.hom)).left :=
  witnessOriginalComplementOver_integral

private instance witnessOrdinaryPoleNativeSmooth : Smooth (Over.mk (V.ι ≫ Z.hom)).hom :=
  witnessOriginalComplementOver_smooth

private abbrev z (a : AmbientChartIndex) := witnessPivotComplementToNative a
private abbrev f (a : AmbientChartIndex) := witnessPivotAnalyticMap a
private def g (a : AmbientChartIndex) : AffineIsoEvaluation.analyticOpen Y (W a) →
    AffineIsoEvaluation.analyticOpen Z (O a).1 :=
  EvaluationNaturality.analyticOpenMap j (O a).1 (W a) le_rfl
private abbrev i (a : AmbientChartIndex) : T a → U a := Opens.inclusion inf_le_left

private theorem pivotComp_form_eq (a : AmbientChartIndex) (η : Holomorphic.DeRhamComplex.forms
    (RegularSmoothness.NativeModel Z) (AffineIsoEvaluation.analyticOpen Z (O a).1) 5) :
    Holomorphic.HolomorphicPullback.pullback (z a) (witnessPivotComplementToNative_contMDiff a) 5
      (Holomorphic.HolomorphicPullback.pullback (g a) (analyticOpenMap_holomorphic j (O a).1 (W a)
        (witnessPivotNativeOpen_image_le a)) 5 η) =
    Holomorphic.HolomorphicPullback.pullback (i a) (contMDiff_inclusion inf_le_left) 5
      (Holomorphic.HolomorphicPullback.pullback (f a) (witnessPivotAnalyticMap_contMDiff a) 5 η) := by
  let hfg := analyticOpenMap_holomorphic j (O a).1 (W a) (witnessPivotNativeOpen_image_le a)
  let hz := witnessPivotComplementToNative_contMDiff a
  let hf := witnessPivotAnalyticMap_contMDiff a
  have H : g a ∘ z a = f a ∘ i a := funext (witnessPivotAnalyticOpenMap_onComplement a)
  refine (Holomorphic.HolomorphicPullback.pullback_comp (z a) hz (g a) hfg 5 η).symm.trans ?_
  refine Eq.trans ?_ (Holomorphic.HolomorphicPullback.pullback_comp (i a) (contMDiff_inclusion inf_le_left) (f a) hf 5 η)
  have eq_pullback (p q : T a → AffineIsoEvaluation.analyticOpen Z (O a).1)
      (hp : ContMDiff 𝓘(ℂ,AmbientModel) 𝓘(ℂ,RegularSmoothness.NativeModel Z) ∞ p)
      (hq : ContMDiff 𝓘(ℂ,AmbientModel) 𝓘(ℂ,RegularSmoothness.NativeModel Z) ∞ q) (e : p = q) :
      Holomorphic.HolomorphicPullback.pullback p hp 5 η = Holomorphic.HolomorphicPullback.pullback q hq 5 η := by
    subst q
    rfl
  exact eq_pullback _ _ (hfg.comp hz) (hf.comp (contMDiff_inclusion inf_le_left)) H

private abbrev u (a : AmbientChartIndex) :=
  ordinaryDoublePoleComplementUnit Z c V witnessOriginalAlgebraicComplement_disjoint (O a) (W a)
    (witnessPivotNativeOpen_image_le a) (t a) (ht a)
private abbrev r (a : AmbientChartIndex) : Γ(Y.left,W a) :=
  (V.ι.appIso (W a)).hom (↑(u a)⁻¹ : Γ(Z.left,V.ι ''ᵁ W a))

private theorem pivotReciprocal_eq (a : AmbientChartIndex) :
    (Holomorphic.RegularSections.regularHolomorphicSectionMap Y (W a) (r a ^ 2)).comp
      ⟨z a,witnessPivotComplementToNative_contMDiff a⟩ =
      ((150 : ℂ)^2) • (reciprocalOnIntersection a (U a) ^ 2) := by
  ext x
  have h := ordinaryDoublePoleComplementReciprocal_eval Z c V witnessOriginalAlgebraicComplement_disjoint
    (O a) (W a) (witnessPivotNativeOpen_image_le a) (t a) (ht a) (z a x)
  change AffineIsoEvaluation.sectionEvaluationOn Y (W a) (r a) (z a x) =
    (AffineIsoEvaluation.sectionEvaluationOn Z (O a).1 (t a) (g a (z a x)))⁻¹ at h
  have hF : g a (z a x) = f a (i a x) := witnessPivotAnalyticOpenMap_onComplement a x
  rw [hF] at h
  have he := ambientPivotAnalyticOpenMap_definingFunction a x.val
  change ambientDefiningFunction a x.val = (150 : ℂ) *
    AffineIsoEvaluation.sectionEvaluationOn Z (O a).1 (t a) (f a (i a x)) at he
  change AffineIsoEvaluation.sectionEvaluationOn Y (W a) (r a ^ 2) (z a x) =
    (150 : ℂ)^2 * (ambientDefiningFunction a x.val)⁻¹ ^ 2
  rw [map_pow,ContinuousMap.pow_apply,h,he,mul_inv_rev,mul_pow]
  ring

private theorem pivotChartAmbientPullback (a : AmbientChartIndex)
    (v : Holomorphic.DeRhamComplex.forms (RegularSmoothness.NativeModel Y) (AffineIsoEvaluation.analyticOpen Y ⊤) 5) :
    ambientPoleChartPullback a 5 ⊤ (U a) le_rfl
      (Holomorphic.HolomorphicPullback.pullback witnessOriginalComplementComparisonOnTop
        witnessOriginalComplementComparisonOnTop_holomorphic 5 v) =
    Holomorphic.HolomorphicPullback.pullback (z a) (witnessPivotComplementToNative_contMDiff a) 5
      (Holomorphic.HolomorphicPullback.pullback (Opens.inclusion (SmoothForms.analyticOpen_mono Y (le_top : W a ≤ ⊤)))
        (contMDiff_inclusion _) 5 v) := by
  unfold ambientPoleChartPullback
  rw [← Holomorphic.HolomorphicPullback.pullback_comp,← Holomorphic.HolomorphicPullback.pullback_comp]
  rfl

private abbrev cInvertible := cartierIdealModule_isInvertible c
  (CubicAmbientSimplePoleVanishing.globalCubicCartier witnessCoefficients)

private def pivotSectionEquiv (a : AmbientChartIndex)
    (hU : Function.Bijective (nativeExteriorSection Z 5 (O a).1)) :
    exteriorForms Z 5 (op (O a).1) ≃ₗ[Γ(Z.left,(O a).1)] Γ(Q,(O a).1) :=
  ordinaryDoublePoleSectionEquiv (Z := Z) c (O a) (t a) (ht a) (hreg a) 5 hU

def witnessOriginalPivotNumerator (a : AmbientChartIndex) (w : exteriorForms Z 5 (op (O a).1)) :
    Holomorphic.DeRhamComplex.forms AmbientModel (U a) 5 :=
  ((150 : ℂ)^2) • Holomorphic.HolomorphicPullback.pullback (f a) (witnessPivotAnalyticMap_contMDiff a) 5
    (exteriorHolomorphicReadout Z (O a).1 5 w)

private theorem pivotChart_pullback_fraction (a : AmbientChartIndex) (w : exteriorForms Z 5 (op (O a).1)) :
    Holomorphic.HolomorphicPullback.pullback (z a) (witnessPivotComplementToNative_contMDiff a) 5
      (Holomorphic.RegularSections.regularHolomorphicSectionMap Y (W a) (r a ^ 2) •
        Holomorphic.HolomorphicPullback.pullback (g a) (analyticOpenMap_holomorphic j (O a).1 (W a)
          (witnessPivotNativeOpen_image_le a)) 5 (exteriorHolomorphicReadout Z (O a).1 5 w)) =
      affinePoleOnOpen a 5 2 (U a) (witnessOriginalPivotNumerator a w) := by
  let η := exteriorHolomorphicReadout Z (O a).1 5 w
  rw [ManifoldHolomorphicModules.pullback_function_smul,pivotReciprocal_eq,pivotComp_form_eq]
  unfold witnessOriginalPivotNumerator affinePoleOnOpen
  have hsm := (Holomorphic.HolomorphicPullback.pullback (i a) (contMDiff_inclusion inf_le_left) 5).map_smul
    ((150 : ℂ)^2) (Holomorphic.HolomorphicPullback.pullback (f a) (witnessPivotAnalyticMap_contMDiff a) 5 η)
  change (((150 : ℂ)^2) • (reciprocalOnIntersection a (U a) ^ 2)) • _ =
    (reciprocalOnIntersection a (U a) ^ 2) • (Holomorphic.HolomorphicPullback.pullback (i a)
      (contMDiff_inclusion inf_le_left) 5 (((150 : ℂ)^2) • (Holomorphic.HolomorphicPullback.pullback (f a)
        (witnessPivotAnalyticMap_contMDiff a) 5 η)))
  rw [hsm]
  let h := Holomorphic.HolomorphicPullback.pullback (i a) (contMDiff_inclusion inf_le_left) 5
    (Holomorphic.HolomorphicPullback.pullback (f a) (witnessPivotAnalyticMap_contMDiff a) 5 η)
  let r₀ := reciprocalOnIntersection a (U a) ^ 2
  apply Holomorphic.HolomorphicPullback.inclusion_injective 5
  apply Algebra.SmoothManifoldForm.ext
  intro x
  apply ContinuousAlternatingMap.ext
  intro v
  let b := Holomorphic.DeRhamComplex.inclusion AmbientModel (T a) 5 h x v
  change (150 : ℂ)^2 * r₀ x * b = r₀ x * ((150 : ℂ)^2 * b)
  rw [mul_comm ((150 : ℂ)^2) (r₀ x),mul_assoc]

theorem witnessOriginalNativeGlobalHolomorphic_chart_fraction
    (s : Γ(Q,⊤)) (a : AmbientChartIndex)
    (hU : Function.Bijective (MumfordUpstream.CubicProjectiveExteriorSections.nativeExteriorSection Z 5 (O a).1))
    (w : exteriorForms Z 5 (op (O a).1))
    (hw : Q.val.map (homOfLE le_top).op s = pivotSectionEquiv a hU w) :
    ambientPoleChartPullback a 5 ⊤ (U a) le_rfl (witnessOriginalNativeGlobalHolomorphic s) =
    affinePoleOnOpen a 5 2 (U a) (witnessOriginalPivotNumerator a w) := by
  let v : Holomorphic.DeRhamComplex.forms (RegularSmoothness.NativeModel Y) (AffineIsoEvaluation.analyticOpen Y ⊤) 5 :=
    ordinaryDoublePoleGlobalHolomorphic Z c V witnessOriginalAlgebraicComplement_disjoint cInvertible 5 s
  have hBase := pivotChartAmbientPullback a v
  change ambientPoleChartPullback a 5 ⊤ (U a) le_rfl (witnessOriginalNativeGlobalHolomorphic s) = _ at hBase
  have h := ordinaryDoublePoleGlobalHolomorphic_restrict_fraction Z c V witnessOriginalAlgebraicComplement_disjoint
    cInvertible 5 s (O a) (W a) (witnessPivotNativeOpen_image_le a) (t a) (ht a) (hreg a) hU w hw
  have h' : Holomorphic.HolomorphicPullback.pullback (Opens.inclusion (SmoothForms.analyticOpen_mono Y
      (le_top : W a ≤ ⊤))) (contMDiff_inclusion _) 5 v =
      Holomorphic.RegularSections.regularHolomorphicSectionMap Y (W a) (r a ^ 2) •
        Holomorphic.HolomorphicPullback.pullback (g a) (analyticOpenMap_holomorphic j (O a).1 (W a)
          (witnessPivotNativeOpen_image_le a)) 5 (exteriorHolomorphicReadout Z (O a).1 5 w) := h
  exact hBase.trans ((congrArg (Holomorphic.HolomorphicPullback.pullback (z a)
    (witnessPivotComplementToNative_contMDiff a) 5) h').trans (pivotChart_pullback_fraction a w))

private theorem witnessOriginalNativePivotSection_bijective (a : AmbientChartIndex) :
    Function.Bijective (nativeExteriorSection Z 5 (O a).1) := by
  let p := a.2
  let f := ambientPivotOver a.1 p
  let _: IsAffine (affineComplexScheme (PivotRing p)).left := inferInstanceAs (IsAffine (Spec (.of (PivotRing p))))
  have h := nativeExteriorSection_bijective_of_affine_embedding f (ambientPivotOrderedKaehlerBasis p) 5
  change Function.Bijective (nativeExteriorSection (Over.mk
    (CubicAlgebraicBaseProjection.cubicAmbientProjection ≫ OAI.PiExponent.ProjectiveLine.structureMap ℂ)) 5 (O a).1)
  rw [← cubicAmbient_structure_eq]
  exact h

def witnessOriginalNativePivotSectionNumerator (a : AmbientChartIndex) :
    Γ(Q,(O a).1) ≃ₗ[Γ(Z.left,(O a).1)] exteriorForms Z 5 (op (O a).1) :=
  (pivotSectionEquiv a (witnessOriginalNativePivotSection_bijective a)).symm

def witnessRawPivotNumerator (s : Γ(Q,⊤)) (a : AmbientChartIndex) : exteriorForms Z 5 (op (O a).1) :=
  witnessOriginalNativePivotSectionNumerator a
    (Q.val.map (homOfLE le_top).op s)

/-- Every original algebraic top coefficient is globally an analytic
double pole on the actual compact witness. -/
def witnessOriginalNativeGlobalOrdinaryPole (s : Γ(Q,⊤)) : GloballyRepresentedPoleForms 5 2 ∅ :=
  witnessOrdinaryPoleOfChartExpressions (witnessOriginalNativeGlobalHolomorphic s)
    (fun a => witnessOriginalPivotNumerator a (witnessRawPivotNumerator s a))
    (fun a => witnessOriginalNativeGlobalHolomorphic_chart_fraction s a (witnessOriginalNativePivotSection_bijective a)
      (witnessRawPivotNumerator s a)
      ((pivotSectionEquiv a (witnessOriginalNativePivotSection_bijective a)).apply_symm_apply _).symm)

theorem witnessOriginalNativeGlobalOrdinaryPole_chart_fraction (s : Γ(Q,⊤)) (a : AmbientChartIndex) :
    ambientPoleChartPullback a 5 ⊤ (U a) le_rfl (witnessOriginalNativeGlobalOrdinaryPole s).val =
      affinePoleOnOpen a 5 2 (U a) (witnessOriginalPivotNumerator a (witnessRawPivotNumerator s a)) :=
  witnessOriginalNativeGlobalHolomorphic_chart_fraction s a (witnessOriginalNativePivotSection_bijective a)
    (witnessRawPivotNumerator s a)
    ((pivotSectionEquiv a (witnessOriginalNativePivotSection_bijective a)).apply_symm_apply _).symm

#print axioms witnessOriginalNativeGlobalHolomorphic_chart_fraction
#print axioms witnessOriginalNativeGlobalOrdinaryPole

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
