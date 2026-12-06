import MumfordUpstream.CubicMovingOddNumerator
import MumfordUpstream.CubicGlobalPoleExt

/-! Moving global top-pole sections are detected by their affine
numerators and by the common finite homogeneous numerator. -/

namespace MumfordUpstream.CubicAmbientTopology

open CategoryTheory Filter Set TopologicalSpace
open Mumford.Cubic Mumford.CubicPlaneConfiguration
open MumfordUpstream.CubicProjectiveTopology MumfordUpstream.ProjectiveHypersurfaceFilteredPoles
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.Analysis.DifferentialForms.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000

private abbrev A (q : CubicPlaneParameter) := movingCubicDivisorAtlas q
private abbrev O (q : CubicPlaneParameter) := (⊤ : Opens ambientTop) ⊓ movingCubicComplement q
private abbrev T (q : CubicPlaneParameter) (a : AmbientChartIndex) := divisorChartComplement (A q) a
private abbrev V (q : CubicPlaneParameter) (a : AmbientChartIndex) := divisorChartPreimage (A q) a ⊤
private def analyticChartOpen (a : AmbientChartIndex) : Opens ambientTop :=
  ⟨(ambientAnalyticChart a).source,(ambientAnalyticChart a).open_source⟩

private def movingComplementToModel (q : CubicPlaneParameter) (a : AmbientChartIndex) :
    ↥(analyticChartOpen a ⊓ movingCubicComplement q) → ↥(V q a ⊓ T q a) := fun x =>
  ⟨ambientAnalyticChart a x.val,trivial,by
    have he : ambientChartParametrization a (ambientAnalyticChart a x.val) = x.val := by
      rw [← ambientAnalyticChart_symm_apply]
      exact (ambientAnalyticChart a).left_inv x.property.1
    change (A q).equation a (ambientAnalyticChart a x.val) ≠ 0
    apply ((A q).equationComplement a _).mpr
    change ambientChartParametrization a (ambientAnalyticChart a x.val) ∈ (movingCubicComplement q : Set ambientTop)
    rw [he]
    exact x.property.2⟩

private theorem movingComplementToModel_contMDiff (q : CubicPlaneParameter) (a : AmbientChartIndex) :
    ContMDiff 𝓘(ℂ, AmbientModel) 𝓘(ℂ, AmbientModel) ∞ (movingComplementToModel q a) := by
  rw [← ContMDiff.subtypeVal_comp_iff]
  have ha : ambientAnalyticChart a ∈ atlas AmbientModel CompactAmbient := ⟨a,rfl⟩
  have h := contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (I := 𝓘(ℂ, AmbientModel)) (n := ∞) ha)
  exact h.comp_contMDiff contMDiff_subtype_val (fun x => x.property.1)

theorem movingComplementForm_eq_zero_of_chart_pullbacks (q : CubicPlaneParameter) (p : ℕ)
    (form : Holomorphic.DeRhamComplex.forms AmbientModel (O q) p)
    (h : ∀ a : AmbientChartIndex, divisorChartPullback (A q) a ⊤ (V q a) le_rfl p form = 0) :
    form = 0 := by
  let U (a : AmbientChartIndex) := analyticChartOpen a ⊓ movingCubicComplement q
  have hcover : iSup U = O q := by
    ext x
    simp only [Opens.coe_iSup,mem_iUnion]
    exact ⟨fun ⟨_,hx⟩ => ⟨trivial,hx.2⟩,fun hx => by
      obtain ⟨a,ha⟩ := ambientAnalyticCharts_cover x
      exact ⟨a,ha,hx.2⟩⟩
  have hle (a : AmbientChartIndex) : U a ≤ O q := inf_le_inf_right _ le_top
  have hz (a : AmbientChartIndex) : holomorphicOpenRestriction (hle a) p form = 0 := by
    have he := congrArg (Holomorphic.HolomorphicPullback.pullback (movingComplementToModel q a)
      (movingComplementToModel_contMDiff q a) p) (h a)
    rw [map_zero] at he
    unfold divisorChartPullback at he
    rw [← Holomorphic.HolomorphicPullback.pullback_comp] at he
    unfold holomorphicOpenRestriction
    convert he using 2
    have same (f g : U a → O q)
        (hf : ContMDiff 𝓘(ℂ, AmbientModel) 𝓘(ℂ, AmbientModel) ∞ f)
        (hg : ContMDiff 𝓘(ℂ, AmbientModel) 𝓘(ℂ, AmbientModel) ∞ g) (hfg : f = g) :
        Holomorphic.HolomorphicPullback.pullback f hf p = Holomorphic.HolomorphicPullback.pullback g hg p := by
      subst g
      rfl
    exact same _ _ _ _ (funext fun x => Subtype.ext (by
      change x.val = ambientChartParametrization a (ambientAnalyticChart a x.val)
      rw [← ambientAnalyticChart_symm_apply]
      exact ((ambientAnalyticChart a).left_inv x.property.1).symm))
  have hGlue (W : Opens ambientTop) (hW : iSup U = W) (hWle : ∀ a, U a ≤ W)
      (f : Holomorphic.DeRhamComplex.forms AmbientModel W p)
      (hf : ∀ a, holomorphicOpenRestriction (hWle a) p f = 0) : f = 0 := by
    subst W
    obtain ⟨g,_,hg⟩ := Holomorphic.LocalDescent.existsUnique_holomorphicForm_glue AmbientModel CompactAmbient p U
      (fun _ => 0) (by intro i j; simp)
    exact (hg f hf).trans (hg 0 (by intro a; simp)).symm
  exact hGlue _ hcover hle form hz

private theorem gluedTopNumerator_infinity_eq_zero (η : TopChartNumerators) (hT : TopChartNumeratorTransition η)
    (h : gluedTopNumerator η false = 0) (k : ℂ) (v : Fibre) : gluedTopNumerator η true (k,v) = 0 := by
  by_cases hv : v = 0
  · simp [hv,gluedTopNumerator]
  have hC : Continuous (fun t : ℂ => gluedTopNumerator η true (t,v)) := by
    apply Differentiable.continuous (𝕜 := ℂ)
    apply differentiableOn_univ.mp
    apply (gluedTopNumerator_differentiableOn η hT true).comp
    · exact (differentiable_id.prodMk (differentiable_const v)).differentiableOn
    · exact fun _ _ => hv
  have hD : Dense ({0}ᶜ : Set ℂ) := dense_compl_singleton 0
  have hs : ({0}ᶜ : Set ℂ) ⊆ {t | gluedTopNumerator η true (t,v) = 0} := by
    intro t ht
    change gluedTopNumerator η true (t,v) = 0
    rw [gluedTopNumerator_baseTransition η hT t ht v,h]
    simp
  exact (closure_minimal hs (isClosed_eq hC continuous_const)) (hD k)

/-- Vanishing of the finite homogeneous numerator kills the entire
global moving double pole. -/
theorem movingDoublePole_eq_zero_of_finiteNumerator_eq_zero
    (q : CubicPlaneParameter) (S : Set CompactAmbient)
    (form : Holomorphic.DeRhamComplex.forms AmbientModel (O q) 5) (h : PoleTest (A q) 5 2 S ⊤ form)
    (hN : (movingDoublePoleCharts q S form h).finite = 0) : form = 0 := by
  apply movingComplementForm_eq_zero_of_chart_pullbacks q 5 form
  rintro a
  let η := movingTopChartNumerators q S form h
  let hT := movingTopChartNumerators_transition q S form h
  have hScalar (x : AmbientModel) : chartTopNumeratorValue η a (normalizedPatchFrame a.2) x = 0 := by
    rcases a with ⟨b,p⟩
    obtain ⟨u,hu,he⟩ := homogeneousChartLift_exists p x
    have hz : gluedTopNumerator η b u = 0 := by
      cases b
      · exact congrFun hN u
      · exact gluedTopNumerator_infinity_eq_zero η hT hN u.1 u.2
    have hC := gluedTopNumerator_eq_chart η hT b u p (hu.symm ▸ one_ne_zero)
    rw [hz,topNumeratorOnHomogeneousChart,hu,mul_one,he] at hC
    exact ((mul_eq_zero.mp hC.symm).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)))
  rw [movingGlobalChartNumerator_fraction q a 5 2 S form h]
  have hNum : movingGlobalChartNumerator q a 5 2 S form h = 0 := by
    apply (Holomorphic.CoefficientMem.holomorphicCoefficientsEquivForms (V q a) 5).symm.injective
    apply Subtype.ext
    funext x
    apply ContinuousAlternatingMap.ext
    intro v
    change chartTopNumeratorValue η a v x.val = 0
    rw [chartTopNumeratorValue_top_of_basis η a (normalizedPatchFrame a.2),hScalar,zero_mul]
  rw [hNum,map_zero]

#print axioms movingDoublePole_eq_zero_of_finiteNumerator_eq_zero

end
end MumfordUpstream.CubicAmbientTopology
