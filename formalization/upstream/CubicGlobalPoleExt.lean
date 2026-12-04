import MumfordUpstream.CubicChartTopCoefficient

/-! # The affine numerator coefficients detect the actual global pole form -/

namespace MumfordUpstream.CubicAmbientTopology

open Set TopologicalSpace
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.Analysis.DifferentialForms.Manifold
open scoped ContDiff Manifold

noncomputable section

set_option backward.isDefEq.respectTransparency false

private def analyticChartOpen (a : AmbientChartIndex) : Opens CompactAmbient :=
  ⟨(ambientAnalyticChart a).source, (ambientAnalyticChart a).open_source⟩

private abbrev chartWhole (a : AmbientChartIndex) := chartPreimageOpen a ⊤

private def chartComplementToModel (a : AmbientChartIndex) :
    (↥(analyticChartOpen a ⊓ ambientComplement)) → ↥(chartWhole a ⊓ affineComplement a) := fun x =>
  ⟨ambientAnalyticChart a x.val, trivial, by
    have he : ambientChartParametrization a (ambientAnalyticChart a x.val) = x.val := by
      rw [← ambientAnalyticChart_symm_apply]
      exact (ambientAnalyticChart a).left_inv x.property.1
    rw [affineComplement_preimage]
    exact show ambientChartParametrization a (ambientAnalyticChart a x.val) ∈ ambientComplement from
      he.symm ▸ x.property.2⟩

private theorem chartComplementToModel_contMDiff (a : AmbientChartIndex) :
    ContMDiff 𝓘(ℂ, AmbientModel) 𝓘(ℂ, AmbientModel) ∞ (chartComplementToModel a) := by
  rw [← ContMDiff.subtypeVal_comp_iff]
  have ha : ambientAnalyticChart a ∈ atlas AmbientModel CompactAmbient := ⟨a, rfl⟩
  have h := contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas
    (I := 𝓘(ℂ, AmbientModel)) (n := ∞) ha)
  exact h.comp_contMDiff contMDiff_subtype_val (fun x => x.property.1)

theorem complementForm_eq_zero_of_chart_pullbacks (p : ℕ)
    (form : HolomorphicFormsOnAmbientComplementOpen ⊤ p)
    (h : ∀ a : AmbientChartIndex, ambientPoleChartPullback a p ⊤ (chartWhole a) le_rfl form = 0) :
    form = 0 := by
  let U (a : AmbientChartIndex) := analyticChartOpen a ⊓ ambientComplement
  have hcover : iSup U = (⊤ : Opens CompactAmbient) ⊓ ambientComplement := by
    ext x
    simp only [Opens.coe_iSup, mem_iUnion]
    exact ⟨fun ⟨_, hx⟩ => ⟨trivial, hx.2⟩, fun hx => by
      obtain ⟨a, ha⟩ := ambientAnalyticCharts_cover x
      exact ⟨a, ha, hx.2⟩⟩
  have hle (a : AmbientChartIndex) : U a ≤ (⊤ : Opens CompactAmbient) ⊓ ambientComplement :=
    inf_le_inf_right _ le_top
  have hz (a : AmbientChartIndex) : holomorphicOpenRestriction (hle a) p form = 0 := by
    have he := congrArg (Holomorphic.HolomorphicPullback.pullback (chartComplementToModel a)
      (chartComplementToModel_contMDiff a) p) (h a)
    rw [map_zero] at he
    have hcomp : chartParametrizationOnComplement a ⊤ (chartWhole a) le_rfl ∘ chartComplementToModel a =
        Opens.inclusion (hle a) := by
      funext x
      apply Subtype.ext
      change ambientChartParametrization a (ambientAnalyticChart a x.val) = x.val
      rw [← ambientAnalyticChart_symm_apply]
      exact (ambientAnalyticChart a).left_inv x.property.1
    unfold ambientPoleChartPullback at he
    rw [← Holomorphic.HolomorphicPullback.pullback_comp] at he
    unfold holomorphicOpenRestriction
    convert he using 2
    have same (f g : U a → ↥((⊤ : Opens CompactAmbient) ⊓ ambientComplement))
        (hf : ContMDiff 𝓘(ℂ, AmbientModel) 𝓘(ℂ, AmbientModel) ∞ f)
        (hg : ContMDiff 𝓘(ℂ, AmbientModel) 𝓘(ℂ, AmbientModel) ∞ g) (hfg : f = g) :
        Holomorphic.HolomorphicPullback.pullback f hf p = Holomorphic.HolomorphicPullback.pullback g hg p := by
      subst g
      rfl
    exact same _ _ _ _ hcomp.symm
  have hglue (V : Opens CompactAmbient) (hV : iSup U = V) (hVle : ∀ a, U a ≤ V)
      (f : Holomorphic.DeRhamComplex.forms AmbientModel V p)
      (hf : ∀ a, holomorphicOpenRestriction (hVle a) p f = 0) : f = 0 := by
    subst V
    obtain ⟨g, _, hg⟩ := Holomorphic.LocalDescent.existsUnique_holomorphicForm_glue AmbientModel CompactAmbient p U
      (fun _ => 0) (by intro i j; simp)
    exact (hg f hf).trans (hg 0 (by intro a; simp)).symm
  exact hglue _ hcover hle form hz

set_option maxHeartbeats 1100000 in
/-- A degree-five pole form vanishes if its scalar numerator in each affine
coordinate volume is identically zero. -/
theorem globalPoleForm_eq_zero_of_coefficients (k : ℕ) (S : Set CompactAmbient)
    (form : GloballyRepresentedPoleForms 5 k S)
    (frame : AmbientChartIndex → Module.Basis (Fin 5) ℂ AmbientModel)
    (h : ∀ a x, globalChartNumeratorValue a 5 k S form (frame a) x = 0) : form = 0 := by
  apply Subtype.ext
  apply complementForm_eq_zero_of_chart_pullbacks 5 form.val
  intro a
  rw [globalChartNumerator_fraction]
  have hn : (globalChartNumerator a 5 k S form).val = 0 := by
    apply (Holomorphic.CoefficientMem.holomorphicCoefficientsEquivForms (chartWhole a) 5).symm.injective
    apply Subtype.ext
    funext x
    apply ContinuousAlternatingMap.ext
    intro v
    change globalChartNumeratorValue a 5 k S form v x.val = 0
    rw [globalChartNumeratorValue_top_of_basis a k S form (frame a), h, zero_mul]
  rw [hn, map_zero]

#print axioms globalPoleForm_eq_zero_of_coefficients

end

end MumfordUpstream.CubicAmbientTopology
