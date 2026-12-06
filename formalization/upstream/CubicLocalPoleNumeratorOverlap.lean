import MumfordUpstream.CubicChartNumeratorOverlap
import OAI.Analysis.DifferentialForms.Manifold.IntrinsicOpenTangent

/-! A pole numerator's vanishing can be tested in one local chart.
The numerator on any other chart differs by the ordinary pullback and
the power of its nonvanishing defining factor. -/

namespace MumfordUpstream.CubicAmbientTopology

open CategoryTheory TopologicalSpace Set
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.Analysis.DifferentialForms.Manifold
open OAI.Analysis.DifferentialForms.Manifold.Algebra
open scoped ContDiff Manifold

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1650000

variable {a b : AmbientChartIndex} {p k : ℕ} {W : Opens CompactAmbient}
  {form : HolomorphicFormsOnAmbientComplementOpen W p} {x y : AmbientModel}

private theorem pointTransition (hxy : ambientChartParametrization a x = ambientChartParametrization b y) :
    x ∈ transitionOpen a b ∧ chartTransition a b x = y := by
  have hy : ambientChartParametrization b y ∈ (ambientAnalyticChart b).source := by
    rw [ambientAnalyticChart_source]
    exact mem_range_self y
  refine ⟨?_,?_⟩
  · change x ∈ ((ambientAnalyticChart a).symm.trans (ambientAnalyticChart b)).source
    rw [OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage, ambientAnalyticChart_symm_apply]
    exact ⟨by simp [ambientAnalyticChart_target], hxy.symm ▸ hy⟩
  · rw [chartTransition, OpenPartialHomeomorph.trans_apply, ambientAnalyticChart_symm_apply,
      hxy, ← ambientAnalyticChart_symm_apply b]
    exact (ambientAnalyticChart b).right_inv (by simp [ambientAnalyticChart_target])

private theorem transition_param (a b : AmbientChartIndex) (z : transitionOpen a b) :
    ambientChartParametrization b (chartTransition a b z.val) = ambientChartParametrization a z.val := by
  have hz := z.property
  change z.val ∈ ((ambientAnalyticChart a).symm.trans (ambientAnalyticChart b)).source at hz
  rw [OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage, ambientAnalyticChart_symm_apply] at hz
  rw [chartTransition, OpenPartialHomeomorph.trans_apply, ambientAnalyticChart_symm_apply,
    ← ambientAnalyticChart_symm_apply b]
  exact (ambientAnalyticChart b).left_inv hz.2

/-- If both representations have the same underlying complement form
and chart centre, vanishing of the second numerator implies vanishing
of the first. -/
theorem localPoleNumerator_zero_of_same_point
    (r : LocalPoleRepresentation a p k ∅ W form x) (s : LocalPoleRepresentation b p k ∅ W form y)
    (hxy : ambientChartParametrization a x = ambientChartParametrization b y)
    (hs : Holomorphic.DeRhamComplex.inclusion AmbientModel s.domain p
      s.numerator.val ⟨y,s.point_mem⟩ = 0) :
    Holomorphic.DeRhamComplex.inclusion AmbientModel r.domain p
      r.numerator.val ⟨x,r.point_mem⟩ = 0 := by
  let T := transitionOpen a b
  let S : Set T := (fun z : T => z.val) ⁻¹' (r.domain : Set AmbientModel) ∩
    (fun z : T => (transitionOnOpen a b z).val) ⁻¹' (s.domain : Set AmbientModel)
  have hS : IsOpen S :=
    (r.domain.isOpen.preimage continuous_subtype_val).inter
      (s.domain.isOpen.preimage
        (continuous_subtype_val.comp (transitionOnOpen_contMDiff a b).continuous))
  let U : Opens AmbientModel := ⟨Subtype.val '' S, T.isOpenEmbedding'.isOpenMap _ hS⟩
  have hUT : U ≤ T := by
    rintro _ ⟨z,_,rfl⟩
    exact z.property
  have hUr : U ≤ r.domain := by
    rintro _ ⟨z,hz,rfl⟩
    exact hz.1
  let g : U → s.domain := fun z =>
    ⟨chartTransition a b z.val, by
      obtain ⟨w, hw, hz⟩ := z.property
      rw [← hz]
      exact hw.2⟩
  have hg : ContMDiff 𝓘(ℂ, AmbientModel) 𝓘(ℂ, AmbientModel) ∞ g := by
    rw [← ContMDiff.subtypeVal_comp_iff]
    change ContMDiff 𝓘(ℂ, AmbientModel) 𝓘(ℂ, AmbientModel) ∞
      ((Subtype.val : chartPreimageOpen b ⊤ → AmbientModel) ∘ transitionOnOpen a b ∘ Opens.inclusion hUT)
    exact contMDiff_subtype_val.comp ((transitionOnOpen_contMDiff a b).comp (contMDiff_inclusion hUT))
  let g' : ↥(U ⊓ affineComplement a) → ↥(s.domain ⊓ affineComplement b) := fun z =>
    ⟨(g ⟨z.val,z.property.1⟩).val, (g ⟨z.val,z.property.1⟩).property, by
      change ambientDefiningFunction b (chartTransition a b z.val) ≠ 0
      rw [ambientDefiningFunction_eq_mul_factor a b z.val (hUT z.property.1)]
      exact mul_ne_zero (ambientDefiningFactor_ne_zero a b z.val (hUT z.property.1)) z.property.2⟩
  have hg' : ContMDiff 𝓘(ℂ, AmbientModel) 𝓘(ℂ, AmbientModel) ∞ g' := by
    rw [← ContMDiff.subtypeVal_comp_iff]
    change ContMDiff 𝓘(ℂ, AmbientModel) 𝓘(ℂ, AmbientModel) ∞
      ((Subtype.val : s.domain → AmbientModel) ∘ g ∘
        (Opens.inclusion inf_le_left : ↥(U ⊓ affineComplement a) → U))
    exact contMDiff_subtype_val.comp (hg.comp (contMDiff_inclusion inf_le_left))
  let j : U → T := Opens.inclusion hUT
  let u := (transitionFactorOnOpen a b).comp ⟨j,contMDiff_inclusion hUT⟩
  have hu (z : U) : u z ≠ 0 := ambientDefiningFactor_ne_zero a b z.val (hUT z.property)
  have he (z : U) :
      ambientDefiningFunction b (g z).val = u z * ambientDefiningFunction a z.val :=
    ambientDefiningFunction_eq_mul_factor a b z.val (hUT z.property)
  let hUW := hUr.trans r.le_preimage
  have hfr :
      ambientPoleChartPullback a p W U hUW form =
        affinePoleOnOpen a p k U (holomorphicOpenRestriction hUr p r.numerator.val) := by
    rw [ambientPoleChartPullback_restrictChart a p W hUr r.le_preimage, r.pullback_eq,
      affinePoleOnOpen_natural a p k hUr]
  have hfs :
      ambientPoleChartPullback a p W U hUW form =
        Holomorphic.HolomorphicPullback.pullback g' hg' p
          (ambientPoleChartPullback b p W s.domain s.le_preimage form) := by
    unfold ambientPoleChartPullback
    rw [← Holomorphic.HolomorphicPullback.pullback_comp]
    have h : chartParametrizationOnComplement a W U hUW =
        chartParametrizationOnComplement b W s.domain s.le_preimage ∘ g' := by
      funext z
      exact Subtype.ext (transition_param a b ⟨z.val,hUT z.property.1⟩).symm
    have same (v w : ↥(U ⊓ affineComplement a) → ↥(W ⊓ ambientComplement))
        (hv : ContMDiff 𝓘(ℂ, AmbientModel) 𝓘(ℂ, AmbientModel) ∞ v)
        (hw : ContMDiff 𝓘(ℂ, AmbientModel) 𝓘(ℂ, AmbientModel) ∞ w) (he : v = w) :
        Holomorphic.HolomorphicPullback.pullback v hv p form =
          Holomorphic.HolomorphicPullback.pullback w hw p form := by
      subst w
      rfl
    exact same _ _ _ _ h
  have hη :
      Holomorphic.HolomorphicPullback.pullback g hg p s.numerator.val =
        (u ^ k) • holomorphicOpenRestriction hUr p r.numerator.val := by
    apply affinePoleOnOpen_injective a p k U
    rw [affinePoleOnOpen_pullback_of_factor a b p k g g' hg hg' rfl u hu he,
      affinePoleOnOpen_function_smul, ← s.pullback_eq, ← hfs, hfr]
  obtain ⟨hxT,hgxy⟩ := pointTransition hxy
  have hx : x ∈ U :=
    ⟨⟨x,hxT⟩,⟨r.point_mem,show chartTransition a b x ∈ s.domain from hgxy.symm ▸ s.point_mem⟩,rfl⟩
  let z : U := ⟨x,hx⟩
  have hgy : g z = ⟨y,s.point_mem⟩ := Subtype.ext hgxy
  have hι := congrArg (fun η => Holomorphic.DeRhamComplex.inclusion AmbientModel U p η z) hη
  rw [Holomorphic.HolomorphicPullback.pullback_inclusion,
    SmoothManifoldForm.pullback_apply, hgy, hs] at hι
  have hι' : Holomorphic.DeRhamComplex.inclusion AmbientModel U p
      (holomorphicOpenRestriction hUr p r.numerator.val) z = 0 := by
    have hscaled : (u z) ^ k • Holomorphic.DeRhamComplex.inclusion AmbientModel U p
        (holomorphicOpenRestriction hUr p r.numerator.val) z = 0 := hι.symm
    exact (smul_eq_zero.mp hscaled).resolve_left (pow_ne_zero _ (hu z))
  rw [holomorphicOpenRestriction, Holomorphic.HolomorphicPullback.pullback_inclusion,
    SmoothManifoldForm.pullback_apply] at hι'
  let i : U → r.domain := Opens.inclusion hUr
  have hi : Function.Surjective (mfderiv 𝓘(ℝ, AmbientModel) 𝓘(ℝ, AmbientModel) i z) := by
    let e := IntrinsicOpenTangent.intrinsicOpenTangentEquiv (E := AmbientModel) z
    let f := IntrinsicOpenTangent.intrinsicOpenTangentEquiv (E := AmbientModel) (i z)
    have hc : e.toContinuousLinearMap =
        f.toContinuousLinearMap.comp (mfderiv 𝓘(ℝ, AmbientModel) 𝓘(ℝ, AmbientModel) i z) :=
      mfderiv_comp z (contMDiff_subtype_val.mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0))
        ((contMDiff_inclusion hUr).mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0))
    intro v
    refine ⟨e.symm (f v),f.injective ?_⟩
    exact (congrArg (fun l => l (e.symm (f v))) hc).symm.trans (e.apply_symm_apply _)
  ext v
  obtain ⟨w,hw⟩ : ∃ w : Fin p → TangentSpace 𝓘(ℂ, AmbientModel) z,
      (fun j => mfderiv 𝓘(ℝ, AmbientModel) 𝓘(ℝ, AmbientModel) i z (w j)) = v :=
    (Function.Surjective.piMap fun _ => hi) v
  have hv := congrArg (fun t => t w) hι'
  change Holomorphic.DeRhamComplex.inclusion AmbientModel r.domain p r.numerator.val (i z)
    (fun j => mfderiv 𝓘(ℝ, AmbientModel) 𝓘(ℝ, AmbientModel) i z (w j)) = 0 at hv
  rwa [hw] at hv

#print axioms localPoleNumerator_zero_of_same_point

end
end MumfordUpstream.CubicAmbientTopology
