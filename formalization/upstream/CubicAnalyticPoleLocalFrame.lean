import MumfordUpstream.CubicChartNumeratorOverlap
import MumfordUpstream.CubicChartCoefficientPullback

/-! # Local frames for the genuine analytic pole sheaf -/

namespace MumfordUpstream.CubicAmbientTopology

open TopologicalSpace Set CategoryTheory
open OAI.AlgebraicGeometry.Comparison.Betti
open scoped ContDiff Manifold

noncomputable section

set_option backward.isDefEq.respectTransparency false

private theorem chart_contMDiffOn (a : AmbientChartIndex) :
    ContMDiffOn 𝓘(ℂ, AmbientModel) 𝓘(ℂ, AmbientModel) ∞ (ambientAnalyticChart a)
      (ambientAnalyticChart a).source := by
  have ha : ambientAnalyticChart a ∈ atlas AmbientModel CompactAmbient := ⟨a, rfl⟩
  exact contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas
    (I := 𝓘(ℂ, AmbientModel)) (n := ∞) ha)

variable (a : AmbientChartIndex) (W : Opens CompactAmbient)
  (hw : (W : Set CompactAmbient) ⊆ (ambientAnalyticChart a).source)

private abbrev modelDom := chartPreimageOpen a W
private abbrev modelComplement := chartPreimageOpen a W ⊓ affineComplement a
private abbrev ambientDomComplement := W ⊓ ambientComplement

include hw in
private theorem chart_apply_param (z : W) :
    ambientChartParametrization a (ambientAnalyticChart a z.val) = z.val := by
  rw [← ambientAnalyticChart_symm_apply a]
  exact (ambientAnalyticChart a).left_inv (hw z.property)

private def chartOnAmbientComplement :
    (↥(ambientDomComplement W)) → ↥(modelComplement a W) := fun z =>
  let he := chart_apply_param a W hw (⟨z.val, z.property.1⟩ : W)
  ⟨ambientAnalyticChart a z.val, by
    change ambientChartParametrization a (ambientAnalyticChart a z.val) ∈ W
    rw [he]
    exact z.property.1, by
    rw [affineComplement_preimage, Set.mem_preimage, he]
    exact z.property.2⟩

private theorem chartOnAmbientComplement_contMDiff :
    ContMDiff 𝓘(ℂ, AmbientModel) 𝓘(ℂ, AmbientModel) ∞ (chartOnAmbientComplement a W hw) := by
  rw [← ContMDiff.subtypeVal_comp_iff]
  exact (chart_contMDiffOn a).comp_contMDiff contMDiff_subtype_val (fun z => hw z.property.1)

private abbrev LocalForms (V : Opens AmbientModel) (p : ℕ) := Holomorphic.DeRhamComplex.forms AmbientModel V p

private def rawLocalPole (p k : ℕ) (η : LocalForms (modelDom a W) p) :
    HolomorphicFormsOnAmbientComplementOpen W p :=
  Holomorphic.HolomorphicPullback.pullback (chartOnAmbientComplement a W hw)
    (chartOnAmbientComplement_contMDiff a W hw) p (affinePoleOnOpen a p k (modelDom a W) η)

include hw in
private theorem chartPreimage_le_overlap (b : AmbientChartIndex) :
    chartPreimageOpen b W ≤ transitionOpen b a := by
  intro x hx
  change x ∈ ((ambientAnalyticChart b).symm.trans (ambientAnalyticChart a)).source
  rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source, ambientAnalyticChart_target,
    mem_inter_iff, Set.mem_preimage, ambientAnalyticChart_symm_apply]
  exact ⟨mem_univ x, hw hx⟩

def localTransition (b : AmbientChartIndex) :
    modelDom b W → modelDom a W := fun x =>
  ⟨ambientAnalyticChart a (ambientChartParametrization b x.val),
    by
      change ambientChartParametrization a (ambientAnalyticChart a (ambientChartParametrization b x.val)) ∈ W
      rw [chart_apply_param a W hw (⟨ambientChartParametrization b x.val, x.property⟩ : W)]
      exact x.property⟩

private theorem localTransition_contMDiff (b : AmbientChartIndex) :
    ContMDiff 𝓘(ℂ, AmbientModel) 𝓘(ℂ, AmbientModel) ∞ (localTransition a W hw b) := by
  rw [← ContMDiff.subtypeVal_comp_iff]
  exact (chart_contMDiffOn a).comp_contMDiff
    ((ambientChartParametrization_contMDiff b).comp contMDiff_subtype_val)
    (fun x => hw x.property)

private def localTransitionOnComplement (b : AmbientChartIndex) :
    (↥(modelComplement b W)) → ↥(modelComplement a W) :=
  chartOnAmbientComplement a W hw ∘ chartParametrizationOnComplement b W (modelDom b W) le_rfl

private theorem localTransitionOnComplement_contMDiff (b : AmbientChartIndex) :
    ContMDiff 𝓘(ℂ, AmbientModel) 𝓘(ℂ, AmbientModel) ∞ (localTransitionOnComplement a W hw b) :=
  (chartOnAmbientComplement_contMDiff a W hw).comp
    (chartParametrizationOnComplement_contMDiff b W (modelDom b W) le_rfl)

private def localDefiningFactor (b : AmbientChartIndex) :
    C^∞⟮𝓘(ℂ, AmbientModel), modelDom b W; 𝓘(ℂ), ℂ⟯ :=
  (transitionFactorOnOpen b a).comp ⟨Opens.inclusion (chartPreimage_le_overlap a W hw b),
    contMDiff_inclusion (chartPreimage_le_overlap a W hw b)⟩

private theorem localDefiningFactor_ne_zero (b : AmbientChartIndex) (x : modelDom b W) :
    localDefiningFactor a W hw b x ≠ 0 :=
  ambientDefiningFactor_ne_zero b a x.val (chartPreimage_le_overlap a W hw b x.property)

private theorem localTransition_exact (b : AmbientChartIndex) (x : modelDom b W) :
    ambientDefiningFunction a (localTransition a W hw b x).val =
      localDefiningFactor a W hw b x * ambientDefiningFunction b x.val := by
  change ambientDefiningFunction a (ambientAnalyticChart a (ambientChartParametrization b x.val)) =
    ambientDefiningFactor b a x.val * ambientDefiningFunction b x.val
  rw [← ambientAnalyticChart_symm_apply b, ← OpenPartialHomeomorph.trans_apply]
  exact ambientDefiningFunction_eq_mul_factor b a x.val (chartPreimage_le_overlap a W hw b x.property)

private def reciprocalFactor (b : AmbientChartIndex) :
    C^∞⟮𝓘(ℂ, AmbientModel), modelDom b W; 𝓘(ℂ), ℂ⟯ :=
  ⟨fun x => (localDefiningFactor a W hw b x)⁻¹,
    (localDefiningFactor a W hw b).contMDiff.inv₀ (localDefiningFactor_ne_zero a W hw b)⟩

/-- The change of numerator when a pole form is expressed in a second
affine chart. The inverse defining factor accounts for the pole order. -/
def localNumeratorTransition (b : AmbientChartIndex) (p k : ℕ)
    (η : LocalForms (modelDom a W) p) : LocalForms (modelDom b W) p :=
  reciprocalFactor a W hw b ^ k • Holomorphic.HolomorphicPullback.pullback
    (localTransition a W hw b) (localTransition_contMDiff a W hw b) p η

set_option maxHeartbeats 1500000 in
private theorem rawLocalPole_fraction (b : AmbientChartIndex) (p k : ℕ)
    (η : LocalForms (modelDom a W) p) :
    ambientPoleChartPullback b p W (modelDom b W) le_rfl (rawLocalPole a W hw p k η) =
      affinePoleOnOpen b p k (modelDom b W) (localNumeratorTransition a W hw b p k η) := by
  let U := modelDom b W
  let g := localTransition a W hw b
  let g' := localTransitionOnComplement a W hw b
  let u := localDefiningFactor a W hw b
  let r := reciprocalFactor a W hw b
  let f := Holomorphic.HolomorphicPullback.pullback g (localTransition_contMDiff a W hw b) p η
  let hcomp : (Opens.inclusion inf_le_left : (↥(modelComplement a W)) → modelDom a W) ∘ g' =
      g ∘ (Opens.inclusion inf_le_left : (↥(modelComplement b W)) → modelDom b W) := rfl
  have he := affinePoleOnOpen_pullback_of_factor b a p k g g' (localTransition_contMDiff a W hw b)
    (localTransitionOnComplement_contMDiff a W hw b) hcomp u (localDefiningFactor_ne_zero a W hw b)
    (localTransition_exact a W hw b) η
  let j : C^∞⟮𝓘(ℂ, AmbientModel), (↥(modelComplement b W)); 𝓘(ℂ, AmbientModel), U⟯ :=
    ⟨Opens.inclusion inf_le_left, contMDiff_inclusion inf_le_left⟩
  have hru : (r ^ k).comp j * (u ^ k).comp j = 1 := by
    apply ContMDiffMap.ext
    intro y
    change (u (j y))⁻¹ ^ k * u (j y) ^ k = 1
    rw [← mul_pow, inv_mul_cancel₀ (localDefiningFactor_ne_zero a W hw b (j y)), one_pow]
  change ambientPoleChartPullback b p W U le_rfl (rawLocalPole a W hw p k η) =
    affinePoleOnOpen b p k U (r ^ k • f)
  rw [affinePoleOnOpen_function_smul, show affinePoleOnOpen b p k U f = _ from he, smul_smul]
  change _ = ((r ^ k).comp j * (u ^ k).comp j) • _
  rw [hru, one_smul]
  unfold ambientPoleChartPullback rawLocalPole
  exact (Holomorphic.HolomorphicPullback.pullback_comp _ _ _ _ p _).symm

private theorem rawLocalPole_mem (b : AmbientChartIndex) (p k : ℕ)
    (η : LocalForms (modelDom a W) p) (x : AmbientModel) (hx : x ∈ modelDom b W) :
    Nonempty (LocalPoleRepresentation b p k ∅ W (rawLocalPole a W hw p k η) x) := by
  refine ⟨⟨modelDom b W, hx, le_rfl, ⟨localNumeratorTransition a W hw b p k η, ?_⟩, ?_⟩⟩
  · intro y hy
    exact (show False from hy).elim
  · exact rawLocalPole_fraction a W hw b p k η

/-- Every holomorphic numerator on the chart preimage of an open lying in
one affine chart defines an actual section of the analytic pole sheaf. -/
def localPoleFromNumerator (p k : ℕ) (η : LocalForms (modelDom a W) p) :
    ambientPoleFormsOnOpen p k ∅ W :=
  ⟨rawLocalPole a W hw p k η, fun b x hx => rawLocalPole_mem a W hw b p k η x hx⟩

theorem localPoleFromNumerator_other_chart_fraction (b : AmbientChartIndex) (p k : ℕ)
    (η : LocalForms (modelDom a W) p) :
    ambientPoleChartPullback b p W (modelDom b W) le_rfl (localPoleFromNumerator a W hw p k η).val =
      affinePoleOnOpen b p k (modelDom b W) (localNumeratorTransition a W hw b p k η) :=
  rawLocalPole_fraction a W hw b p k η

set_option maxHeartbeats 900000 in
theorem localPoleFromNumerator_fraction (p k : ℕ) (η : LocalForms (modelDom a W) p) :
    ambientPoleChartPullback a p W (modelDom a W) le_rfl (localPoleFromNumerator a W hw p k η).val =
      affinePoleOnOpen a p k (modelDom a W) η := by
  change ambientPoleChartPullback a p W (modelDom a W) le_rfl (rawLocalPole a W hw p k η) = _
  unfold ambientPoleChartPullback rawLocalPole
  rw [← Holomorphic.HolomorphicPullback.pullback_comp]
  have he : chartOnAmbientComplement a W hw ∘
      chartParametrizationOnComplement a W (modelDom a W) le_rfl = id := by
    funext x
    apply Subtype.ext
    change ambientAnalyticChart a (ambientChartParametrization a x.val) = x.val
    rw [← ambientAnalyticChart_symm_apply]
    exact (ambientAnalyticChart a).right_inv (by rw [ambientAnalyticChart_target]; trivial)
  let X := ↥(modelComplement a W)
  let hf := (chartOnAmbientComplement_contMDiff a W hw).comp
    (chartParametrizationOnComplement_contMDiff a W (modelDom a W) le_rfl)
  have equalPullback (f : X → X) (hf' : ContMDiff 𝓘(ℂ, AmbientModel) 𝓘(ℂ, AmbientModel) ∞ f)
      (e : f = id) : Holomorphic.HolomorphicPullback.pullback f hf' p (affinePoleOnOpen a p k (modelDom a W) η) =
        affinePoleOnOpen a p k (modelDom a W) η := by
    subst f
    exact Holomorphic.HolomorphicPullback.pullback_id p _
  exact equalPullback _ hf he

include hw in
set_option maxHeartbeats 950000 in
theorem chartComplementPullback_injective (p : ℕ) :
    Function.Injective (ambientPoleChartPullback a p W (modelDom a W) le_rfl) := by
  let X := ↥(ambientDomComplement W)
  let f := chartParametrizationOnComplement a W (modelDom a W) le_rfl
  let g := chartOnAmbientComplement a W hw
  let hg := chartOnAmbientComplement_contMDiff a W hw
  let hf := chartParametrizationOnComplement_contMDiff a W (modelDom a W) le_rfl
  have he : f ∘ g = id := by
    funext x
    exact Subtype.ext (chart_apply_param a W hw (⟨x.val, x.property.1⟩ : W))
  have equalPullback (j : X → X) (hj : ContMDiff 𝓘(ℂ, AmbientModel) 𝓘(ℂ, AmbientModel) ∞ j)
      (e : j = id) (phi : HolomorphicFormsOnAmbientComplementOpen W p) :
      Holomorphic.HolomorphicPullback.pullback j hj p phi = phi := by
    subst j
    exact Holomorphic.HolomorphicPullback.pullback_id p phi
  intro phi ξ h
  have h' := congrArg (Holomorphic.HolomorphicPullback.pullback g hg p) h
  change Holomorphic.HolomorphicPullback.pullback g hg p (Holomorphic.HolomorphicPullback.pullback f hf p phi) =
    Holomorphic.HolomorphicPullback.pullback g hg p (Holomorphic.HolomorphicPullback.pullback f hf p ξ) at h'
  rw [← Holomorphic.HolomorphicPullback.pullback_comp,
    ← Holomorphic.HolomorphicPullback.pullback_comp] at h'
  exact (equalPullback _ (hf.comp hg) he phi).symm.trans (h'.trans (equalPullback _ (hf.comp hg) he ξ))

set_option maxHeartbeats 1450000 in
/-- In an affine chart, actual pole sections are precisely holomorphic
numerators in the trivialization given by the local defining equation. -/
def localPoleChartLinearEquiv (p k : ℕ) :
    LocalForms (modelDom a W) p ≃ₗ[ℂ] ambientPoleFormsOnOpen p k ∅ W := by
  let F : LocalForms (modelDom a W) p →ₗ[ℂ] ambientPoleFormsOnOpen p k ∅ W :=
    (((Holomorphic.HolomorphicPullback.pullback (chartOnAmbientComplement a W hw)
      (chartOnAmbientComplement_contMDiff a W hw) p).comp
      (affinePoleOnOpen a p k (modelDom a W))).codRestrict _
      (fun η b x hx => rawLocalPole_mem a W hw b p k η x hx))
  apply LinearEquiv.ofBijective F
  constructor
  · intro η ξ h
    apply affinePoleOnOpen_injective a p k (modelDom a W)
    rw [← localPoleFromNumerator_fraction a W hw p k η,
      ← localPoleFromNumerator_fraction a W hw p k ξ]
    exact congrArg (fun phi : ambientPoleFormsOnOpen p k ∅ W =>
      ambientPoleChartPullback a p W (modelDom a W) le_rfl phi.val) h
  · intro phi
    obtain ⟨η, hη, _⟩ := existsUnique_ambientChartNumerator a p k ∅ W phi
    refine ⟨η.val, ?_⟩
    apply Subtype.ext
    apply chartComplementPullback_injective a W hw p
    rw [show ambientPoleChartPullback a p W (modelDom a W) le_rfl (F η.val).val =
      affinePoleOnOpen a p k (modelDom a W) η.val from localPoleFromNumerator_fraction a W hw p k η.val]
    exact hη.symm

set_option maxHeartbeats 1200000 in
theorem localPoleFromNumerator_restrict (p k : ℕ) {W' : Opens CompactAmbient}
    (h : W' ≤ W) (η : LocalForms (modelDom a W) p) :
    (localPoleFromNumerator a W' (fun _ hz => hw (h hz)) p k
      (holomorphicOpenRestriction (U := modelDom a W') (V := modelDom a W)
        (fun _ hz => h hz) p η)).val =
    holomorphicOpenRestriction (inf_le_inf_right ambientComplement h) p
      (localPoleFromNumerator a W hw p k η).val := by
  let U := modelDom a W'
  let V := modelDom a W
  let hUV : U ≤ V := fun _ hz => h hz
  let hW' : (W' : Set CompactAmbient) ⊆ (ambientAnalyticChart a).source := fun _ hz => hw (h hz)
  apply chartComplementPullback_injective a W' hW' p
  rw [ambientPoleChartPullback_restrict a p h hUV (le_refl V) (le_refl U),
    localPoleFromNumerator_fraction a W' hW', localPoleFromNumerator_fraction a W hw]
  exact (affinePoleOnOpen_natural a p k hUV η).symm

set_option maxHeartbeats 1150000 in
theorem localPoleChartNumerator_restrict (p k : ℕ) {W' : Opens CompactAmbient}
    (h : W' ≤ W) (z : ambientPoleFormsOnOpen p k ∅ W) :
    (localPoleChartLinearEquiv a W' (fun _ hy => hw (h hy)) p k).symm
      ⟨holomorphicOpenRestriction (inf_le_inf_right ambientComplement h) p z.val,
        ambientPoleFormsOnOpen_restrict p k ∅ h z⟩ =
    holomorphicOpenRestriction (U := modelDom a W') (V := modelDom a W) (fun _ hy => h hy) p
      ((localPoleChartLinearEquiv a W hw p k).symm z) := by
  let hW' : (W' : Set CompactAmbient) ⊆ (ambientAnalyticChart a).source := fun _ hy => hw (h hy)
  let f := localPoleChartLinearEquiv a W hw p k
  let g := localPoleChartLinearEquiv a W' hW' p k
  apply g.injective
  rw [LinearEquiv.apply_symm_apply]
  apply Subtype.ext
  change (holomorphicOpenRestriction (inf_le_inf_right ambientComplement h) p z.val) =
    (localPoleFromNumerator a W' hW' p k
      (holomorphicOpenRestriction (U := modelDom a W') (V := modelDom a W) (fun _ hy => h hy) p (f.symm z))).val
  have er := localPoleFromNumerator_restrict a W hw p k h (f.symm z)
  have ef := congrArg (fun y : ambientPoleFormsOnOpen p k ∅ W =>
    holomorphicOpenRestriction (inf_le_inf_right ambientComplement h) p y.val) (f.apply_symm_apply z).symm
  exact ef.trans er.symm

set_option maxHeartbeats 1100000 in
theorem localPoleChartLinearEquiv_transition (b : AmbientChartIndex)
    (hb : (W : Set CompactAmbient) ⊆ (ambientAnalyticChart b).source) (p k : ℕ)
    (z : ambientPoleFormsOnOpen p k ∅ W) :
    (localPoleChartLinearEquiv b W hb p k).symm z =
      localNumeratorTransition a W hw b p k ((localPoleChartLinearEquiv a W hw p k).symm z) := by
  let η := (localPoleChartLinearEquiv a W hw p k).symm z
  let ξ := (localPoleChartLinearEquiv b W hb p k).symm z
  have hη : (localPoleFromNumerator a W hw p k η) = z :=
    (localPoleChartLinearEquiv a W hw p k).apply_symm_apply z
  have hξ : (localPoleFromNumerator b W hb p k ξ) = z :=
    (localPoleChartLinearEquiv b W hb p k).apply_symm_apply z
  change ξ = localNumeratorTransition a W hw b p k η
  apply affinePoleOnOpen_injective b p k (modelDom b W)
  have e₁ := localPoleFromNumerator_fraction b W hb p k ξ
  rw [hξ] at e₁
  have e₂ : ambientPoleChartPullback b p W (modelDom b W) le_rfl
      (localPoleFromNumerator a W hw p k η).val =
      affinePoleOnOpen b p k (modelDom b W) (localNumeratorTransition a W hw b p k η) :=
    rawLocalPole_fraction a W hw b p k η
  rw [hη] at e₂
  exact e₁.symm.trans e₂

set_option maxHeartbeats 1500000 in
theorem localNumeratorTransition_evaluation (b : AmbientChartIndex) (p k : ℕ)
    (η : LocalForms (modelDom a W) p) (x : modelDom b W) (v : Fin p → AmbientModel) :
    (holomorphicChartCoefficients (modelDom b W) p (localNumeratorTransition a W hw b p k η)).val x v =
      (ambientDefiningFactor b a x.val)⁻¹ ^ k *
      (holomorphicChartCoefficients (modelDom a W) p η).val (localTransition a W hw b x)
        (fun j => fderiv ℂ (chartTransition b a) x.val (v j)) := by
  have hx := chartPreimage_le_overlap a W hw b x.property
  have hd : DifferentiableAt ℂ (chartTransition b a) x.val :=
    ((ambientAnalyticChart_transition_contDiffOn b a 1 x.val hx).contDiffAt
      ((transitionOpen b a).isOpen.mem_nhds hx)).differentiableAt (by norm_num)
  have h (u : modelDom b W) : (localTransition a W hw b u).val = chartTransition b a u.val := by
    unfold localTransition chartTransition
    exact congrArg (ambientAnalyticChart a) (ambientAnalyticChart_symm_apply b u.val).symm
  rw [localNumeratorTransition, holomorphicChartCoefficients_function_smul]
  have he := holomorphicChartCoefficients_pullback _ (localTransition_contMDiff a W hw b)
    (chartTransition b a) h p η x hd v
  rw [(hd.hasFDerivAt.restrictScalars ℝ).fderiv] at he
  exact congrArg ((ambientDefiningFactor b a x.val)⁻¹ ^ k * ·) he

#print axioms localPoleFromNumerator
#print axioms localPoleFromNumerator_fraction
#print axioms localPoleChartLinearEquiv
#print axioms localPoleFromNumerator_restrict
#print axioms localPoleChartLinearEquiv_transition
#print axioms localNumeratorTransition_evaluation
#print axioms localPoleChartNumerator_restrict

end

end MumfordUpstream.CubicAmbientTopology
