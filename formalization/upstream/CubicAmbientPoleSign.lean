import MumfordUpstream.CubicAmbientAnalyticSign
import MumfordUpstream.CubicChartNumeratorOverlap
import MumfordUpstream.CubicChartCoefficientPullback

/-! # The covering sign on actual global pole sections -/

namespace MumfordUpstream.CubicAmbientTopology

open TopologicalSpace Set
open MumfordUpstream.CubicProjectiveTopology
open OAI.AlgebraicGeometry.Comparison.Betti
open scoped ContDiff Manifold

noncomputable section

set_option backward.isDefEq.respectTransparency false

private abbrev chartWhole (a : AmbientChartIndex) := chartPreimageOpen a ⊤
private abbrev wholeComplement := (⊤ : Opens CompactAmbient) ⊓ ambientComplement

private def signOnWholeComplement : wholeComplement → wholeComplement := fun x =>
  ⟨ambientSignHomeomorphism x.val, trivial,
    (ambientComplementSignHomeomorphism ⟨x.val, x.property.2⟩).property⟩

private theorem signOnWholeComplement_holomorphic :
    ContMDiff 𝓘(ℂ, AmbientModel) 𝓘(ℂ, AmbientModel) ∞ signOnWholeComplement := by
  rw [← ContMDiff.subtypeVal_comp_iff]
  exact (ambientSignHomeomorphism_contMDiff ∞).comp contMDiff_subtype_val

/-- Pullback by the original covering involution on the actual complement. -/
def globalComplementSign (p : ℕ) : HolomorphicFormsOnAmbientComplementOpen ⊤ p →ₗ[ℂ]
    HolomorphicFormsOnAmbientComplementOpen ⊤ p :=
  Holomorphic.HolomorphicPullback.pullback signOnWholeComplement signOnWholeComplement_holomorphic p

private def signOnChartWhole (a : AmbientChartIndex) : chartWhole a → chartWhole a :=
  fun x => ⟨modelSign a x.val, trivial⟩

private theorem signOnChartWhole_holomorphic (a : AmbientChartIndex) :
    ContMDiff 𝓘(ℂ, AmbientModel) 𝓘(ℂ, AmbientModel) ∞ (signOnChartWhole a) := by
  rw [← ContMDiff.subtypeVal_comp_iff]
  exact (modelSign_contDiff a ∞).contMDiff.comp contMDiff_subtype_val

private def signOnChartComplement (a : AmbientChartIndex) :
    (↥(chartWhole a ⊓ affineComplement a)) → ↥(chartWhole a ⊓ affineComplement a) := fun x =>
  ⟨modelSign a x.val, trivial, by
    change ambientDefiningFunction a (modelSign a x.val) ≠ 0
    rw [ambientDefiningFunction_modelSign]
    exact mul_ne_zero (pow_ne_zero _ (fibreSignCoefficient_ne_zero a.2)) x.property.2⟩

private theorem signOnChartComplement_holomorphic (a : AmbientChartIndex) :
    ContMDiff 𝓘(ℂ, AmbientModel) 𝓘(ℂ, AmbientModel) ∞ (signOnChartComplement a) := by
  rw [← ContMDiff.subtypeVal_comp_iff]
  exact (modelSign_contDiff a ∞).contMDiff.comp contMDiff_subtype_val

private def constantSignFactor (a : AmbientChartIndex) (c : ℂ) :
    C^∞⟮𝓘(ℂ, AmbientModel), chartWhole a; 𝓘(ℂ), ℂ⟯ := ⟨fun _ => c, contMDiff_const⟩

private theorem ambientPoleChartPullback_sign (a : AmbientChartIndex) (p : ℕ)
    (form : HolomorphicFormsOnAmbientComplementOpen ⊤ p) :
    ambientPoleChartPullback a p ⊤ (chartWhole a) le_rfl (globalComplementSign p form) =
      Holomorphic.HolomorphicPullback.pullback (signOnChartComplement a) (signOnChartComplement_holomorphic a) p
        (ambientPoleChartPullback a p ⊤ (chartWhole a) le_rfl form) := by
  unfold ambientPoleChartPullback globalComplementSign
  rw [← Holomorphic.HolomorphicPullback.pullback_comp, ← Holomorphic.HolomorphicPullback.pullback_comp]
  have hs : signOnWholeComplement ∘ chartParametrizationOnComplement a ⊤ (chartWhole a) le_rfl =
      chartParametrizationOnComplement a ⊤ (chartWhole a) le_rfl ∘ signOnChartComplement a := by
    funext x
    exact Subtype.ext (ambientSignHomeomorphism_chart a x.val)
  have same (f g : (↥(chartWhole a ⊓ affineComplement a)) → wholeComplement)
      (hf : ContMDiff 𝓘(ℂ, AmbientModel) 𝓘(ℂ, AmbientModel) ∞ f)
      (hg : ContMDiff 𝓘(ℂ, AmbientModel) 𝓘(ℂ, AmbientModel) ∞ g) (h : f = g) :
      Holomorphic.HolomorphicPullback.pullback f hf p form = Holomorphic.HolomorphicPullback.pullback g hg p form := by
    subst g
    rfl
  exact same _ _ _ _ hs

private def signedNumerator (a : AmbientChartIndex) (p k : ℕ)
    (η : Holomorphic.DeRhamComplex.forms AmbientModel (chartWhole a) p) :=
  constantSignFactor a ((fibreSignCoefficient a.2 ^ 3)⁻¹ ^ k) •
    Holomorphic.HolomorphicPullback.pullback (signOnChartWhole a) (signOnChartWhole_holomorphic a) p η

set_option maxHeartbeats 1600000 in
private theorem affinePoleOnOpen_signedNumerator (a : AmbientChartIndex) (p k : ℕ)
    (η : Holomorphic.DeRhamComplex.forms AmbientModel (chartWhole a) p) :
    affinePoleOnOpen a p k (chartWhole a) (signedNumerator a p k η) =
      Holomorphic.HolomorphicPullback.pullback (signOnChartComplement a) (signOnChartComplement_holomorphic a) p
        (affinePoleOnOpen a p k (chartWhole a) η) := by
  let c := fibreSignCoefficient a.2 ^ 3
  have hc : c ≠ 0 := pow_ne_zero _ (fibreSignCoefficient_ne_zero a.2)
  unfold signedNumerator
  rw [affinePoleOnOpen_function_smul,
    affinePoleOnOpen_pullback_of_factor a a p k (signOnChartWhole a) (signOnChartComplement a)
      (signOnChartWhole_holomorphic a) (signOnChartComplement_holomorphic a) rfl (constantSignFactor a c)
      (fun _ => hc) (fun x => ambientDefiningFunction_modelSign a x.val), smul_smul]
  have h : (constantSignFactor a (c⁻¹ ^ k)).comp
      ⟨Opens.inclusion (show chartWhole a ⊓ affineComplement a ≤ chartWhole a from inf_le_left),
        contMDiff_inclusion inf_le_left⟩ * ((constantSignFactor a c) ^ k).comp
      ⟨Opens.inclusion inf_le_left, contMDiff_inclusion inf_le_left⟩ = 1 := by
    apply ContMDiffMap.ext
    intro x
    change c⁻¹ ^ k * c ^ k = 1
    rw [← mul_pow, inv_mul_cancel₀ hc, one_pow]
  rw [h, one_smul]

/-- A sign-stable vanishing condition is preserved by the actual covering pullback. -/
theorem globalComplementSign_mem (p k : ℕ) (S : Set CompactAmbient)
    (hS : ∀ x ∈ S, ambientSignHomeomorphism x ∈ S) (form : GloballyRepresentedPoleForms p k S) :
    globalComplementSign p form.val ∈ ambientPoleFormsOnOpen p k S ⊤ := by
  intro a x hx
  let U := chartWhole a
  let η := globalChartNumerator a p k S form
  have hv : signedNumerator a p k η.val ∈ vanishingFormsOnOpen p (ambientChartParametrization a ⁻¹' S) U := by
    intro y hy
    let g := signOnChartWhole a
    have hgy : ambientChartParametrization a (g y).val ∈ S := by
      change ambientChartParametrization a (modelSign a y.val) ∈ S
      rw [← ambientSignHomeomorphism_chart]
      exact hS _ hy
    have hη := η.property (g y) hgy
    change _ • Holomorphic.DeRhamComplex.inclusion AmbientModel U p
      (Holomorphic.HolomorphicPullback.pullback g (signOnChartWhole_holomorphic a) p η.val) y = 0
    rw [Holomorphic.HolomorphicPullback.pullback_inclusion,
      OAI.Analysis.DifferentialForms.Manifold.Algebra.SmoothManifoldForm.pullback_apply, hη]
    apply ContinuousAlternatingMap.ext
    intro v
    change (constantSignFactor a ((fibreSignCoefficient a.2 ^ 3)⁻¹ ^ k)) y * (0 : ℂ) = 0
    exact mul_zero _
  refine ⟨⟨U, hx, le_rfl, ⟨signedNumerator a p k η.val, hv⟩, ?_⟩⟩
  rw [ambientPoleChartPullback_sign, globalChartNumerator_fraction a p k S form, affinePoleOnOpen_signedNumerator]

def globalPoleSign (p k : ℕ) (S : Set CompactAmbient) (hS : ∀ x ∈ S, ambientSignHomeomorphism x ∈ S) :
    GloballyRepresentedPoleForms p k S →ₗ[ℂ] GloballyRepresentedPoleForms p k S :=
  ((globalComplementSign p).comp (ambientPoleFormsOnOpen p k S ⊤).subtype).codRestrict
    (ambientPoleFormsOnOpen p k S ⊤) (globalComplementSign_mem p k S hS)

private theorem globalChartNumerator_signed (a : AmbientChartIndex) (p k : ℕ) (S : Set CompactAmbient)
    (hS : ∀ x ∈ S, ambientSignHomeomorphism x ∈ S) (form : GloballyRepresentedPoleForms p k S) :
    (globalChartNumerator a p k S (globalPoleSign p k S hS form)).val =
      signedNumerator a p k (globalChartNumerator a p k S form).val := by
  apply affinePoleOnOpen_injective a p k (chartWhole a)
  rw [← globalChartNumerator_fraction a p k S (globalPoleSign p k S hS form)]
  change ambientPoleChartPullback a p ⊤ (chartWhole a) le_rfl (globalComplementSign p form.val) = _
  rw [ambientPoleChartPullback_sign, globalChartNumerator_fraction a p k S form, affinePoleOnOpen_signedNumerator]

/-- The signed numerator is computed by the actual derivative of the chart sign. -/
theorem globalChartNumeratorValue_signed (a : AmbientChartIndex) (p k : ℕ) (S : Set CompactAmbient)
    (hS : ∀ x ∈ S, ambientSignHomeomorphism x ∈ S) (form : GloballyRepresentedPoleForms p k S)
    (v : Fin p → AmbientModel) (x : AmbientModel) :
    globalChartNumeratorValue a p k S (globalPoleSign p k S hS form) v x =
      (fibreSignCoefficient a.2 ^ 3)⁻¹ ^ k *
        globalChartNumeratorValue a p k S form (fun i => fderiv ℂ (modelSign a) x (v i)) (modelSign a x) := by
  let U := chartWhole a
  let y : U := ⟨x, trivial⟩
  let f := (globalChartNumerator a p k S form).val
  let g := signOnChartWhole a
  have hd : DifferentiableAt ℂ (modelSign a) x := ((modelSign_contDiff a 1).differentiable (by norm_num)) x
  change (holomorphicChartCoefficients U p (globalChartNumerator a p k S (globalPoleSign p k S hS form)).val).val y v = _
  rw [globalChartNumerator_signed a p k S hS form, signedNumerator, holomorphicChartCoefficients_function_smul]
  change (fibreSignCoefficient a.2 ^ 3)⁻¹ ^ k * (holomorphicChartCoefficients U p
    (Holomorphic.HolomorphicPullback.pullback g (signOnChartWhole_holomorphic a) p f)).val y v = _
  rw [holomorphicChartCoefficients_pullback g (signOnChartWhole_holomorphic a) (modelSign a) (fun _ => rfl)
    p f y hd v, (hd.hasFDerivAt.restrictScalars ℝ).fderiv]
  rfl

/-- The two constrained numerator points are individually fixed by the covering sign. -/
theorem ambientSingularPoints_sign_fixed {x : CompactAmbient} (hx : x ∈ witnessInclusion '' compactWitnessPoints) :
    ambientSignHomeomorphism x = x := by
  obtain ⟨z, hz, rfl⟩ := hx
  rw [← witnessInclusion_equivariant]
  apply congrArg witnessInclusion
  rcases (show z = compactWitnessPoint0 ∨ z = compactWitnessPoint1 by simpa [compactWitnessPoints] using hz)
    with h | h
  · rw [h, compactWitnessInvolution_point0]
  · rw [h, compactWitnessInvolution_point1]

#print axioms globalComplementSign_mem
#print axioms ambientSingularPoints_sign_fixed
#print axioms globalChartNumeratorValue_signed

end

end MumfordUpstream.CubicAmbientTopology
