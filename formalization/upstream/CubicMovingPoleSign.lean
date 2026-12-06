import MumfordUpstream.CubicMovingOddNumerator
import MumfordUpstream.CubicFamilyDeligne

/-! The covering involution preserves the analytic pole conditions on
the moving compact cubic. -/

namespace MumfordUpstream.CubicAmbientTopology

open CategoryTheory TopologicalSpace Set
open Mumford.CubicPlaneConfiguration
open MumfordUpstream.ProjectiveHypersurfaceFilteredPoles
open OAI.AlgebraicGeometry.Comparison.Betti OAI.Analysis.DifferentialForms.Manifold
open scoped ContDiff Manifold

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2700000

private abbrev A (q : CubicPlaneParameter) := movingCubicDivisorAtlas q
private abbrev O (q : CubicPlaneParameter) := (⊤ : Opens ambientTop) ⊓ movingCubicComplement q
private abbrev V (q : CubicPlaneParameter) (a : AmbientChartIndex) := divisorChartPreimage (A q) a ⊤
private abbrev T (q : CubicPlaneParameter) (a : AmbientChartIndex) := V q a ⊓ divisorChartComplement (A q) a

variable (q : CubicPlaneParameter) (a : AmbientChartIndex)

private def signChart : V q a → V q a := fun x => ⟨modelSign a x.val,trivial⟩

private theorem signChart_holomorphic : ContMDiff 𝓘(ℂ, AmbientModel) 𝓘(ℂ, AmbientModel) ∞ (signChart q a) := by
  rw [← ContMDiff.subtypeVal_comp_iff]
  exact (modelSign_contDiff a ∞).contMDiff.comp contMDiff_subtype_val

private def signChartComplement : T q a → T q a := fun x => ⟨modelSign a x.val,trivial,by
  change cubicAnalyticEquation (coefficients q.rows q.2) a (modelSign a x.val) ≠ 0
  rw [cubicAnalyticEquation_modelSign]
  exact mul_ne_zero (pow_ne_zero _ (fibreSignCoefficient_ne_zero a.2)) x.property.2⟩

private theorem signChartComplement_holomorphic :
    ContMDiff 𝓘(ℂ, AmbientModel) 𝓘(ℂ, AmbientModel) ∞ (signChartComplement q a) := by
  rw [← ContMDiff.subtypeVal_comp_iff]
  exact (modelSign_contDiff a ∞).contMDiff.comp contMDiff_subtype_val

private theorem movingDivisorChartPullback_sign (p : ℕ)
    (form : Holomorphic.DeRhamComplex.forms AmbientModel (O q) p) :
    divisorChartPullback (A q) a ⊤ (V q a) le_rfl p (movingGlobalComplementSign q p form) =
      Holomorphic.HolomorphicPullback.pullback (signChartComplement q a)
        (signChartComplement_holomorphic q a) p (divisorChartPullback (A q) a ⊤ (V q a) le_rfl p form) := by
  unfold divisorChartPullback movingGlobalComplementSign
  rw [← Holomorphic.HolomorphicPullback.pullback_comp,← Holomorphic.HolomorphicPullback.pullback_comp]
  have hSame (f f' : T q a → O q)
      (hf : ContMDiff 𝓘(ℂ, AmbientModel) 𝓘(ℂ, AmbientModel) ∞ f)
      (hf' : ContMDiff 𝓘(ℂ, AmbientModel) 𝓘(ℂ, AmbientModel) ∞ f') (he : f = f') :
      Holomorphic.HolomorphicPullback.pullback f hf p form = Holomorphic.HolomorphicPullback.pullback f' hf' p form := by
    subst f'
    rfl
  exact hSame _ _ _ _ (funext fun x => Subtype.ext (ambientSignHomeomorphism_chart a x.val))

private def factor (c : ℂ) : C^∞⟮𝓘(ℂ, AmbientModel), V q a; 𝓘(ℂ), ℂ⟯ := ⟨fun _ => c,contMDiff_const⟩

private def signedNumerator (p k : ℕ) (η : Holomorphic.DeRhamComplex.forms AmbientModel (V q a) p) :=
  factor q a ((fibreSignCoefficient a.2 ^ 3)⁻¹ ^ k) •
    Holomorphic.HolomorphicPullback.pullback (signChart q a) (signChart_holomorphic q a) p η

private theorem movingChartPole_sign (p k : ℕ)
    (η : Holomorphic.DeRhamComplex.forms AmbientModel (V q a) p) :
    divisorChartPole (A q) a p k (V q a) (signedNumerator q a p k η) =
    Holomorphic.HolomorphicPullback.pullback (signChartComplement q a)
      (signChartComplement_holomorphic q a) p (divisorChartPole (A q) a p k (V q a) η) := by
  let F := (A q).equation a
  let hF := (A q).equationHolomorphic a
  let j : C^∞⟮𝓘(ℂ, AmbientModel), T q a; 𝓘(ℂ, AmbientModel), V q a⟯ :=
    ⟨Opens.inclusion inf_le_left,contMDiff_inclusion inf_le_left⟩
  let g := signChart q a
  let g' := signChartComplement q a
  let hg := signChart_holomorphic q a
  let hg' := signChartComplement_holomorphic q a
  let c := fibreSignCoefficient a.2 ^ 3
  have hc : c ≠ 0 := pow_ne_zero _ (fibreSignCoefficient_ne_zero a.2)
  have he (x : V q a) : F (g x).val = factor q a c x * F x.val :=
    cubicAnalyticEquation_modelSign (coefficients q.rows q.2) a x.val
  have hp := divideHolomorphicForm_pullback_of_factor F hF (show T q a ≤ V q a from inf_le_left) (fun _ x => x.2)
    F hF (show T q a ≤ V q a from inf_le_left) (fun _ x => x.2) g g' hg hg' rfl (factor q a c) (fun _ => hc) he p k η
  unfold signedNumerator
  rw [divisorChartPole_eq_divideHolomorphicForm,divideHolomorphicForm_smul,hp,smul_smul]
  change ((factor q a (c⁻¹ ^ k)).comp j * ((factor q a c) ^ k).comp j) • _ = _
  have h : (factor q a (c⁻¹ ^ k)).comp j * ((factor q a c) ^ k).comp j = 1 := by
    apply ContMDiffMap.ext
    intro x
    change c⁻¹ ^ k * c ^ k = 1
    rw [← mul_pow,inv_mul_cancel₀ hc,one_pow]
  rw [h,one_smul,← divisorChartPole_eq_divideHolomorphicForm]

/-- The actual covering pullback preserves every pole condition
whose marked set is stable. -/
theorem movingGlobalComplementSign_mem (p k : ℕ) (S : Set ambientTop)
    (hS : ∀ x ∈ S, ambientSignHomeomorphism x ∈ S)
    (form : poleSubmodule (A q) p k S ⊤) :
    PoleTest (A q) p k S ⊤ (movingGlobalComplementSign q p form.val) := by
  intro a x hx
  obtain ⟨η,hη,-⟩ := PoleTest.chartNumerator (A q) a (movingCubic_chartComplement_dense q a) form.property
  refine ⟨V q a,hx,le_rfl,signedNumerator q a p k η,?_,?_⟩
  · change divisorChartPullback (A q) a ⊤ (V q a) le_rfl p (movingGlobalComplementSign q p form.val) = _
    rw [movingDivisorChartPullback_sign,hη.1,movingChartPole_sign]
  · intro hMark
    let y : V q a := ⟨x,hx⟩
    let z := signChart q a y
    have hsz : (A q).chart a z.val ∈ S := by
      change ambientChartParametrization a (modelSign a x) ∈ S
      rw [← ambientSignHomeomorphism_chart]
      exact hS _ hMark
    have hηz := hη.2 z hsz
    change _ • Holomorphic.DeRhamComplex.inclusion AmbientModel (V q a) p
      (Holomorphic.HolomorphicPullback.pullback (signChart q a) (signChart_holomorphic q a) p η) y = 0
    rw [Holomorphic.HolomorphicPullback.pullback_inclusion,Algebra.SmoothManifoldForm.pullback_apply,hηz]
    apply ContinuousAlternatingMap.ext
    intro f
    change factor q a ((fibreSignCoefficient a.2 ^ 3)⁻¹ ^ k) y * (0 : ℂ) = 0
    exact mul_zero _

theorem movingGlobalComplementSign_involutive (p : ℕ) : Function.Involutive (movingGlobalComplementSign q p) := by
  intro φ
  unfold movingGlobalComplementSign
  rw [← Holomorphic.HolomorphicPullback.pullback_comp]
  have h : movingSignOnWholeComplement q ∘ movingSignOnWholeComplement q = (id : O q → O q) := by
    funext x
    exact Subtype.ext (ambientSignHomeomorphism.symm_apply_apply x.val)
  have hEq (g : O q → O q) (hg : ContMDiff 𝓘(ℂ, AmbientModel) 𝓘(ℂ, AmbientModel) ∞ g) (h : g = id) :
      Holomorphic.HolomorphicPullback.pullback g hg p φ = φ := by
    subst g
    exact Holomorphic.HolomorphicPullback.pullback_id p φ
  exact hEq _ _ h

/-- The anti-invariant part of a moving double-pole section still
obeys both point-ideal conditions. -/
def movingOddPolePart (form : poleSubmodule (A q) 5 2 (movingMarks q) ⊤) :
    poleSubmodule (A q) 5 2 (movingMarks q) ⊤ :=
  (2 : ℂ)⁻¹ • (form - ⟨movingGlobalComplementSign q 5 form.val,
    movingGlobalComplementSign_mem q 5 2 (movingMarks q) (fun x hx => by
      obtain ⟨j,rfl⟩ := hx
      exact ⟨j,(ambientSign_movingSection q.rows q.2 j).symm⟩) form⟩)

theorem movingOddPolePart_odd (form : poleSubmodule (A q) 5 2 (movingMarks q) ⊤) :
    movingGlobalComplementSign q 5 (movingOddPolePart q form).val = -(movingOddPolePart q form).val := by
  change movingGlobalComplementSign q 5 ((2 : ℂ)⁻¹ • (form.val - movingGlobalComplementSign q 5 form.val)) = _
  rw [map_smul,map_sub,movingGlobalComplementSign_involutive]
  rw [← neg_sub,smul_neg]
  rfl

#print axioms movingGlobalComplementSign_mem
#print axioms movingOddPolePart_odd

end
end MumfordUpstream.CubicAmbientTopology
