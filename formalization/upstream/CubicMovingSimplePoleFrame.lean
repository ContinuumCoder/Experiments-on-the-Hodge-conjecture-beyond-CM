import MumfordUpstream.CubicMovingSaitoGeometry
import MumfordUpstream.CubicAnalyticPoleLocalFrame
import MumfordUpstream.CanonicalPointIdealPoleTerms
import MumfordUpstream.CanonicalPoleGluing

/-! Local numerator frames of a moving simple-pole sheaf on the cubic
scroll, with the common transition of the defining line bundle. -/

namespace MumfordUpstream.CubicAmbientTopology

open TopologicalSpace Set CategoryTheory
open Mumford.CubicPlaneConfiguration
open MumfordUpstream.ProjectiveHypersurfaceFilteredPoles
open OAI.AlgebraicGeometry.Comparison.Betti
open scoped ContDiff Manifold

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000

private abbrev A (q : CubicPlaneParameter) := movingCubicDivisorAtlas q
private abbrev U (q : CubicPlaneParameter) := movingCubicComplement q
private abbrev V (a : AmbientChartIndex) (W : Opens ambientTop) := chartPreimageOpen a W
private abbrev T (q : CubicPlaneParameter) (a : AmbientChartIndex) := divisorChartComplement (A q) a
private abbrev ModelForms (W : Opens AmbientModel) := Holomorphic.DeRhamComplex.forms AmbientModel W 4

private theorem chart_contMDiffOn (a : AmbientChartIndex) :
    ContMDiffOn 𝓘(ℂ, AmbientModel) 𝓘(ℂ, AmbientModel) ∞ (ambientAnalyticChart a)
      (ambientAnalyticChart a).source := by
  have ha : ambientAnalyticChart a ∈ atlas AmbientModel CompactAmbient := ⟨a,rfl⟩
  exact contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (I := 𝓘(ℂ, AmbientModel)) (n := ∞) ha)

variable (q : CubicPlaneParameter) (a : AmbientChartIndex) (W : Opens ambientTop)
  (hw : (W : Set ambientTop) ⊆ (ambientAnalyticChart a).source)

include hw in
private theorem chart_apply_param (x : W) :
    ambientChartParametrization a (ambientAnalyticChart a x.val) = x.val := by
  rw [← ambientAnalyticChart_symm_apply a]
  exact (ambientAnalyticChart a).left_inv (hw x.property)

private def movingInverseOnComplement : ↥(W ⊓ U q) → ↥(V a W ⊓ T q a) := fun x =>
  ⟨ambientAnalyticChart a x.val,by
    change ambientChartParametrization a (ambientAnalyticChart a x.val) ∈ W
    rw [chart_apply_param a W hw (⟨x.val,x.property.1⟩ : W)]
    exact x.property.1,by
    change (A q).equation a (ambientAnalyticChart a x.val) ≠ 0
    apply ((A q).equationComplement a _).mpr
    change ambientChartParametrization a (ambientAnalyticChart a x.val) ∈ (U q : Set ambientTop)
    rw [chart_apply_param a W hw (⟨x.val,x.property.1⟩ : W)]
    exact x.property.2⟩

private theorem movingInverseOnComplement_contMDiff :
    ContMDiff 𝓘(ℂ, AmbientModel) 𝓘(ℂ, AmbientModel) ∞ (movingInverseOnComplement q a W hw) := by
  rw [← ContMDiff.subtypeVal_comp_iff]
  exact (chart_contMDiffOn a).comp_contMDiff contMDiff_subtype_val (fun x => hw x.property.1)

private def rawPole (η : ModelForms (V a W)) : Holomorphic.DeRhamComplex.forms AmbientModel (↥(W ⊓ U q)) 4 :=
  Holomorphic.HolomorphicPullback.pullback (movingInverseOnComplement q a W hw)
    (movingInverseOnComplement_contMDiff q a W hw) 4 (divisorChartPole (A q) a 4 1 (V a W) η)

include hw in
private theorem chartPreimage_le_overlap (b : AmbientChartIndex) : V b W ≤ transitionOpen b a := by
  intro x hx
  change x ∈ ((ambientAnalyticChart b).symm.trans (ambientAnalyticChart a)).source
  rw [OpenPartialHomeomorph.trans_source,OpenPartialHomeomorph.symm_source,ambientAnalyticChart_target,
    mem_inter_iff,Set.mem_preimage,ambientAnalyticChart_symm_apply]
  exact ⟨mem_univ x,hw hx⟩

private abbrev localFactor (b : AmbientChartIndex) :=
  (transitionFactorOnOpen b a).comp ⟨Opens.inclusion (chartPreimage_le_overlap a W hw b),
    contMDiff_inclusion (chartPreimage_le_overlap a W hw b)⟩

include hw in
private theorem localFactor_ne_zero (b : AmbientChartIndex) (x : V b W) :
    localFactor a W hw b x ≠ 0 :=
  ambientDefiningFactor_ne_zero b a x.val (chartPreimage_le_overlap a W hw b x.property)

private theorem localTransition_contMDiff_moving (b : AmbientChartIndex) :
    ContMDiff 𝓘(ℂ, AmbientModel) 𝓘(ℂ, AmbientModel) ∞ (localTransition a W hw b) := by
  rw [← ContMDiff.subtypeVal_comp_iff]
  exact (chart_contMDiffOn a).comp_contMDiff
    ((ambientChartParametrization_contMDiff b).comp contMDiff_subtype_val) (fun x => hw x.property)

private theorem movingLocalTransition_exact (b : AmbientChartIndex) (x : V b W) :
    (A q).equation a (localTransition a W hw b x).val =
      localFactor a W hw b x * (A q).equation b x.val := by
  change cubicAnalyticEquation (coefficients q.rows q.2) a
    (ambientAnalyticChart a (ambientChartParametrization b x.val)) =
      ambientDefiningFactor b a x.val * cubicAnalyticEquation (coefficients q.rows q.2) b x.val
  rw [← ambientAnalyticChart_symm_apply b,← OpenPartialHomeomorph.trans_apply]
  exact cubicAnalyticEquation_overlap (coefficients q.rows q.2) b a x.val
    (chartPreimage_le_overlap a W hw b x.property)

private theorem movingRawPole_fraction (b : AmbientChartIndex) (η : ModelForms (V a W)) :
    divisorChartPullback (A q) b W (V b W) le_rfl 4 (rawPole q a W hw η) =
      divisorChartPole (A q) b 4 1 (V b W) (localNumeratorTransition a W hw b 4 1 η) := by
  let X := V b W
  let D := V b W ⊓ T q b
  let X' := V a W
  let D' := V a W ⊓ T q a
  let g := localTransition a W hw b
  let hg := localTransition_contMDiff_moving a W hw b
  let i := divisorChartOnComplement (A q) b W X le_rfl
  let hi := divisorChartOnComplement_holomorphic (A q) b W X le_rfl
  let g' := movingInverseOnComplement q a W hw ∘ i
  let hg' := (movingInverseOnComplement_contMDiff q a W hw).comp hi
  let u := localFactor a W hw b
  let r : C^∞⟮𝓘(ℂ, AmbientModel), X; 𝓘(ℂ), ℂ⟯ :=
    ⟨fun x => (u x)⁻¹,u.contMDiff.inv₀ (localFactor_ne_zero a W hw b)⟩
  let f := Holomorphic.HolomorphicPullback.pullback g hg 4 η
  have hPoly := divideHolomorphicForm_pullback_of_factor ((A q).equation b) ((A q).equationHolomorphic b)
    (show D ≤ X from inf_le_left) (fun _ x => x.2) ((A q).equation a) ((A q).equationHolomorphic a)
    (show D' ≤ X' from inf_le_left) (fun _ x => x.2) g g' hg hg' rfl u
    (localFactor_ne_zero a W hw b) (movingLocalTransition_exact q a W hw b) 4 1 η
  let j : C^∞⟮𝓘(ℂ, AmbientModel), D; 𝓘(ℂ, AmbientModel), X⟯ :=
    ⟨Opens.inclusion inf_le_left,contMDiff_inclusion inf_le_left⟩
  have hru : (r ^ 1).comp j * (u ^ 1).comp j = 1 := by
    apply ContMDiffMap.ext
    intro y
    change (u (j y))⁻¹ ^ 1 * u (j y)^1 = 1
    rw [← mul_pow,inv_mul_cancel₀ (localFactor_ne_zero a W hw b (j y)),one_pow]
  change divisorChartPullback (A q) b W X le_rfl 4 (rawPole q a W hw η) =
    divisorChartPole (A q) b 4 1 X (r^1 • f)
  rw [divisorChartPole_eq_divideHolomorphicForm,divideHolomorphicForm_smul,hPoly,smul_smul]
  change _ = ((r ^ 1).comp j * (u ^ 1).comp j) • _
  rw [hru,one_smul,← divisorChartPole_eq_divideHolomorphicForm (A q) a 4 1 X']
  unfold divisorChartPullback rawPole
  exact (Holomorphic.HolomorphicPullback.pullback_comp _ _ _ _ 4 _).symm

private theorem movingRawPole_mem (η : ModelForms (V a W)) : PoleTest (A q) 4 1 ∅ W (rawPole q a W hw η) := by
  intro b x hx
  exact ⟨V b W,hx,le_rfl,localNumeratorTransition a W hw b 4 1 η,
    movingRawPole_fraction q a W hw b η,fun h => h.elim⟩

/-- A full moving simple-pole section in a chart is obtained by
dividing its holomorphic numerator by the actual equation. -/
def movingSimplePoleFromNumerator (η : ModelForms (V a W)) : poleSubmodule (A q) 4 1 ∅ W :=
  ⟨rawPole q a W hw η,movingRawPole_mem q a W hw η⟩

theorem movingSimplePoleFromNumerator_fraction (η : ModelForms (V a W)) :
    divisorChartPullback (A q) a W (V a W) le_rfl 4 (movingSimplePoleFromNumerator q a W hw η).val =
      divisorChartPole (A q) a 4 1 (V a W) η := by
  change divisorChartPullback (A q) a W (V a W) le_rfl 4 (rawPole q a W hw η) = _
  unfold divisorChartPullback rawPole
  rw [← Holomorphic.HolomorphicPullback.pullback_comp]
  let D := V a W ⊓ T q a
  have he : movingInverseOnComplement q a W hw ∘ divisorChartOnComplement (A q) a W (V a W) le_rfl =
      (id : D → D) := by
    funext x
    apply Subtype.ext
    change ambientAnalyticChart a (ambientChartParametrization a x.val) = x.val
    rw [← ambientAnalyticChart_symm_apply]
    exact (ambientAnalyticChart a).right_inv (by rw [ambientAnalyticChart_target]; trivial)
  have hp (j : D → D) (hj : ContMDiff 𝓘(ℂ, AmbientModel) 𝓘(ℂ, AmbientModel) ∞ j) (heq : j = id) :
      Holomorphic.HolomorphicPullback.pullback j hj 4 (divisorChartPole (A q) a 4 1 (V a W) η) =
        divisorChartPole (A q) a 4 1 (V a W) η := by
    subst j
    exact Holomorphic.HolomorphicPullback.pullback_id 4 _
  exact hp _ _ he

include hw in
private theorem movingChartPullback_injective :
    Function.Injective (divisorChartPullback (A q) a W (V a W) le_rfl 4) := by
  let X := ↥(W ⊓ U q)
  let i := divisorChartOnComplement (A q) a W (V a W) le_rfl
  let g := movingInverseOnComplement q a W hw
  let hi := divisorChartOnComplement_holomorphic (A q) a W (V a W) le_rfl
  let hg := movingInverseOnComplement_contMDiff q a W hw
  have he : i ∘ g = (id : X → X) := by
    funext x
    exact Subtype.ext (chart_apply_param a W hw (⟨x.val,x.property.1⟩ : W))
  have hp (j : X → X) (hj : ContMDiff 𝓘(ℂ, AmbientModel) 𝓘(ℂ, AmbientModel) ∞ j)
      (heq : j = id) (η : Holomorphic.DeRhamComplex.forms AmbientModel X 4) :
      Holomorphic.HolomorphicPullback.pullback j hj 4 η = η := by
    subst j
    exact Holomorphic.HolomorphicPullback.pullback_id 4 η
  intro η ξ h
  have h' := congrArg (Holomorphic.HolomorphicPullback.pullback g hg 4) h
  change Holomorphic.HolomorphicPullback.pullback g hg 4 (Holomorphic.HolomorphicPullback.pullback i hi 4 η) =
    Holomorphic.HolomorphicPullback.pullback g hg 4 (Holomorphic.HolomorphicPullback.pullback i hi 4 ξ) at h'
  rw [← Holomorphic.HolomorphicPullback.pullback_comp,← Holomorphic.HolomorphicPullback.pullback_comp] at h'
  exact (hp _ (hi.comp hg) he η).symm.trans (h'.trans (hp _ (hi.comp hg) he ξ))

/-- The moving simple-pole sheaf trivializes in each chart by the
same local module of ordinary holomorphic numerators. -/
def movingSimplePoleChartLinearEquiv : ModelForms (V a W) ≃ₗ[ℂ] poleSubmodule (A q) 4 1 ∅ W := by
  let F : ModelForms (V a W) →ₗ[ℂ] poleSubmodule (A q) 4 1 ∅ W :=
    (((Holomorphic.HolomorphicPullback.pullback (movingInverseOnComplement q a W hw)
      (movingInverseOnComplement_contMDiff q a W hw) 4).comp (divisorChartPole (A q) a 4 1 (V a W))).codRestrict _
      (movingRawPole_mem q a W hw))
  apply LinearEquiv.ofBijective F
  constructor
  · intro η ξ h
    apply divisorChartPole_injective (A q) a (movingCubic_chartComplement_dense q a) 4 1 (V a W)
    rw [← movingSimplePoleFromNumerator_fraction q a W hw η,← movingSimplePoleFromNumerator_fraction q a W hw ξ]
    exact congrArg (fun φ : poleSubmodule (A q) 4 1 ∅ W => divisorChartPullback (A q) a W (V a W) le_rfl 4 φ.val) h
  · intro φ
    obtain ⟨η,hη,-⟩ := PoleTest.chartNumerator (A q) a (movingCubic_chartComplement_dense q a) φ.property
    refine ⟨η,?_⟩
    apply Subtype.ext
    apply movingChartPullback_injective q a W hw
    rw [show divisorChartPullback (A q) a W (V a W) le_rfl 4 (F η).val =
      divisorChartPole (A q) a 4 1 (V a W) η from movingSimplePoleFromNumerator_fraction q a W hw η]
    exact hη.1.symm

theorem movingSimplePoleChartLinearEquiv_transition (b : AmbientChartIndex)
    (hb : (W : Set ambientTop) ⊆ (ambientAnalyticChart b).source)
    (z : poleSubmodule (A q) 4 1 ∅ W) :
    (movingSimplePoleChartLinearEquiv q b W hb).symm z =
      localNumeratorTransition a W hw b 4 1 ((movingSimplePoleChartLinearEquiv q a W hw).symm z) := by
  let η := (movingSimplePoleChartLinearEquiv q a W hw).symm z
  let ξ := (movingSimplePoleChartLinearEquiv q b W hb).symm z
  have hη : movingSimplePoleFromNumerator q a W hw η = z :=
    (movingSimplePoleChartLinearEquiv q a W hw).apply_symm_apply z
  have hξ : movingSimplePoleFromNumerator q b W hb ξ = z :=
    (movingSimplePoleChartLinearEquiv q b W hb).apply_symm_apply z
  change ξ = localNumeratorTransition a W hw b 4 1 η
  apply divisorChartPole_injective (A q) b (movingCubic_chartComplement_dense q b) 4 1 (V b W)
  have e₁ := movingSimplePoleFromNumerator_fraction q b W hb ξ
  rw [hξ] at e₁
  have e₂ : divisorChartPullback (A q) b W (V b W) le_rfl 4 (movingSimplePoleFromNumerator q a W hw η).val =
      divisorChartPole (A q) b 4 1 (V b W) (localNumeratorTransition a W hw b 4 1 η) :=
    movingRawPole_fraction q a W hw b η
  rw [hη] at e₂
  exact e₁.symm.trans e₂

theorem movingSimplePoleFromNumerator_restrict {W' : Opens ambientTop} (h : W' ≤ W)
    (η : ModelForms (V a W)) :
    (movingSimplePoleFromNumerator q a W' (fun _ hz => hw (h hz))
      (holomorphicOpenRestriction (U := V a W') (V := V a W) (fun _ hz => h hz) 4 η)).val =
    holomorphicOpenRestriction (inf_le_inf_right (U q) h) 4
      (movingSimplePoleFromNumerator q a W hw η).val := by
  let hUV : V a W' ≤ V a W := fun _ hz => h hz
  let hW' : (W' : Set ambientTop) ⊆ (ambientAnalyticChart a).source := fun _ hz => hw (h hz)
  apply movingChartPullback_injective q a W' hW'
  rw [divisorChartPullback_restrict (A q) a 4 h hUV (le_refl (V a W)) (le_refl (V a W')),
    movingSimplePoleFromNumerator_fraction q a W' hW',movingSimplePoleFromNumerator_fraction q a W hw]
  exact (divisorChartPole_restrict (A q) a 4 1 hUV η).symm

theorem movingSimplePoleChartNumerator_restrict {W' : Opens ambientTop} (h : W' ≤ W)
    (z : poleSubmodule (A q) 4 1 ∅ W) :
    (movingSimplePoleChartLinearEquiv q a W' (fun _ hy => hw (h hy))).symm
      (restrictPoleSection (A q) 4 1 ∅ h z) =
    holomorphicOpenRestriction (U := V a W') (V := V a W) (fun _ hy => h hy) 4
      ((movingSimplePoleChartLinearEquiv q a W hw).symm z) := by
  let hW' : (W' : Set ambientTop) ⊆ (ambientAnalyticChart a).source := fun _ hy => hw (h hy)
  let f := movingSimplePoleChartLinearEquiv q a W hw
  let g := movingSimplePoleChartLinearEquiv q a W' hW'
  apply g.injective
  rw [LinearEquiv.apply_symm_apply]
  apply Subtype.ext
  change (holomorphicOpenRestriction (inf_le_inf_right (U q) h) 4 z.val) =
    (movingSimplePoleFromNumerator q a W' hW'
      (holomorphicOpenRestriction (U := V a W') (V := V a W) (fun _ hy => h hy) 4 (f.symm z))).val
  have er := movingSimplePoleFromNumerator_restrict q a W hw h (f.symm z)
  have ef := congrArg (fun y : poleSubmodule (A q) 4 1 ∅ W =>
    holomorphicOpenRestriction (inf_le_inf_right (U q) h) 4 y.val) (f.apply_symm_apply z).symm
  exact ef.trans er.symm

#print axioms movingSimplePoleChartLinearEquiv
#print axioms movingSimplePoleChartLinearEquiv_transition
#print axioms movingSimplePoleChartNumerator_restrict

end
end MumfordUpstream.CubicAmbientTopology
