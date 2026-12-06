import MumfordUpstream.CubicAmbientNormalPrimitiveOverlap
import MumfordUpstream.CubicTopNumeratorTransition
import OAI.Analysis.Foundations.NormedSpaceWedgeCovectors

/-! The two actual local primitives of a globally represented compact
double-pole section differ by a logarithmic form on their overlap. -/

namespace MumfordUpstream.CubicAmbientTopology

open Filter Set TopologicalSpace
open MumfordUpstream.LogarithmicMeridian
open OAI.Analysis.Foundations.NormedSpaceWedgeCovectors.ContinuousAlternatingMap
open scoped ContDiff Topology

noncomputable section

set_option maxHeartbeats 1600000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false

private abbrev V := AmbientModel

private def ordinaryCoordinateVolume : V [⋀^Fin 5]→L[ℂ] ℂ :=
  wedgeCovectors ℂ V (fun i : Fin 5 => ContinuousLinearMap.proj i)

/-- The actual complex top numerator, in the ordinary ordered frame
of one chart. -/
def globalTopNumeratorField (a : AmbientChartIndex) {S : Set CompactAmbient}
    (z : GloballyRepresentedPoleForms 5 2 S) (x : V) : V [⋀^Fin 5]→L[ℂ] ℂ :=
  globalChartNumeratorValue a 5 2 S z coordinateBasis x • ordinaryCoordinateVolume

private theorem globalTopNumeratorField_apply (a : AmbientChartIndex) {S : Set CompactAmbient}
    (z : GloballyRepresentedPoleForms 5 2 S) (x : V) (v : Fin 5 → V) :
    globalTopNumeratorField a z x v = globalChartNumeratorValue a 5 2 S z v x := by
  rw [globalTopNumeratorField, ContinuousAlternatingMap.smul_apply, ordinaryCoordinateVolume,
    wedgeCovectors_apply_eq_det, globalChartNumeratorValue_top a 2 S z v x]
  simp only [smul_eq_mul]
  apply congrArg (fun t : ℂ => globalChartNumeratorValue a 5 2 S z coordinateBasis x * t)
  rw [← Matrix.det_transpose (Matrix.of v)]
  rfl

private theorem globalTopNumeratorField_contDiff (a : AmbientChartIndex) {S : Set CompactAmbient}
    (z : GloballyRepresentedPoleForms 5 2 S) : ContDiff ℂ ∞ (globalTopNumeratorField a z) :=
  (globalChartNumeratorValue_contDiff a 5 2 S z coordinateBasis).smul contDiff_const

/-- The chosen local primitive is contraction of the actual numerator
by the normalized pivot vector field, divided by the chart equation. -/
def globalNormalPrimitive (a : AmbientChartIndex) {S : Set CompactAmbient}
    (z : GloballyRepresentedPoleForms 5 2 S) (j : Fin 5) (x : V) :
    V [⋀^Fin 4]→L[ℂ] ℂ :=
  (ambientDefiningFunction a x)⁻¹ •
    (globalTopNumeratorField a z x).curryLeft (pivotNormalField (ambientDefiningFunction a) j x)

private theorem globalTopNumeratorField_overlap (a b : AmbientChartIndex) {S : Set CompactAmbient}
    (z : GloballyRepresentedPoleForms 5 2 S) {x : V} (hx : x ∈ transitionOpen a b) :
    let d := fderiv ℂ (chartTransition a b : V → V) x
    let y := chartTransition a b x
    (globalTopNumeratorField b z y).compContinuousLinearMap d =
      (ambientDefiningFactor a b x)^2 • globalTopNumeratorField a z x := by
  dsimp only
  apply ContinuousAlternatingMap.ext
  intro v
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,ContinuousAlternatingMap.smul_apply,
    globalTopNumeratorField_apply,globalTopNumeratorField_apply]
  exact globalChartTopCoefficient_pullback a b 2 S z ⟨x,hx⟩ v

/-- The logarithmic correction for the actual local primitives of a
global double-pole section. In the overlap the second primitive is
pulled back by the genuine variable derivative of the transition.
The numerators of the difference and of its derivative both extend. -/
theorem globalNormalPrimitive_overlap_logarithmic
    (a b : AmbientChartIndex) {S : Set CompactAmbient}
    (z : GloballyRepresentedPoleForms 5 2 S)
    (W W' : Opens V) (hW : W ≤ transitionOpen a b)
    (hm : Set.MapsTo (chartTransition a b) (W : Set V) W')
    (j k : Fin 5)
    (hj : ∀ x ∈ W, fderiv ℂ (ambientDefiningFunction a) x (Pi.single j 1) ≠ 0)
    (hk : ∀ x ∈ W', fderiv ℂ (ambientDefiningFunction b) x (Pi.single k 1) ≠ 0) :
    let f := ambientDefiningFunction a
    let u := ambientDefiningFactor a b
    let v := pivotNormalField f j
    let w := transportOverlapNormal a b (pivotNormalField (ambientDefiningFunction b) k)
    let A := fun y => (globalTopNumeratorField a z y).curryLeft (u y • w y - v y)
    let C := fun y => extDeriv A y + fderiv ℂ u y (w y) • globalTopNumeratorField a z y
    let β := fun x => (globalNormalPrimitive b z k (chartTransition a b x)).compContinuousLinearMap
      (fderiv ℂ (chartTransition a b : V → V) x) - globalNormalPrimitive a z j x
    ContDiffOn ℂ ∞ A W ∧ ContDiffOn ℂ ∞ C W ∧
      ∀ x ∈ W, f x ≠ 0 → β x = (f x)⁻¹ • A x ∧ f x • extDeriv β x = C x := by
  let f := ambientDefiningFunction a
  let q := overlapEquation a b
  let u := ambientDefiningFactor a b
  let τ := chartTransition a b
  let τ' := chartTransition b a
  let B := globalTopNumeratorField a z
  let v := pivotNormalField f j
  let w₂ := pivotNormalField (ambientDefiningFunction b) k
  let w := transportOverlapNormal a b w₂
  have hf : AnalyticOnNhd ℂ f W := fun x _ =>
    ((ambientDefiningFunction_contDiff a ω).contDiffAt (x := x)).analyticAt
  have hq₂ : AnalyticOnNhd ℂ (ambientDefiningFunction b) W' := fun x _ =>
    ((ambientDefiningFunction_contDiff b ω).contDiffAt (x := x)).analyticAt
  have hv := pivotNormalField_analyticOnNhd hf j hj
  have hw₂ := pivotNormalField_analyticOnNhd hq₂ k hk
  have hτ : ContDiffOn ℂ ∞ (τ : V → V) W :=
    (ambientAnalyticChart_transition_contDiffOn a b ∞).mono hW
  have hτ' : ContDiffOn ℂ ∞ (τ' : V → V) (transitionOpen b a) :=
    ambientAnalyticChart_transition_contDiffOn b a ∞
  have hinv : τ.symm = τ' := by
    simp [τ,τ',chartTransition,OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm]
  have ht : Set.MapsTo τ (W : Set V) (transitionOpen b a) := by
    intro x hx
    change τ x ∈ τ'.source
    rw [← hinv]
    exact τ.map_source (hW hx)
  have hw : ContDiffOn ℂ ∞ w W :=
    ((hτ'.fderiv_of_isOpen (transitionOpen b a).isOpen (by simp)).comp hτ ht).clm_apply
      ((show ContDiffOn ℂ ∞ w₂ W' from fun x hx => (hw₂ x hx).contDiffAt.contDiffWithinAt).comp hτ hm)
  have h₀ : Set.EqOn q (fun x => u x * f x) W := fun x hx =>
    ambientDefiningFunction_eq_mul_factor a b x (hW hx)
  have hu₀ : ∀ x ∈ W, u x ≠ 0 := fun x hx =>
    ambientDefiningFactor_ne_zero a b x (hW hx)
  obtain ⟨hA,hC,h⟩ := normalPrimitiveDifference_contDiffNumerators (n := 4)
    (Pi.basisFun ℂ (Fin 5)) W.isOpen f q u B v w
    (fun x hx => (hf x hx).contDiffAt.contDiffWithinAt)
    ((ambientDefiningFactor_contDiffOn a b ∞).mono hW)
    (globalTopNumeratorField_contDiff a z).contDiffOn
    (fun x hx => (hv x hx).contDiffAt.contDiffWithinAt) hw h₀ hu₀
    (fun x hx => pivotNormalField_apply j (hj x hx))
    (fun x hx => ambientNormalPrimitive_transport_normalization a b w₂ (hW hx)
      (pivotNormalField_apply k (hk (τ x) (hm hx))))
  refine ⟨hA,hC,?_⟩
  intro x hx hf₀
  let β := fun x => (globalNormalPrimitive b z k (τ x)).compContinuousLinearMap
    (fderiv ℂ (τ : V → V) x) - globalNormalPrimitive a z j x
  let β₀ := fun y => (q y)⁻¹ • ((u y)^2 • B y).curryLeft (w y) -
    (f y)⁻¹ • (B y).curryLeft (v y)
  have he : β =ᶠ[𝓝 x] β₀ := by
    filter_upwards [W.isOpen.mem_nhds hx] with y hy
    let d := fderiv ℂ (τ : V → V) y
    let C := globalTopNumeratorField b z (τ y)
    have hPull :
        ((q y)⁻¹ • C.curryLeft (w₂ (τ y))).compContinuousLinearMap d =
          (q y)⁻¹ • ((C.curryLeft (w₂ (τ y))).compContinuousLinearMap d) := by
      apply ContinuousAlternatingMap.ext
      intro t
      rfl
    change ((q y)⁻¹ • C.curryLeft (w₂ (τ y))).compContinuousLinearMap d -
        (f y)⁻¹ • (B y).curryLeft (v y) = β₀ y
    rw [hPull]
    have hTransport := ambientNormalPrimitive_transportContraction a b w₂
      (globalTopNumeratorField b z) (hW hy)
    change (C.compContinuousLinearMap d).curryLeft (w y) =
      (C.curryLeft (w₂ (τ y))).compContinuousLinearMap d at hTransport
    rw [← hTransport,globalTopNumeratorField_overlap a b z (hW hy)]
  have h' := h x hx hf₀
  exact ⟨he.self_of_nhds.trans h'.1,(congrArg ((f x) • ·) he.extDeriv_eq).trans h'.2⟩

#print axioms globalNormalPrimitive_overlap_logarithmic

end
end MumfordUpstream.CubicAmbientTopology
