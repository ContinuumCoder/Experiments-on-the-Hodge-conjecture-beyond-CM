import MumfordUpstream.CubicAmbientAnalyticAtlas
import MumfordUpstream.LogarithmicNormalPrimitiveOverlap

/-! The logarithmic overlap correction for the compact witness,
using its existing ordinary analytic atlas and transition unit. -/

namespace MumfordUpstream.CubicAmbientTopology

open Filter Set TopologicalSpace
open MumfordUpstream.LogarithmicMeridian
open scoped ContDiff Topology

noncomputable section

set_option maxHeartbeats 1400000
set_option maxRecDepth 2500
set_option backward.isDefEq.respectTransparency false

private abbrev V := AmbientModel
private abbrev overlapTransition (a b : AmbientChartIndex) :=
  (ambientAnalyticChart a).symm.trans (ambientAnalyticChart b)

/-- The domain of the change between the two ambient analytic charts. -/
def normalTransitionOpen (a b : AmbientChartIndex) : Opens V :=
  ⟨(overlapTransition a b).source,(overlapTransition a b).open_source⟩

/-- The second equation transported to the coordinates of the first
chart of the compact witness. -/
def overlapEquation (a b : AmbientChartIndex) : V → ℂ :=
  ambientDefiningFunction b ∘ overlapTransition a b

/-- On a pivot open the indicated constant coordinate direction,
divided by its partial of the equation, is an analytic normal field. -/
def pivotNormalField (f : V → ℂ) (j : Fin 5) (x : V) : V :=
  (fderiv ℂ f x (Pi.single j 1))⁻¹ • Pi.single j 1

theorem pivotNormalField_analyticOnNhd {W : Opens V} {f : V → ℂ}
    (hf : AnalyticOnNhd ℂ f W) (j : Fin 5)
    (hj : ∀ x ∈ W, fderiv ℂ f x (Pi.single j 1) ≠ 0) :
    AnalyticOnNhd ℂ (pivotNormalField f j) W := by
  intro x hx
  let e := ContinuousLinearMap.apply ℂ ℂ (Pi.single j 1 : V)
  have h := (e.analyticAt _).comp (hf x hx).fderiv
  exact (h.inv (hj x hx)).smul analyticAt_const

theorem pivotNormalField_apply {f : V → ℂ} (j : Fin 5) {x : V}
    (h : fderiv ℂ f x (Pi.single j 1) ≠ 0) :
    fderiv ℂ f x (pivotNormalField f j x) = 1 := by
  unfold pivotNormalField
  rw [map_smul,smul_eq_mul,inv_mul_cancel₀ h]

/-- On the actual two compact ambient charts, the contracted
double-pole primitives have a logarithmic difference. Both regular
numerators are constructed from the actual transition unit and
partial directions of the local equations. -/
theorem ambientNormalPrimitiveDifference_holomorphicNumerators
    (a b : AmbientChartIndex) (W : Opens V) (hW : W ≤ normalTransitionOpen a b)
    (j k : Fin 5)
    (hj : ∀ x ∈ W, fderiv ℂ (ambientDefiningFunction a) x (Pi.single j 1) ≠ 0)
    (hk : ∀ x ∈ W, fderiv ℂ (overlapEquation a b) x (Pi.single k 1) ≠ 0)
    (B : V → V [⋀^Fin 5]→L[ℂ] ℂ) (hB : AnalyticOnNhd ℂ B W) :
    let f := ambientDefiningFunction a
    let q := overlapEquation a b
    let u := ambientDefiningFactor a b
    let v := pivotNormalField f j
    let w := pivotNormalField q k
    let A := fun y => (B y).curryLeft (u y • w y - v y)
    let C := fun y => extDeriv A y + fderiv ℂ u y (w y) • B y
    let β := fun y =>
      (q y)⁻¹ • ((u y)^2 • B y).curryLeft (w y) - (f y)⁻¹ • (B y).curryLeft (v y)
    AnalyticOnNhd ℂ A W ∧ AnalyticOnNhd ℂ C W ∧
      ∀ x ∈ W, f x ≠ 0 → β x = (f x)⁻¹ • A x ∧ f x • extDeriv β x = C x := by
  let f := ambientDefiningFunction a
  let q := overlapEquation a b
  let u := ambientDefiningFactor a b
  let S := normalTransitionOpen a b
  have hf : AnalyticOnNhd ℂ f W := fun x _ =>
    ((ambientDefiningFunction_contDiff a ω).contDiffAt (x := x)).analyticAt
  have hq : AnalyticOnNhd ℂ q W := by
    intro x hx
    have hτ : AnalyticAt ℂ (overlapTransition a b : V → V) x :=
      ((ambientAnalyticChart_transition_contDiffOn a b ω x (hW hx)).contDiffAt
        (S.isOpen.mem_nhds (hW hx))).analyticAt
    exact ((ambientDefiningFunction_contDiff b ω).contDiffAt).analyticAt.comp hτ
  have hu : AnalyticOnNhd ℂ u W := fun x hx =>
    ((ambientDefiningFactor_contDiffOn a b ω x (hW hx)).contDiffAt
      (S.isOpen.mem_nhds (hW hx))).analyticAt
  have h₀ : Set.EqOn q (fun y => u y * f y) W := fun x hx =>
    ambientDefiningFunction_eq_mul_factor a b x (hW hx)
  have hu₀ : ∀ x ∈ W, u x ≠ 0 := fun x hx =>
    ambientDefiningFactor_ne_zero a b x (hW hx)
  exact normalPrimitiveDifference_holomorphicNumerators (n := 4)
    (Pi.basisFun ℂ (Fin 5)) W.isOpen f q u B
    (pivotNormalField f j) (pivotNormalField q k)
    hf hu hB (pivotNormalField_analyticOnNhd hf j hj) (pivotNormalField_analyticOnNhd hq k hk)
    h₀ hu₀ (fun x hx => pivotNormalField_apply j (hj x hx))
    (fun x hx => pivotNormalField_apply k (hk x hx))

#print axioms pivotNormalField_apply
#print axioms ambientNormalPrimitiveDifference_holomorphicNumerators

/-- Transport the second chart's actual normal field back to the
first chart by the derivative of the inverse transition. -/
def transportOverlapNormal (a b : AmbientChartIndex) (w : V → V) (x : V) : V :=
  let y := overlapTransition a b x
  fderiv ℂ (overlapTransition b a : V → V) y (w y)

private theorem normalTransition_symm (a b : AmbientChartIndex) :
    (overlapTransition a b).symm = overlapTransition b a := by
  simp [overlapTransition, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm]

private theorem normalTransition_analyticAt (a b : AmbientChartIndex)
    {x : V} (hx : x ∈ normalTransitionOpen a b) :
    AnalyticAt ℂ (overlapTransition a b : V → V) x :=
  ((ambientAnalyticChart_transition_contDiffOn a b ω x hx).contDiffAt
    ((normalTransitionOpen a b).isOpen.mem_nhds hx)).analyticAt

private theorem normalTransition_derivative_transport (a b : AmbientChartIndex)
    (w : V → V) {x : V} (hx : x ∈ normalTransitionOpen a b) :
    fderiv ℂ (overlapTransition a b : V → V) x (transportOverlapNormal a b w x) =
      w (overlapTransition a b x) := by
  let e := overlapTransition a b
  let y := e x
  have hy : y ∈ e.target := e.map_source hx
  have hy' : y ∈ normalTransitionOpen b a := by
    change y ∈ (overlapTransition b a).source
    rw [← normalTransition_symm a b]
    exact hy
  have hdf : HasFDerivAt e (fderiv ℂ (e : V → V) x) x :=
    (normalTransition_analyticAt a b hx).differentiableAt.hasFDerivAt
  have hdg : HasFDerivAt e.symm (fderiv ℂ (e.symm : V → V) y) y := by
    rw [show e.symm = overlapTransition b a from normalTransition_symm a b]
    exact (normalTransition_analyticAt b a hy').differentiableAt.hasFDerivAt
  have hdf' : HasFDerivAt e (fderiv ℂ (e : V → V) x) (e.symm y) := by
    rwa [e.left_inv hx]
  have hEq : (e : V → V) ∘ e.symm =ᶠ[𝓝 y] id := by
    filter_upwards [e.open_target.mem_nhds hy] with z hz
    exact e.right_inv hz
  have he := ((hdf'.comp y hdg).congr_of_eventuallyEq hEq.symm).fderiv
  rw [fderiv_id] at he
  have hv := congrArg (fun D : V →L[ℂ] V => D (w y)) he.symm
  change fderiv ℂ (e : V → V) x (fderiv ℂ (e.symm : V → V) y (w y)) = w y at hv
  rw [show e.symm = overlapTransition b a from normalTransition_symm a b] at hv
  exact hv

/-- The contraction by the transported field is exactly the pullback
of the contraction in the original second chart. -/
theorem ambientNormalPrimitive_transportContraction (a b : AmbientChartIndex)
    (w : V → V) (B : V → V [⋀^Fin 5]→L[ℂ] ℂ) {x : V} (hx : x ∈ normalTransitionOpen a b) :
    let d := fderiv ℂ (overlapTransition a b : V → V) x
    let y := overlapTransition a b x
    ((B y).compContinuousLinearMap d).curryLeft (transportOverlapNormal a b w x) =
      ((B y).curryLeft (w y)).compContinuousLinearMap d := by
  dsimp only
  rw [ContinuousAlternatingMap.curryLeft_compContinuousLinearMap,
    normalTransition_derivative_transport a b w hx]

/-- A normalized field for the second equation stays normalized on
the first chart under the actual change of coordinates. -/
theorem ambientNormalPrimitive_transport_normalization (a b : AmbientChartIndex)
    (w : V → V) {x : V} (hx : x ∈ normalTransitionOpen a b)
    (hw : fderiv ℂ (ambientDefiningFunction b) (overlapTransition a b x)
      (w (overlapTransition a b x)) = 1) :
    fderiv ℂ (overlapEquation a b) x (transportOverlapNormal a b w x) = 1 := by
  unfold overlapEquation
  rw [fderiv_comp x (ambientDefiningFunction_contDiff b ω).contDiffAt.analyticAt.differentiableAt
    (normalTransition_analyticAt a b hx).differentiableAt, ContinuousLinearMap.comp_apply,
    normalTransition_derivative_transport a b w hx, hw]

#print axioms ambientNormalPrimitive_transportContraction
#print axioms ambientNormalPrimitive_transport_normalization

end
end MumfordUpstream.CubicAmbientTopology
