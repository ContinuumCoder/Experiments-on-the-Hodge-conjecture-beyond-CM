import MumfordUpstream.CubicHolomorphicPoleDifferential
import MumfordUpstream.CubicAmbientPolePullback
import OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic.CoefficientRestriction

/-! # Exterior differentiation of pole forms on arbitrary chart opens -/

namespace MumfordUpstream.CubicAmbientTopology

open Filter TopologicalSpace
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.Analysis.DifferentialForms.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

attribute [local instance] OAI.Analysis.DifferentialForms.Manifold.ComplexCharts.complexManifold_isRealSmooth

private abbrev modelOpenForms (V : Opens AmbientModel) (p : ℕ) :=
  Holomorphic.DeRhamComplex.forms AmbientModel V p

private def coefficients (V : Opens AmbientModel) (p : ℕ) :
    modelOpenForms V p →ₗ[ℂ] OpenD.SmoothOpenForm V p :=
  (OpenEquivalence.smoothOpenManifoldEquiv V p).symm.toLinearMap.comp
    (Holomorphic.DeRhamComplex.inclusion AmbientModel V p)

private theorem coefficients_injective (V : Opens AmbientModel) (p : ℕ) :
    Function.Injective (coefficients V p) :=
  (OpenEquivalence.smoothOpenManifoldEquiv V p).symm.injective.comp
    (Holomorphic.HolomorphicPullback.inclusion_injective p)

private theorem coefficients_d {V : Opens AmbientModel} {p : ℕ} (η : modelOpenForms V p) :
    coefficients V (p + 1) (Holomorphic.DeRhamComplex.differential AmbientModel V p η) =
      OpenD.SmoothOpenForm.d (coefficients V p η) := by
  change (OpenEquivalence.smoothOpenManifoldEquiv V (p + 1)).symm
    (Holomorphic.DeRhamComplex.inclusion AmbientModel V (p + 1)
      (Holomorphic.DeRhamComplex.differential AmbientModel V p η)) = _
  rw [Holomorphic.DeRhamComplex.inclusion_differential, OpenEquivalence.smoothOpenManifoldEquiv_symm_d]
  rfl

private theorem coefficients_smul {V : Opens AmbientModel} {p : ℕ}
    (f : C^∞⟮𝓘(ℂ, AmbientModel), V; 𝓘(ℂ), ℂ⟯) (η : modelOpenForms V p) (x : V) :
    coefficients V p (f • η) x = f x • coefficients V p η x := by
  apply ContinuousAlternatingMap.ext
  intro v
  rfl

private theorem coefficients_restrict {V W : Opens AmbientModel} {p : ℕ} (h : V ≤ W)
    (η : modelOpenForms W p) (x : V) :
    coefficients V p (holomorphicOpenRestriction h p η) x = coefficients W p η (Opens.inclusion h x) := by
  exact congrArg (fun c : Holomorphic.CoefficientMem.holomorphicOpenCoefficients V p => c.val x)
    (Holomorphic.CoefficientRestriction.formToHolomorphicCoefficients_pullback h η)

private theorem coefficients_eq_zero_iff {V : Opens AmbientModel} {p : ℕ} (η : modelOpenForms V p) (x : V) :
    coefficients V p η x = 0 ↔ Holomorphic.DeRhamComplex.inclusion AmbientModel V p η x = 0 := by
  let e := OpenEquivalence.openTangentEquiv x
  constructor
  · intro hz
    apply ContinuousAlternatingMap.ext
    intro v
    have he := congrArg (fun w : Basic.FormValue AmbientModel p => w (fun i => e (v i))) hz
    change Holomorphic.DeRhamComplex.inclusion AmbientModel V p η x (fun i => e.symm (e (v i))) = 0 at he
    rw [show (fun i => e.symm (e (v i))) = v from funext fun i => e.symm_apply_apply (v i)] at he
    exact he
  · intro hz
    apply ContinuousAlternatingMap.ext
    intro v
    change Holomorphic.DeRhamComplex.inclusion AmbientModel V p η x (fun i => e.symm (v i)) = 0
    rw [hz]
    rfl

theorem holomorphicOpenRestriction_eq_zero_at_iff {V W : Opens AmbientModel} {p : ℕ} (h : V ≤ W)
    (η : modelOpenForms W p) (x : V) :
    Holomorphic.DeRhamComplex.inclusion AmbientModel V p (holomorphicOpenRestriction h p η) x = 0 ↔
      Holomorphic.DeRhamComplex.inclusion AmbientModel W p η (Opens.inclusion h x) = 0 := by
  rw [← coefficients_eq_zero_iff, ← coefficients_eq_zero_iff, coefficients_restrict]

set_option maxHeartbeats 1500000 in
private theorem coefficients_pole (a : AmbientChartIndex) (p k : ℕ) (V : Opens AmbientModel)
    (η : modelOpenForms V p) (x : ↥(V ⊓ affineComplement a)) :
    coefficients (V ⊓ affineComplement a) p (affinePoleOnOpen a p k V η) x =
      (ambientDefiningFunction a x.val)⁻¹ ^ k • coefficients V p η (Opens.inclusion inf_le_left x) := by
  let h : V ⊓ affineComplement a ≤ V := inf_le_left
  change coefficients (V ⊓ affineComplement a) p
    ((reciprocalOnIntersection a V ^ k) • holomorphicOpenRestriction h p η) x = _
  rw [coefficients_smul, coefficients_restrict]
  rfl

private theorem continuous_coefficients {V : Opens AmbientModel} {p : ℕ} (form : modelOpenForms V p) :
    Continuous fun x : V => coefficients V p form x := by
  have h := continuousOn_iff_continuous_restrict.mp (coefficients V p form).smooth.continuousOn
  convert h using 1
  funext x
  exact (OpenD.SmoothOpenForm.extension_apply _ x).symm

/-- A holomorphic numerator of a prescribed pole order is unique on every chart open. -/
theorem affinePoleOnOpen_injective (a : AmbientChartIndex) (p k : ℕ) (V : Opens AmbientModel) :
    Function.Injective (affinePoleOnOpen a p k V) := by
  intro left right h
  apply coefficients_injective
  apply OpenD.SmoothOpenForm.ext
  intro x
  let D : Set V := (Subtype.val : V → AmbientModel) ⁻¹' (affineComplement a : Set AmbientModel)
  have hD : Dense D := (ambientDefiningFunction_nonzero_dense a).preimage V.isOpen.isOpenMap_subtype_val
  have hEq : D ⊆ {y : V | coefficients V p left y = coefficients V p right y} := by
    intro y hy
    let z : ↥(V ⊓ affineComplement a) := ⟨y.val, y.property, hy⟩
    have hz := congrArg (fun f : modelOpenForms (V ⊓ affineComplement a) p =>
      coefficients (V ⊓ affineComplement a) p f z) h
    rw [coefficients_pole, coefficients_pole] at hz
    have hf : ambientDefiningFunction a z.val ≠ 0 := hy
    have hm := congrArg (fun v : Basic.FormValue AmbientModel p => (ambientDefiningFunction a z.val ^ k) • v) hz
    have hs : ambientDefiningFunction a z.val ^ k * (ambientDefiningFunction a z.val)⁻¹ ^ k = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hf, one_pow]
    have hiz : Opens.inclusion (show V ⊓ affineComplement a ≤ V from inf_le_left) z = y := Subtype.ext rfl
    change coefficients V p left y = coefficients V p right y
    simpa only [smul_smul, hs, one_smul, hiz] using hm
  have hclosed : IsClosed {y : V | coefficients V p left y = coefficients V p right y} :=
    isClosed_eq (continuous_coefficients left) (continuous_coefficients right)
  apply closure_minimal hEq hclosed
  rw [hD.closure_eq]
  exact Set.mem_univ _

private def equationOnOpen (a : AmbientChartIndex) (V : Opens AmbientModel) :
    C^∞⟮𝓘(ℂ, AmbientModel), V; 𝓘(ℂ), ℂ⟯ :=
  ⟨fun x => ambientDefiningFunction a x.val,
    (ambientDefiningFunction_contDiff a ∞).contMDiff.comp contMDiff_subtype_val⟩

/-- The holomorphic numerator after differentiation of a simple pole on an arbitrary open. -/
def affinePoleDifferentialNumeratorOnOpen (a : AmbientChartIndex) (p : ℕ) (V : Opens AmbientModel)
    (η : modelOpenForms V p) : modelOpenForms V (p + 1) :=
  (2 : ℂ) • (equationOnOpen a V • Holomorphic.DeRhamComplex.differential AmbientModel V p η) -
    Holomorphic.DeRhamComplex.differential AmbientModel V p (equationOnOpen a V • η)

private theorem coefficients_extension_differentiable {V : Opens AmbientModel} {p : ℕ}
    (η : modelOpenForms V p) (x : V) :
    DifferentiableAt ℝ (coefficients V p η).extension x.val := by
  exact ((coefficients V p η).smooth.contDiffAt (V.isOpen.mem_nhds x.property)).differentiableAt (by simp)

private theorem numerator_coefficients (a : AmbientChartIndex) (p : ℕ) (V : Opens AmbientModel)
    (η : modelOpenForms V p) (x : V) :
    coefficients V (p + 1) (affinePoleDifferentialNumeratorOnOpen a p V η) x =
      (2 * ambientDefiningFunction a x.val) • extDeriv (coefficients V p η).extension x.val -
        extDeriv (fun y => ambientDefiningFunction a y • (coefficients V p η).extension y) x.val := by
  rw [affinePoleDifferentialNumeratorOnOpen, map_sub, map_smul]
  change (2 : ℂ) • coefficients V (p + 1)
        (equationOnOpen a V • Holomorphic.DeRhamComplex.differential AmbientModel V p η) x -
    coefficients V (p + 1) (Holomorphic.DeRhamComplex.differential AmbientModel V p (equationOnOpen a V • η)) x = _
  rw [coefficients_smul, coefficients_d, coefficients_d, smul_smul, OpenD.SmoothOpenForm.d_apply,
    OpenD.SmoothOpenForm.d_apply]
  have he : (coefficients V p (equationOnOpen a V • η)).extension =ᶠ[𝓝 (x.val)]
      (fun y => ambientDefiningFunction a y • (coefficients V p η).extension y) := by
    filter_upwards [V.isOpen.mem_nhds x.property] with y hy
    exact (OpenD.SmoothOpenForm.extension_apply _ ⟨y, hy⟩).trans
      ((coefficients_smul (equationOnOpen a V) η ⟨y, hy⟩).trans
        (congrArg (fun z => ambientDefiningFunction a y • z) (OpenD.SmoothOpenForm.extension_apply _ ⟨y, hy⟩).symm))
  rw [he.extDeriv_eq]
  rfl

/-- Clearing the double pole gives the stated numerator on every open in the chart. -/
theorem differential_affineSimplePoleOnOpen (a : AmbientChartIndex) (p : ℕ) (V : Opens AmbientModel)
    (η : modelOpenForms V p) :
    Holomorphic.DeRhamComplex.differential AmbientModel (↥(V ⊓ affineComplement a)) p (affinePoleOnOpen a p 1 V η) =
      affinePoleOnOpen a (p + 1) 2 V (affinePoleDifferentialNumeratorOnOpen a p V η) := by
  apply coefficients_injective
  apply OpenD.SmoothOpenForm.ext
  intro x
  rw [coefficients_d, OpenD.SmoothOpenForm.d_apply, coefficients_pole, numerator_coefficients]
  have he : (coefficients (V ⊓ affineComplement a) p (affinePoleOnOpen a p 1 V η)).extension =ᶠ[𝓝 (x.val)]
      (fun y => (ambientDefiningFunction a y)⁻¹ • (coefficients V p η).extension y) := by
    filter_upwards [(V ⊓ affineComplement a).isOpen.mem_nhds x.property] with y hy
    rw [show (coefficients (V ⊓ affineComplement a) p (affinePoleOnOpen a p 1 V η)).extension y =
       coefficients (V ⊓ affineComplement a) p (affinePoleOnOpen a p 1 V η) ⟨y, hy⟩ from
        OpenD.SmoothOpenForm.extension_apply _ ⟨y, hy⟩, coefficients_pole, pow_one]
    exact congrArg (fun z => (ambientDefiningFunction a y)⁻¹ • z)
      (OpenD.SmoothOpenForm.extension_apply (coefficients V p η) ⟨y, hy.1⟩).symm
  rw [he.extDeriv_eq]
  have hf : ambientDefiningFunction a x.val ≠ 0 := x.property.2
  have hd := ((ambientDefiningFunction_contDiff a ∞).differentiable (by simp) x.val).restrictScalars ℝ
  have h := Mumford.extDeriv_simplePoleCleared hd (coefficients_extension_differentiable η ⟨x.val, x.property.1⟩) hf
  rw [← h, smul_smul, ← mul_pow, inv_mul_cancel₀ hf, one_pow, one_smul]

theorem affinePoleDifferentialNumeratorOnOpen_at_singular (a : AmbientChartIndex) (p : ℕ)
    (V : Opens AmbientModel) (η : modelOpenForms V p) (x : V)
    (h₀ : ambientDefiningFunction a x.val = 0) (h₁ : fderiv ℝ (ambientDefiningFunction a) x.val = 0) :
    Holomorphic.DeRhamComplex.inclusion AmbientModel V (p + 1)
      (affinePoleDifferentialNumeratorOnOpen a p V η) x = 0 := by
  have hd := ((ambientDefiningFunction_contDiff a ∞).differentiable (by simp) x.val).restrictScalars ℝ
  have hz : coefficients V (p + 1) (affinePoleDifferentialNumeratorOnOpen a p V η) x = 0 := by
    rw [numerator_coefficients]
    exact Mumford.extDeriv_simplePoleNumerator_singular hd (coefficients_extension_differentiable η x) h₀ h₁
  exact (coefficients_eq_zero_iff _ x).mp hz

theorem affinePoleDifferentialNumeratorOnOpen_vanishes_at_actual_singular
    (a : AmbientChartIndex) (p : ℕ) (V : Opens AmbientModel) (η : modelOpenForms V p) (x : V)
    (hx : ambientChartParametrization a x.val ∈
      witnessInclusion '' MumfordUpstream.CubicProjectiveTopology.compactWitnessPoints) :
    Holomorphic.DeRhamComplex.inclusion AmbientModel V (p + 1)
      (affinePoleDifferentialNumeratorOnOpen a p V η) x = 0 := by
  have h := ambientDefiningFunction_at_singular a x.val hx
  exact affinePoleDifferentialNumeratorOnOpen_at_singular a p V η x h.1 h.2

#print axioms differential_affineSimplePoleOnOpen
#print axioms affinePoleDifferentialNumeratorOnOpen_at_singular
#print axioms affinePoleOnOpen_injective

end

end MumfordUpstream.CubicAmbientTopology
