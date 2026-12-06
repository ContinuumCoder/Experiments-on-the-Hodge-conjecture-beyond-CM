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

section HolomorphicEquation

variable (F : AmbientModel → ℂ) (hF : ContDiff ℂ ∞ F)

private def equationOn (V : Opens AmbientModel) :
    C^∞⟮𝓘(ℂ, AmbientModel), V; 𝓘(ℂ), ℂ⟯ :=
  ⟨fun x => F x.val,hF.contMDiff.comp contMDiff_subtype_val⟩

/-- The numerator of the derivative after clearing a double pole. -/
def poleDerivativeNumerator (p : ℕ) (V : Opens AmbientModel) (η : modelOpenForms V p) :
    modelOpenForms V (p + 1) :=
  (2 : ℂ) • (equationOn F hF V • Holomorphic.DeRhamComplex.differential AmbientModel V p η) -
    Holomorphic.DeRhamComplex.differential AmbientModel V p (equationOn F hF V • η)

variable {D V : Opens AmbientModel} (hDV : D ≤ V) (hD : ∀ x ∈ D, F x ≠ 0)

private def reciprocalOn :
    C^∞⟮𝓘(ℂ, AmbientModel), D; 𝓘(ℂ), ℂ⟯ := by
  refine ⟨fun x => (F x.val)⁻¹, ?_⟩
  have h : ContDiffOn ℂ ∞ (fun x => (F x)⁻¹) (D : Set AmbientModel) :=
    hF.contDiffOn.inv hD
  intro x
  have hc := ((h x.val x.property).contDiffAt (D.isOpen.mem_nhds x.property)).contMDiffAt
  exact (contMDiffAt_subtype_iff (I := 𝓘(ℂ, AmbientModel)) (I' := 𝓘(ℂ)) (U := D)
    (f := fun y : AmbientModel => (F y)⁻¹) (x := x)).mpr hc

/-- Restriction to the complement followed by division by a power of the equation. -/
def divideHolomorphicForm (p k : ℕ) :
    modelOpenForms V p →ₗ[ℂ] modelOpenForms D p :=
  (Holomorphic.FunctionMultiplication.multiplyByHolomorphicFunction (reciprocalOn F hF hD ^ k) p).comp
    (holomorphicOpenRestriction hDV p)

theorem divideHolomorphicForm_smul (p k : ℕ) (u : C^∞⟮𝓘(ℂ, AmbientModel), V; 𝓘(ℂ), ℂ⟯)
    (η : modelOpenForms V p) :
    divideHolomorphicForm F hF hDV hD p k (u • η) =
      (u.comp ⟨Opens.inclusion hDV,contMDiff_inclusion hDV⟩) • divideHolomorphicForm F hF hDV hD p k η := by
  let j : D → V := Opens.inclusion hDV
  let hj : ContMDiff 𝓘(ℂ, AmbientModel) 𝓘(ℂ, AmbientModel) ∞ j := contMDiff_inclusion _
  let r := reciprocalOn F hF hD ^ k
  change r • Holomorphic.HolomorphicPullback.pullback j hj p (u • η) =
    u.comp ⟨j,hj⟩ • (r • Holomorphic.HolomorphicPullback.pullback j hj p η)
  rw [ManifoldHolomorphicModules.pullback_function_smul,smul_smul,smul_smul,mul_comm]

private theorem divided_coefficients (p k : ℕ) (η : modelOpenForms V p) (x : D) :
    coefficients D p (divideHolomorphicForm F hF hDV hD p k η) x =
      (F x.val)⁻¹ ^ k • coefficients V p η (Opens.inclusion hDV x) := by
  change coefficients D p ((reciprocalOn F hF hD ^ k) • holomorphicOpenRestriction hDV p η) x = _
  rw [coefficients_smul,coefficients_restrict]
  rfl

theorem divideHolomorphicForm_coefficientValue (p k : ℕ) (η : modelOpenForms V p)
    (x : D) (v : Fin p → AmbientModel) :
    (Holomorphic.CoefficientMem.formToHolomorphicCoefficients D p
      (divideHolomorphicForm F hF hDV hD p k η)).val x v =
        (F x.val)⁻¹ ^ k *
          (Holomorphic.CoefficientMem.formToHolomorphicCoefficients V p η).val (Opens.inclusion hDV x) v := by
  exact congrArg (fun w : Basic.FormValue AmbientModel p => w v) (divided_coefficients F hF hDV hD p k η x)

/-- Restriction and division on a dense open retain the numerator. -/
theorem divideHolomorphicForm_injective (hDense : Dense ((Subtype.val : V → AmbientModel) ⁻¹' (D : Set AmbientModel)))
    (p k : ℕ) : Function.Injective (divideHolomorphicForm F hF hDV hD p k) := by
  intro left right h
  apply coefficients_injective
  apply OpenD.SmoothOpenForm.ext
  intro x
  let T : Set V := (Subtype.val : V → AmbientModel) ⁻¹' (D : Set AmbientModel)
  have hEq : T ⊆ {y : V | coefficients V p left y = coefficients V p right y} := by
    intro y hy
    let z : D := ⟨y.val,hy⟩
    have hz := congrArg (fun f : modelOpenForms D p => coefficients D p f z) h
    rw [divided_coefficients,divided_coefficients] at hz
    have hf := hD z.val z.property
    have hm := congrArg (fun v : Basic.FormValue AmbientModel p => (F z.val ^ k) • v) hz
    have hs : F z.val ^ k * (F z.val)⁻¹ ^ k = 1 := by
      rw [← mul_pow,mul_inv_cancel₀ hf,one_pow]
    have hyz : Opens.inclusion hDV z = y := Subtype.ext rfl
    change coefficients V p left y = coefficients V p right y
    simpa only [smul_smul,hs,one_smul,hyz] using hm
  have hclosed : IsClosed {y : V | coefficients V p left y = coefficients V p right y} :=
    isClosed_eq (continuous_coefficients left) (continuous_coefficients right)
  apply closure_minimal hEq hclosed
  rw [hDense.closure_eq]
  exact Set.mem_univ _

/-- Moving a pole through a coordinate change multiplies the cleared
numerator by the appropriate power of the factor relating the equations. -/
theorem divideHolomorphicForm_pullback_of_factor
    {D' V' : Opens AmbientModel} (F' : AmbientModel → ℂ) (hF' : ContDiff ℂ ∞ F')
    (hD'V' : D' ≤ V') (hD' : ∀ x ∈ D', F' x ≠ 0)
    (g : V → V') (g' : D → D')
    (hg : ContMDiff 𝓘(ℂ, AmbientModel) 𝓘(ℂ, AmbientModel) ∞ g)
    (hg' : ContMDiff 𝓘(ℂ, AmbientModel) 𝓘(ℂ, AmbientModel) ∞ g')
    (hcomp : (Opens.inclusion hD'V' : D' → V') ∘ g' = g ∘ (Opens.inclusion hDV : D → V))
    (u : C^∞⟮𝓘(ℂ, AmbientModel), V; 𝓘(ℂ), ℂ⟯) (hu : ∀ x, u x ≠ 0)
    (he : ∀ x : V, F' (g x).val = u x * F x.val)
    (p k : ℕ) (η : modelOpenForms V' p) :
    divideHolomorphicForm F hF hDV hD p k (Holomorphic.HolomorphicPullback.pullback g hg p η) =
      ((u ^ k).comp ⟨Opens.inclusion hDV,contMDiff_inclusion hDV⟩) •
        Holomorphic.HolomorphicPullback.pullback g' hg' p (divideHolomorphicForm F' hF' hD'V' hD' p k η) := by
  let j : D → V := Opens.inclusion hDV
  let j' : D' → V' := Opens.inclusion hD'V'
  let hj : ContMDiff 𝓘(ℂ, AmbientModel) 𝓘(ℂ, AmbientModel) ∞ j := contMDiff_inclusion _
  let hj' : ContMDiff 𝓘(ℂ, AmbientModel) 𝓘(ℂ, AmbientModel) ∞ j' := contMDiff_inclusion _
  let ra := reciprocalOn F hF hD ^ k
  let rb := reciprocalOn F' hF' hD' ^ k
  let f := (u ^ k).comp ⟨j,hj⟩
  have hFactor : ra = f * rb.comp ⟨g',hg'⟩ := by
    apply ContMDiffMap.ext
    intro x
    change (F x.val)⁻¹ ^ k = (u (j x)) ^ k * (F' (g' x).val)⁻¹ ^ k
    have h := congrArg Subtype.val (congrFun hcomp x)
    change (g' x).val = (g (j x)).val at h
    rw [h,he,← mul_pow]
    apply congrArg (fun t : ℂ => t^k)
    have hc := hu (j x)
    have ha := hD x.val x.property
    change (F x.val)⁻¹ = u (j x) * (u (j x) * F x.val)⁻¹
    field_simp
  change ra • Holomorphic.HolomorphicPullback.pullback j hj p
      (Holomorphic.HolomorphicPullback.pullback g hg p η) =
    f • Holomorphic.HolomorphicPullback.pullback g' hg' p
      (rb • Holomorphic.HolomorphicPullback.pullback j' hj' p η)
  rw [ManifoldHolomorphicModules.pullback_function_smul,smul_smul,hFactor,
    ← Holomorphic.HolomorphicPullback.pullback_comp,← Holomorphic.HolomorphicPullback.pullback_comp]
  have hPull (v w : D → V') (hv : ContMDiff 𝓘(ℂ, AmbientModel) 𝓘(ℂ, AmbientModel) ∞ v)
      (hw : ContMDiff 𝓘(ℂ, AmbientModel) 𝓘(ℂ, AmbientModel) ∞ w) (h : v = w) :
      Holomorphic.HolomorphicPullback.pullback v hv p η = Holomorphic.HolomorphicPullback.pullback w hw p η := by
    subst w
    rfl
  exact congrArg (fun t => (f * rb.comp ⟨g',hg'⟩) • t) (hPull _ _ _ _ hcomp.symm)

private theorem poleDerivativeNumerator_coefficients (p : ℕ) (η : modelOpenForms V p) (x : V) :
    coefficients V (p + 1) (poleDerivativeNumerator F hF p V η) x =
      (2 * F x.val) • extDeriv (coefficients V p η).extension x.val -
        extDeriv (fun y => F y • (coefficients V p η).extension y) x.val := by
  rw [poleDerivativeNumerator,map_sub,map_smul]
  change (2 : ℂ) • coefficients V (p + 1)
      (equationOn F hF V • Holomorphic.DeRhamComplex.differential AmbientModel V p η) x -
    coefficients V (p + 1) (Holomorphic.DeRhamComplex.differential AmbientModel V p (equationOn F hF V • η)) x = _
  rw [coefficients_smul,coefficients_d,coefficients_d,smul_smul,OpenD.SmoothOpenForm.d_apply,
    OpenD.SmoothOpenForm.d_apply]
  have he : (coefficients V p (equationOn F hF V • η)).extension =ᶠ[𝓝 (x.val)]
      (fun y => F y • (coefficients V p η).extension y) := by
    filter_upwards [V.isOpen.mem_nhds x.property] with y hy
    exact (OpenD.SmoothOpenForm.extension_apply _ ⟨y,hy⟩).trans
      ((coefficients_smul (equationOn F hF V) η ⟨y,hy⟩).trans
        (congrArg (fun z => F y • z) (OpenD.SmoothOpenForm.extension_apply _ ⟨y,hy⟩).symm))
  rw [he.extDeriv_eq]
  rfl

/-- Differentiating a form divided by (F) divides its new numerator by (F^2). -/
theorem differential_divideHolomorphicForm (p : ℕ) (η : modelOpenForms V p) :
    Holomorphic.DeRhamComplex.differential AmbientModel D p (divideHolomorphicForm F hF hDV hD p 1 η) =
      divideHolomorphicForm F hF hDV hD (p + 1) 2 (poleDerivativeNumerator F hF p V η) := by
  apply coefficients_injective
  apply OpenD.SmoothOpenForm.ext
  intro x
  rw [coefficients_d,OpenD.SmoothOpenForm.d_apply,divided_coefficients,poleDerivativeNumerator_coefficients]
  have he : (coefficients D p (divideHolomorphicForm F hF hDV hD p 1 η)).extension =ᶠ[𝓝 (x.val)]
      (fun y => (F y)⁻¹ • (coefficients V p η).extension y) := by
    filter_upwards [D.isOpen.mem_nhds x.property] with y hy
    rw [show (coefficients D p (divideHolomorphicForm F hF hDV hD p 1 η)).extension y =
      coefficients D p (divideHolomorphicForm F hF hDV hD p 1 η) ⟨y,hy⟩ from
        OpenD.SmoothOpenForm.extension_apply _ ⟨y,hy⟩,divided_coefficients,pow_one]
    exact congrArg (fun z => (F y)⁻¹ • z)
      (OpenD.SmoothOpenForm.extension_apply (coefficients V p η) ⟨y,hDV hy⟩).symm
  rw [he.extDeriv_eq]
  have hx := hD x.val x.property
  have h := Mumford.extDeriv_simplePoleCleared
    ((hF.differentiable (by simp) x.val).restrictScalars ℝ)
    (coefficients_extension_differentiable η (Opens.inclusion hDV x)) hx
  rw [← h,smul_smul,← mul_pow,inv_mul_cancel₀ hx,one_pow,one_smul]

/-- The new pole numerator vanishes at a critical zero of the equation. -/
theorem poleDerivativeNumerator_eq_zero (p : ℕ) (η : modelOpenForms V p) (x : V)
    (h₀ : F x.val = 0) (h₁ : fderiv ℝ F x.val = 0) :
    Holomorphic.DeRhamComplex.inclusion AmbientModel V (p + 1)
      (poleDerivativeNumerator F hF p V η) x = 0 := by
  rw [← coefficients_eq_zero_iff, poleDerivativeNumerator_coefficients]
  exact Mumford.extDeriv_simplePoleNumerator_singular
    ((hF.differentiable (by simp) x.val).restrictScalars ℝ)
    (coefficients_extension_differentiable η x) h₀ h₁

end HolomorphicEquation

#print axioms differential_affineSimplePoleOnOpen
#print axioms affinePoleDifferentialNumeratorOnOpen_at_singular
#print axioms affinePoleOnOpen_injective
#print axioms differential_divideHolomorphicForm
#print axioms poleDerivativeNumerator_eq_zero
#print axioms divideHolomorphicForm_injective
#print axioms divideHolomorphicForm_smul
#print axioms divideHolomorphicForm_pullback_of_factor
#print axioms divideHolomorphicForm_coefficientValue

end

end MumfordUpstream.CubicAmbientTopology
