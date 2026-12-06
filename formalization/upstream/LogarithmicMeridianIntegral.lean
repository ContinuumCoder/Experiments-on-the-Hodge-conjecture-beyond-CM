import MumfordUpstream.CyclicPeriodOneSimplexIntegration
import OAI.AlgebraicTopology.DeRham.Comparison.SmoothSimplexClass
import OAI.Analysis.DifferentialForms.Manifold.DegreeZero
import OAI.Analysis.DifferentialForms.Manifold.FunctionMultiplication
import OAI.Analysis.DifferentialForms.Manifold.LocalNormedFormEquivalence
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The ordinary logarithmic one-form on the punctured normal plane and
its integral on the counterclockwise meridian as a smooth singular simplex. -/

namespace MumfordUpstream.LogarithmicMeridian

open CategoryTheory Opposite Filter Set TopologicalSpace MeasureTheory
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.DeRham.Comparison
open OAI.Analysis.DifferentialForms.Manifold
open scoped ContDiff Manifold Simplicial Topology
open scoped OAI.Geometry.Foundations.ConvexStdSimplexMetric.Convexity.StdSimplex

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

/-- The punctured normal plane in the ordinary analytic topology. -/
def puncturedPlane : Opens ℂ :=
  ⟨{w | w ≠ 0}, isOpen_ne_fun continuous_id continuous_const⟩

private def angularVelocity : ℂ := 2 * (Real.pi : ℂ) * Complex.I

private def meridianValue (r t : ℝ) : ℂ :=
  r • Complex.exp (t • angularVelocity)

private theorem meridianValue_smooth (r : ℝ) : ContDiff ℝ ∞ (meridianValue r) := by
  unfold meridianValue
  fun_prop

private def meridianPath (r : ℝ) (hr : 0 < r) (t : ℝ) : puncturedPlane :=
  ⟨meridianValue r t, smul_ne_zero hr.ne' (Complex.exp_ne_zero _)⟩

private theorem meridianPath_smooth (r : ℝ) (hr : 0 < r) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ (meridianPath r hr) :=
  (ContMDiff.subtypeVal_comp_iff puncturedPlane _).mp (meridianValue_smooth r).contMDiff

private def continuousMeridianSimplex (r : ℝ) (hr : 0 < r) :
    C(Convexity.StdSimplex ℝ (Fin 2), puncturedPlane) :=
  ⟨fun w => meridianPath r hr ((w.weights : Fin 2 → ℝ) 1),
    (meridianPath_smooth r hr).continuous.comp (Convexity.StdSimplex.continuous_weights_apply ℝ 1)⟩

/-- The meridian traverses the circle counterclockwise once when the
second barycentric weight goes from zero to one. -/
def smoothMeridian (r : ℝ) (hr : 0 < r) :
    (ManifoldSmooth.manifoldSmoothSingularSubcomplex ℂ puncturedPlane).toSSet _⦋1⦌ := by
  let e := (TopCat.of puncturedPlane).toSSetObjEquiv (op ⦋1⦌)
  refine ⟨e.symm (continuousMeridianSimplex r hr),?_⟩
  let F (w : Fin 2 → ℝ) := meridianPath r hr (w 1)
  refine ⟨F,univ,isOpen_univ,subset_univ _, ?_,?_⟩
  · have hf : ContDiff ℝ ∞ (fun w : Fin 2 → ℝ => w 1) := by fun_prop
    exact ((meridianPath_smooth r hr).comp hf.contMDiff).contMDiffOn
  · intro w
    rw [e.apply_symm_apply]
    rfl

@[simp]
theorem smoothMeridian_apply (r : ℝ) (hr : 0 < r)
    (w : Convexity.StdSimplex ℝ (Fin 2)) :
    (((TopCat.of puncturedPlane).toSSetObjEquiv (op ⦋1⦌) (smoothMeridian r hr).val w).val : ℂ) =
      r • Complex.exp ((w.weights : Fin 2 → ℝ) 1 • (2 * (Real.pi : ℂ) * Complex.I)) := by
  let e := (TopCat.of puncturedPlane).toSSetObjEquiv (op ⦋1⦌)
  change (e (e.symm (continuousMeridianSimplex r hr)) w).val = _
  rw [Equiv.apply_symm_apply]
  rfl

private def complexCoordinateZeroForm : Basic.SmoothForm ℂ 0 :=
  Functions.SmoothFunction.toZeroForm ⟨id,by
    change ContDiff ℝ ∞ (id : ℂ → ℂ)
    exact contDiff_id⟩

private def dw : Algebra.SmoothManifoldForm ℂ ℂ 1 :=
  (Basic.SmoothForm.d complexCoordinateZeroForm).toManifold

private theorem inverse_smooth :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun z : puncturedPlane => (z.val : ℂ)⁻¹) := by
  intro z
  have h := (contDiffAt_inv (𝕜 := ℂ) (n := ∞) z.property).restrict_scalars ℝ
  exact h.contMDiffAt.comp z (contMDiff_subtype_val (I := 𝓘(ℝ, ℂ)) (n := ∞)).contMDiffAt

/-- The genuine smooth one-form `w⁻¹ dw` on the punctured normal plane. -/
def logarithmicNormalForm : Algebra.SmoothManifoldForm ℂ puncturedPlane 1 :=
  Algebra.SmoothManifoldForm.smulByFunction (fun z : puncturedPlane => (z.val : ℂ)⁻¹) inverse_smooth
    (Algebra.SmoothManifoldForm.pullback (Subtype.val : puncturedPlane → ℂ)
      (contMDiff_subtype_val (I := 𝓘(ℝ, ℂ)) (n := ∞)) dw)

private abbrev cubeModel := Fin 1 → ℝ

private theorem logarithmicCube_eval
    (s : ManifoldCubeIntegration.SmoothManifoldCube ℂ puncturedPlane 1)
    (w : cubeModel) (k : Fin 1 → cubeModel) :
    ManifoldCubeIntegration.manifoldCubePullback s logarithmicNormalForm w k =
      (s w).val⁻¹ * fderiv ℝ (fun v => (s v).val) w (k 0) := by
  let f (z : puncturedPlane) : ℂ := z.val⁻¹
  let ι : puncturedPlane → ℂ := Subtype.val
  let hι := contMDiff_subtype_val (I := 𝓘(ℝ, ℂ)) (U := puncturedPlane) (n := ∞)
  let α := Algebra.SmoothManifoldForm.pullback ι hι dw
  have hScale :
      ManifoldCubeIntegration.manifoldCubePullback s logarithmicNormalForm w k =
        f (s w) * ManifoldCubeIntegration.manifoldCubePullback s α w k := by
    rfl
  have hCompose :
      ManifoldCubeIntegration.manifoldCubePullback s α =
        Basic.SmoothForm.pullback (ι ∘ s.toFun) (hι.comp s.smooth).contDiff
          (Basic.SmoothForm.d complexCoordinateZeroForm) := by
    rw [ManifoldCubeIntegration.manifoldCubePullback_apply]
    change (Algebra.SmoothManifoldForm.pullback s.toFun s.smooth
       (Algebra.SmoothManifoldForm.pullback ι hι dw)).toNormedSpace = _
    rw [← Algebra.SmoothManifoldForm.pullback_comp]
    rw [NormedManifoldPullback.toNormedSpace_pullback_self (ι ∘ s.toFun) (hι.comp s.smooth).contDiff]
    exact congrArg (Basic.SmoothForm.pullback (ι ∘ s.toFun) (hι.comp s.smooth).contDiff)
      (NormedSpace.smoothFormManifoldEquiv.symm_apply_apply _)
  rw [hScale,hCompose]
  change f (s w) * Basic.SmoothForm.d complexCoordinateZeroForm ((ι ∘ s.toFun) w)
    (fun j => fderiv ℝ (ι ∘ s.toFun) w (k j)) = _
  unfold complexCoordinateZeroForm
  rw [Functions.SmoothFunction.d_toZeroForm_apply]
  change f (s w) * ((fderiv ℝ (id : ℂ → ℂ) ((ι ∘ s.toFun) w))
    (fderiv ℝ (ι ∘ s.toFun) w (k 0))) = _
  rw [fderiv_id]
  rfl

private theorem meridian_cube_eqOn (r : ℝ) (hr : 0 < r) :
    EqOn (ManifoldSimplexCube.manifoldSimplexCube (smoothMeridian r hr))
      (fun w : cubeModel => meridianPath r hr (1-w 0)) (StokesF.SingularCubeStokes.unitCube 1) := by
  let F (w : Fin 2 → ℝ) := meridianPath r hr (w 1)
  let e := (TopCat.of puncturedPlane).toSSetObjEquiv (op ⦋1⦌)
  have h := ManifoldSimplexCube.manifoldSimplexCube_eqOn_extension (smoothMeridian r hr) F (by
    intro w
    change F w = (e (e.symm (continuousMeridianSimplex r hr))) w
    rw [Equiv.apply_symm_apply]
    rfl)
  intro w hw
  refine (h hw).trans ?_
  change meridianPath r hr (DuffyCoordinates.Duffy.coordinates 1 w 1) = _
  have h₁ : DuffyCoordinates.Duffy.coordinates 1 w 1 = 1-w 0 := by
    change (1-w 0)*1 = _
    rw [mul_one]
  rw [h₁]

private theorem meridian_cube_eventuallyEq (r : ℝ) (hr : 0 < r) {w : cubeModel}
    (hw : w 0 ∈ Ioo (0:ℝ) 1) :
    (ManifoldSimplexCube.manifoldSimplexCube (smoothMeridian r hr)) =ᶠ[𝓝 w]
      (fun v : cubeModel => meridianPath r hr (1-v 0)) := by
  have h : ((fun v : cubeModel => v 0) ⁻¹' Ioo (0:ℝ) 1) ∈ 𝓝 w :=
    (isOpen_Ioo.preimage (continuous_apply 0)).mem_nhds hw
  filter_upwards [h] with v hv
  apply meridian_cube_eqOn r hr
  exact ⟨fun j => (Subsingleton.elim j 0).symm ▸ hv.1.le,
    fun j => (Subsingleton.elim j 0).symm ▸ hv.2.le⟩

private theorem meridian_reversed_derivative (r : ℝ) (w : cubeModel) (k : cubeModel) :
    fderiv ℝ (fun v : cubeModel => meridianValue r (1-v 0)) w k =
      -(k 0 • angularVelocity * meridianValue r (1-w 0)) := by
  let A : cubeModel →L[ℝ] ℂ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).smulRight angularVelocity
  let t (v : cubeModel) : ℂ := (1-v 0) • angularVelocity
  have ht : HasFDerivAt t (-A) w := by
    have hconst : HasFDerivAt (fun _ : cubeModel => angularVelocity) 0 w :=
      hasFDerivAt_const (𝕜 := ℝ) angularVelocity w
    convert hconst.sub A.hasFDerivAt using 1
    · funext v
      change (1-v 0) • angularVelocity = angularVelocity - v 0 • angularVelocity
      rw [sub_smul,one_smul]
    · rw [zero_sub]
  have hexp := ((Complex.hasDerivAt_exp (t w)).hasFDerivAt).restrictScalars ℝ
  have h := (hexp.comp w ht).const_smul r
  have h' : HasFDerivAt (fun v : cubeModel => r • Complex.exp (t v))
      (r • ((ContinuousLinearMap.toSpanSingleton ℂ (Complex.exp (t w))).restrictScalars ℝ).comp (-A)) w := h
  change fderiv ℝ (fun v : cubeModel => r • Complex.exp (t v)) w k = _
  rw [h'.fderiv]
  change r • ((-A k) * Complex.exp (t w)) =
    -(k 0 • angularVelocity * (r • Complex.exp (t w)))
  change r • (-(k 0 • angularVelocity) * Complex.exp (t w)) = _
  simp only [Complex.real_smul]
  ring

private theorem meridian_integrand (r : ℝ) (hr : 0 < r) (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
    ManifoldCubeIntegration.manifoldCubePullback
      (ManifoldSimplexCube.manifoldSimplexCube (smoothMeridian r hr))
      logarithmicNormalForm (fun _ => t) (fun j => Pi.single j 1) = -angularVelocity := by
  let v : cubeModel := fun _ => t
  let s := ManifoldSimplexCube.manifoldSimplexCube (smoothMeridian r hr)
  rw [logarithmicCube_eval]
  have hs : (s v).val = meridianValue r (1-v 0) :=
    congrArg Subtype.val ((meridian_cube_eventuallyEq r hr ht).eq_of_nhds)
  have hD : fderiv ℝ (fun w => (s w).val) v =
      fderiv ℝ (fun w : cubeModel => meridianValue r (1-w 0)) v :=
    ((meridian_cube_eventuallyEq r hr ht).fun_comp Subtype.val).fderiv_eq
  change (s v).val⁻¹ * fderiv ℝ (fun w => (s w).val) v (Pi.single 0 1) = _
  rw [hs,hD,meridian_reversed_derivative,Pi.single_eq_same,one_smul]
  have hn : meridianValue r (1-v 0) ≠ 0 := (meridianPath r hr (1-v 0)).property
  calc
    _ = -angularVelocity * ((meridianValue r (1-v 0))⁻¹ * meridianValue r (1-v 0)) := by ring
    _ = _ := by rw [inv_mul_cancel₀ hn,mul_one]

/-- The actual smooth-singular integral of `dw/w` on the meridian is
`2 π i` for every positive radius, with the ordinary positive orientation. -/
theorem smoothMeridian_integral_logarithmicNormalForm (r : ℝ) (hr : 0 < r) :
    SmoothSimplexIntegration.smoothSimplexIntegration (smoothMeridian r hr) logarithmicNormalForm =
      2 * (Real.pi : ℂ) * Complex.I := by
  rw [MumfordUpstream.CyclicPeriodCompactCurve.smoothSimplexIntegration_one_eq_interval]
  rw [intervalIntegral.integral_congr_Ioo_of_le zero_le_one (meridian_integrand r hr)]
  rw [intervalIntegral.integral_const,sub_zero,one_smul,neg_neg]
  rfl

/-- A genuine logarithmic form with a smooth ambient numerator. -/
def logarithmicFormWithNumerator (g : ℂ → ℂ) (hg : ContDiff ℝ ∞ g) :
    Algebra.SmoothManifoldForm ℂ puncturedPlane 1 :=
  Algebra.SmoothManifoldForm.smulByFunction (g ∘ (Subtype.val : puncturedPlane → ℂ))
    (hg.contMDiff.comp contMDiff_subtype_val) logarithmicNormalForm

private theorem meridianValue_eq_circleMap (r t : ℝ) :
    meridianValue r t = circleMap 0 r (2 * Real.pi * t) := by
  unfold meridianValue angularVelocity circleMap
  rw [zero_add,Complex.real_smul]
  congr 1
  congr 1
  push_cast
  rw [Complex.real_smul]
  ring

/-- Cauchy's formula on the actual smooth singular meridian. The residue
of `g(w) dw/w` is the numerator evaluated at the origin. -/
theorem smoothMeridian_integral_logarithmicNumerator (g : ℂ → ℂ) (hg : ContDiff ℝ ∞ g)
    (r : ℝ) (hr : 0 < r) (holo : DiffContOnCl ℂ g (Metric.ball 0 r)) :
    SmoothSimplexIntegration.smoothSimplexIntegration (smoothMeridian r hr)
      (logarithmicFormWithNumerator g hg) = 2 * (Real.pi : ℂ) * Complex.I * g 0 := by
  rw [CyclicPeriodCompactCurve.smoothSimplexIntegration_one_eq_interval]
  have hInt (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
      ManifoldCubeIntegration.manifoldCubePullback
        (ManifoldSimplexCube.manifoldSimplexCube (smoothMeridian r hr))
        (logarithmicFormWithNumerator g hg) (fun _ => t) (fun j => Pi.single j 1) =
      -(angularVelocity * g (meridianValue r (1-t))) := by
    let s := ManifoldSimplexCube.manifoldSimplexCube (smoothMeridian r hr)
    change g (s (fun _ => t)).val *
      ManifoldCubeIntegration.manifoldCubePullback s logarithmicNormalForm
        (fun _ => t) (fun j => Pi.single j 1) = _
    have hs : (s (fun _ => t)).val = meridianValue r (1-t) :=
      congrArg Subtype.val ((meridian_cube_eventuallyEq r hr ht).eq_of_nhds)
    rw [hs,meridian_integrand r hr t ht]
    ring
  rw [intervalIntegral.integral_congr_Ioo_of_le zero_le_one hInt, intervalIntegral.integral_neg, neg_neg]
  have hChange := intervalIntegral.integral_comp_sub_left
    (fun t : ℝ => angularVelocity * g (meridianValue r t)) (a := 0) (b := 1) 1
  rw [hChange,sub_self,sub_zero]
  let F (t : ℝ) := deriv (circleMap 0 r) t • ((circleMap 0 r t)⁻¹ * g (circleMap 0 r t))
  have hParam : (∫ t in (0 : ℝ)..1, angularVelocity * g (meridianValue r t)) =
      ∮ z in C(0,r), z⁻¹ * g z := by
    calc
      _ = (2 * Real.pi) • ∫ t in (0 : ℝ)..1, F (2 * Real.pi * t) := by
        rw [← intervalIntegral.integral_smul]
        apply intervalIntegral.integral_congr
        intro t _
        dsimp only [F]
        rw [deriv_circleMap, ← meridianValue_eq_circleMap]
        have hw : meridianValue r t ≠ 0 := (meridianPath r hr t).property
        simp only [Complex.real_smul, smul_eq_mul, angularVelocity]
        field_simp
        push_cast
        ring
      _ = _ := by
        simpa [circleIntegral,F] using
          intervalIntegral.smul_integral_comp_mul_left F (a := (0 : ℝ)) (b := 1) (2 * Real.pi)
  rw [hParam]
  have hC := holo.circleIntegral_sub_inv_smul (Metric.mem_ball_self hr : (0 : ℂ) ∈ Metric.ball 0 r)
  simpa only [sub_zero,smul_eq_mul] using hC

private def normedLogarithmicForm : Basic.RawForm ℂ 1 :=
  fun z => z⁻¹ • ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℂ 0 (ContinuousLinearMap.id ℝ ℂ)

private theorem normedLogarithmicForm_smooth :
    ContDiffOn ℝ ∞ normedLogarithmicForm (puncturedPlane : Set ℂ) := by
  have h : ContDiffOn ℝ ∞ (fun w : ℂ => w⁻¹) (puncturedPlane : Set ℂ) := by
    intro z hz
    exact ((contDiffAt_inv (𝕜 := ℂ) (n := ∞) hz).restrict_scalars ℝ).contDiffWithinAt
  exact h.smul contDiffOn_const

private theorem normedLogarithmicForm_closed (z : puncturedPlane) :
    extDeriv normedLogarithmicForm z.val = 0 := by
  ext v
  have hD (a b : ℂ) : fderiv ℝ (fun w : ℂ => w⁻¹ * a) z.val b = (-(z.val ^ 2)⁻¹ * a) * b := by
    have h := (((hasDerivAt_inv z.property).mul_const a).hasFDerivAt).restrictScalars ℝ
    rw [h.fderiv]
    change b * (-(z.val ^ 2)⁻¹ * a) = _
    rw [mul_comm]
  rw [extDeriv_apply
    ((normedLogarithmicForm_smooth z.val z.property).contDiffAt
      (puncturedPlane.isOpen.mem_nhds z.property) |>.differentiableAt (by simp)) v,
    Fin.sum_univ_two]
  change (-1)^((0 : Fin 2).val) • fderiv ℝ (fun w : ℂ => w⁻¹ * v 1) z.val (v 0) +
    (-1)^((1 : Fin 2).val) • fderiv ℝ (fun w : ℂ => w⁻¹ * v 0) z.val (v 1) = 0
  simp only [Fin.val_zero,Fin.val_one,pow_zero,pow_one,one_zsmul,neg_one_zsmul,hD]
  ring

private theorem logarithmicNormalForm_eq_intrinsic :
    logarithmicNormalForm = OpenEquivalence.smoothOpenManifoldEquiv puncturedPlane 1
      (OpenD.SmoothOpenForm.ofRaw puncturedPlane normedLogarithmicForm normedLogarithmicForm_smooth) := by
  apply Algebra.SmoothManifoldForm.ext
  intro z
  unfold logarithmicNormalForm
  rw [Algebra.SmoothManifoldForm.smulByFunction_apply,Algebra.SmoothManifoldForm.pullback_apply,
    OpenEquivalence.smoothOpenManifoldEquiv_apply]
  ext v
  let L := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Subtype.val : puncturedPlane → ℂ) z
  change z.val⁻¹ * (Basic.SmoothForm.d complexCoordinateZeroForm) z.val
      (fun i => NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val (L (v i))) =
    z.val⁻¹ * OpenEquivalence.openTangentEquiv z (v 0)
  unfold complexCoordinateZeroForm
  rw [Functions.SmoothFunction.d_toZeroForm_apply]
  change z.val⁻¹ * fderiv ℝ (id : ℂ → ℂ) z.val
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val (L (v 0))) =
      z.val⁻¹ * OpenEquivalence.openTangentEquiv z (v 0)
  rw [fderiv_id,ContinuousLinearMap.id_apply,
    LocalNormedFormEquivalence.openTangentEquiv_eq_intrinsic]
  rfl

/-- The analytic logarithmic normal form defines a real de Rham class
on the punctured normal plane, with complex coefficients. -/
theorem logarithmicNormalForm_closed : Algebra.SmoothManifoldForm.d logarithmicNormalForm = 0 := by
  rw [logarithmicNormalForm_eq_intrinsic,OpenEquivalence.smoothOpenManifoldEquiv_d]
  have h : OpenD.SmoothOpenForm.d
      (OpenD.SmoothOpenForm.ofRaw puncturedPlane normedLogarithmicForm normedLogarithmicForm_smooth) = 0 := by
    apply OpenD.SmoothOpenForm.ext
    intro z
    rw [OpenD.SmoothOpenForm.d_ofRaw_apply]
    exact normedLogarithmicForm_closed z
  rw [h]
  exact (OpenEquivalence.smoothOpenManifoldEquiv puncturedPlane 2).map_zero

/-- The closed differential `(2πi)⁻¹ dw/w`. -/
def normalizedLogarithmicForm : ManifoldDeRham.manifoldClosedForms ℂ puncturedPlane 1 :=
  ⟨angularVelocity⁻¹ • logarithmicNormalForm, by
    change Algebra.SmoothManifoldForm.d (angularVelocity⁻¹ • logarithmicNormalForm) = 0
    rw [map_smul, logarithmicNormalForm_closed, smul_zero]⟩

theorem normalizedLogarithmicForm_apply (z : puncturedPlane)
    (v : Fin 1 → TangentSpace 𝓘(ℝ, ℂ) z) :
    normalizedLogarithmicForm.val z v =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * z.val⁻¹ *
        OpenEquivalence.openTangentEquiv z (v 0) := by
  change (angularVelocity⁻¹ • logarithmicNormalForm) z v = _
  rw [logarithmicNormalForm_eq_intrinsic, Algebra.SmoothManifoldForm.smul_apply,
    OpenEquivalence.smoothOpenManifoldEquiv_apply, OpenD.SmoothOpenForm.ofRaw_apply]
  change angularVelocity⁻¹ * (z.val⁻¹ * OpenEquivalence.openTangentEquiv z (v 0)) = _
  rw [mul_assoc]
  rfl

/-- The smooth integration cocycle of the normalized logarithmic form. -/
def normalizedMeridianCocycle :=
  SmoothSimplexClass.smoothSimplexIntegrationCocycle ℂ puncturedPlane 1 normalizedLogarithmicForm

theorem normalizedMeridianCocycle_evaluate (r : ℝ) (hr : 0 < r) :
    Coefficients.simplicialEvaluation
      (ManifoldSmooth.manifoldSmoothSingularSubcomplex ℂ puncturedPlane).toSSet
      (ModuleCat.of ℂ ℂ) (smoothMeridian r hr) normalizedMeridianCocycle.val = 1 := by
  rw [normalizedMeridianCocycle,SmoothSimplexClass.smoothSimplexIntegrationCocycle_evaluation]
  change SmoothSimplexIntegration.smoothSimplexIntegration (smoothMeridian r hr)
    (angularVelocity⁻¹ • logarithmicNormalForm) = 1
  rw [map_smul,smoothMeridian_integral_logarithmicNormalForm]
  have hn : angularVelocity ≠ 0 := by
    unfold angularVelocity
    exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  exact inv_mul_cancel₀ hn

#print axioms smoothMeridian
#print axioms logarithmicNormalForm
#print axioms smoothMeridian_integral_logarithmicNormalForm
#print axioms smoothMeridian_integral_logarithmicNumerator
#print axioms normalizedMeridianCocycle_evaluate

end
end MumfordUpstream.LogarithmicMeridian
