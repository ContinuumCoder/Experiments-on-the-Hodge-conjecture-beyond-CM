import MumfordUpstream.CyclicPeriodStraightSmoothSimplex

/-! Derivatives of the pinned Duffy cube can be computed on its actual
reversed affine disk parameter, at every interior point. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open AlgebraicGeometry CategoryTheory Filter Set
open Mumford.Cubic Mumford.CyclicPeriodField
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicTopology.DeRham.Comparison
open scoped ContDiff Manifold Topology

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

variable (b : CoverType) (p : IncidenceIndex → ℂ) (hp : Function.Injective p)

local notation "X" => (compactPeriodOver b p hp)
local notation "M" => (schemeComplexPoints X)
local notation "E" => RegularSmoothness.NativeModel X

local instance : IsIntegral (X).left := compactPeriodCurve_isIntegral b p hp
local instance : Smooth (X).hom := by
  cases b
  · exact compactGaussianStructureMap_smooth p hp
  · exact compactEisensteinStructureMap_smooth p hp

variable (D : UnbranchedAnalyticDisk b p)
variable (x y : Metric.ball D.center D.radius)

theorem compactPeriodReversedTime_mem_ball {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    t • x.val + (1-t) • y.val ∈ Metric.ball D.center D.radius :=
  (convex_ball D.center D.radius) x.property y.property ht.1
    (sub_nonneg.mpr ht.2) (by ring)

/-- The derivative of the reversed affine time in the Duffy cube has
tangent vector (x-y) in the complex parameter line. -/
theorem compactPeriodReversedTime_hasDerivAt (t : ℝ) :
    HasDerivAt (fun u : ℝ => u • x.val + (1 - u) • y.val) (x.val - y.val) t := by
  have hx := (hasDerivAt_id t).smul_const x.val
  have hy := ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).smul_const y.val
  have h := hx.add hy
  change HasDerivAt (fun u : ℝ => u • x.val + (1-u) • y.val)
    ((1 : ℝ) • x.val + (0-1 : ℝ) • y.val) t at h
  rw [one_smul, zero_sub, neg_smul, one_smul, ← sub_eq_add_neg] at h
  exact h

/-- The ambient derivative acts in the unique cube coordinate by multiplication
of the real component by the reversed segment tangent. -/
theorem compactPeriodReversedTime_hasFDerivAt (v : Fin 1 → ℝ) :
    HasFDerivAt (fun w : Fin 1 → ℝ => w 0 • x.val + (1 - w 0) • y.val)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).smulRight (x.val - y.val)) v := by
  have h := (compactPeriodReversedTime_hasDerivAt b p D x y (v 0)).hasFDerivAt.comp v
    (hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 1) v)
  let a := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0
  have ha : a.smulRight (x.val-y.val) =
      (ContinuousLinearMap.toSpanSingleton ℝ (x.val-y.val)).comp a := by
    ext w : 1
    rfl
  change HasFDerivAt _ (a.smulRight _) _
  rw [ha]
  exact h

/-- The normalized covering coordinate on the reversed segment has the
derivative obtained by the complex derivative of the branch and its real affine tangent. -/
theorem compactPeriodReversedTime_root_hasFDerivAt (v : Fin 1 → ℝ)
    (hz : v 0 • x.val + (1 - v 0) • y.val ∈ Metric.ball D.center D.radius) :
    HasFDerivAt (fun w : Fin 1 → ℝ => D.root (w 0 • x.val + (1 - w 0) • y.val))
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).smulRight
        (deriv D.root (v 0 • x.val + (1-v 0) • y.val) * (x.val-y.val))) v := by
  have ho := ((D.root_analytic _ hz).differentiableAt.hasDerivAt.hasFDerivAt).restrictScalars ℝ
  have h := ho.comp v (compactPeriodReversedTime_hasFDerivAt b p D x y v)
  let a := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0
  let c := deriv D.root (v 0 • x.val + (1-v 0) • y.val)
  have ha : a.smulRight (c * (x.val-y.val)) =
      ((ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ).comp
        (a.smulRight (x.val-y.val)) := by
    ext w : 1
    change w 0 • (c * (x.val-y.val)) = (w 0 • (x.val-y.val)) * c
    rw [Complex.real_smul, Complex.real_smul]
    ring
  change HasFDerivAt _ (a.smulRight _) _
  rw [ha]
  exact h

/-- At interior points the pinned cube and its explicit reversed-time sheet
agree on a neighborhood. This suffices whenever an integral only uses an
almost-everywhere derivative. -/
theorem compactPeriodStraightSmoothSimplex_cube_eventuallyEq
    {v : Fin 1 → ℝ} (hv : v 0 ∈ Ioo (0 : ℝ) 1) :
    (ManifoldSimplexCube.manifoldSimplexCube (compactPeriodStraightSmoothSimplex b p hp D x y)) =ᶠ[𝓝 v]
      (fun w : Fin 1 → ℝ =>
        compactPeriodDiskPoint b p hp D (w 0 • x.val + (1 - w 0) • y.val)) := by
  have h : ((fun w : Fin 1 → ℝ => w 0) ⁻¹' Ioo (0 : ℝ) 1) ∈ 𝓝 v :=
    (isOpen_Ioo.preimage (continuous_apply (0 : Fin 1))).mem_nhds hv
  filter_upwards [h] with w hw
  apply compactPeriodStraightSmoothSimplex_cube_eqOn b p hp D x y
  change (∀ i : Fin 1, 0 ≤ w i) ∧ (∀ i : Fin 1, w i ≤ 1)
  exact ⟨fun i => (Subsingleton.elim i 0).symm ▸ hw.1.le,
    fun i => (Subsingleton.elim i 0).symm ▸ hw.2.le⟩

/-- Scalar compositions with the intrinsic cube have the Fréchet derivative
of the actual reversed-time sheet expression. -/
theorem compactPeriodStraightSmoothSimplex_cube_fderiv
    (a : M → ℂ) {v : Fin 1 → ℝ} (hv : v 0 ∈ Ioo (0 : ℝ) 1) :
    fderiv ℝ
        (fun w => a (ManifoldSimplexCube.manifoldSimplexCube
          (compactPeriodStraightSmoothSimplex b p hp D x y) w)) v =
      fderiv ℝ (fun w : Fin 1 → ℝ =>
        a (compactPeriodDiskPoint b p hp D (w 0 • x.val + (1 - w 0) • y.val))) v := by
  exact ((compactPeriodStraightSmoothSimplex_cube_eventuallyEq b p hp D x y hv).fun_comp a).fderiv_eq

/-- Intrinsic manifold derivatives of the actual cube can be read from the
explicit sheet formula at the interior points. -/
theorem compactPeriodStraightSmoothSimplex_cube_mfderiv
    {v : Fin 1 → ℝ} (hv : v 0 ∈ Ioo (0 : ℝ) 1) :
    mfderiv 𝓘(ℝ, Fin 1 → ℝ) 𝓘(ℝ, E)
        (ManifoldSimplexCube.manifoldSimplexCube (compactPeriodStraightSmoothSimplex b p hp D x y)) v =
      mfderiv 𝓘(ℝ, Fin 1 → ℝ) 𝓘(ℝ, E)
        (fun w : Fin 1 → ℝ =>
          compactPeriodDiskPoint b p hp D (w 0 • x.val + (1 - w 0) • y.val)) v :=
  (compactPeriodStraightSmoothSimplex_cube_eventuallyEq b p hp D x y hv).mfderiv_eq

#print axioms compactPeriodReversedTime_hasDerivAt
#print axioms compactPeriodReversedTime_root_hasFDerivAt
#print axioms compactPeriodStraightSmoothSimplex_cube_fderiv
#print axioms compactPeriodStraightSmoothSimplex_cube_mfderiv

end

end MumfordUpstream.CyclicPeriodCompactCurve
