import MumfordUpstream.CyclicPeriodFirstCoordinatesOnDisk
import MumfordUpstream.CyclicPeriodFirstSmoothValue
import MumfordUpstream.CyclicPeriodStraightCubeDerivative
import OAI.Topology.Euclidean.OpenCoordinateTransport

/-! The compact first form on the original smooth straight simplex. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open AlgebraicGeometry CategoryTheory Filter Set TopologicalSpace Mumford.Cubic Mumford.CyclicPeriodField
open OAI.AlgebraicGeometry OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicTopology.DeRham.Comparison
open OAI.Analysis.DifferentialForms.Manifold
open scoped Manifold ContDiff Topology Simplicial

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1600000

variable (b : CoverType) (p : IncidenceIndex → ℂ) (hp : Function.Injective p)

local notation "X" => (compactPeriodOver b p hp)
local notation "F" => (periodFiniteChart b p hp)
local notation "U" => ((F).firstDifferentialOpen false)
local notation "W" => (Open.AffineIsoEvaluation.analyticOpen X U)
local notation "M" => (ComplexPoints.Analytic.SchemePointHomeomorphs.schemeComplexPoints X)

local instance : IsIntegral (X).left := compactPeriodCurve_isIntegral b p hp
local instance : Smooth (X).hom := (F).structureSmooth

local notation "Model" => (RegularSmoothness.NativeModel X)
local notation "CubeModel" => (Fin 1 → ℝ)
local notation "eval" => (Open.AffineIsoEvaluation.sectionEvaluationOn X U)
local notation "evalSmooth" => (Open.SmoothEvaluation.sectionEvaluationOn_smooth X U)
local notation "rootSection" => ((F).finiteToSection (finitePeriodRoot b p hp))
local notation "parameterSection" => ((F).finiteToSection (finitePeriodParameter b p hp))

attribute [local instance] Algebraic.Sheaves.sectionAlgebra

/-- At every interior Duffy parameter, integration of the globally defined
first form uses exactly the reversed straight-segment coefficient of dt/y. -/
theorem compactPeriodStraightForm_coefficient (η : Algebra.SmoothManifoldForm Model M 1)
    (hη : Algebra.SmoothManifoldForm.onOpen W η =
      Open.SmoothForms.openSmoothFormMap X U 1 (localFirstOneForm b p hp false))
    (D : UnbranchedAnalyticDisk b p) (x y : Metric.ball D.center D.radius)
    (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) :
    ManifoldCubeIntegration.manifoldCubePullback
        (ManifoldSimplexCube.manifoldSimplexCube (compactPeriodStraightSmoothSimplex b p hp D x y))
        η (fun _ => s) (fun j => Pi.single j 1) =
      (x.val - y.val) / D.root (s • x.val + (1-s) • y.val) := by
  let cube := ManifoldSimplexCube.manifoldSimplexCube (compactPeriodStraightSmoothSimplex b p hp D x y)
  let ℓ (v : CubeModel) := v 0 • x.val + (1 - v 0) • y.val
  let g (v : CubeModel) := compactPeriodFiniteRangeDiskPoint b p hp D (ℓ v)
  let S : Set CubeModel := (fun v : CubeModel => v 0) ⁻¹' Ioo (0 : ℝ) 1
  let v : CubeModel := fun _ => s
  let k : Fin 1 → CubeModel := fun j => Pi.single j 1
  have hS : IsOpen S := isOpen_Ioo.preimage (continuous_apply 0)
  have hv : v ∈ S := hs
  have hcompact (z : CubeModel) (hz : z ∈ S) : (g z).val = cube z := by
    change (compactPeriodFiniteRangeDiskPoint b p hp D (ℓ z)).val = cube z
    rw [compactPeriodFiniteRangeDiskPoint_val]
    exact (compactPeriodStraightSmoothSimplex_cube_eventuallyEq b p hp D x y hz).eq_of_nhds.symm
  have hval (z : CubeModel) (hz : z ∈ S) :
      (fun w => (g w).val) =ᶠ[𝓝 z] cube := by
    have h : ∀ᶠ w in 𝓝 z, w ∈ S := hS.mem_nhds hz
    exact h.mono (fun w hw => hcompact w hw)
  have hg : ContMDiffOn 𝓘(ℝ, CubeModel) 𝓘(ℝ, Model) ∞ g S := by
    intro z hz
    have hpnt := cube.smooth.contMDiffAt.congr_of_eventuallyEq (hval z hz)
    apply (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff g S z).mp
    exact hpnt.contMDiffWithinAt
  have hBall (z : CubeModel) (hz : z ∈ S) : ℓ z ∈ Metric.ball D.center D.radius :=
    compactPeriodReversedTime_mem_ball b p D x y ⟨hz.1.le, hz.2.le⟩
  have hyVal : eval rootSection (g v) = D.root (ℓ v) :=
    finiteSection_root_evaluate_on_disk b p hp D (hBall v hv)
  have htVal : (fun z => eval parameterSection (g z)) =ᶠ[𝓝 v] ℓ := by
    have h : ∀ᶠ w in 𝓝 v, w ∈ S := hS.mem_nhds hv
    exact h.mono (fun z hz => finiteSection_parameter_evaluate_on_disk b p hp D (hBall z hz))
  have hDiff := pullback_oneSymbol_euclidean eval evalSmooth 1 parameterSection hS hg hv k
  rw [htVal.fderiv_eq, (compactPeriodReversedTime_hasFDerivAt b p D x y v).fderiv] at hDiff
  have hNative := compactPeriodFirstSmoothForm_mul_root b p hp η hη
  have hOnCube := congrArg (fun f : Algebra.SmoothManifoldForm Model W 1 =>
    (f.val.pullback (E := CubeModel) g).toNormedSpace v k) hNative
  rw [hDiff] at hOnCube
  have hg' := (hg v hv).contMDiffAt (hS.mem_nhds hv)
  have hInc : ContMDiffAt 𝓘(ℝ, Model) 𝓘(ℝ, Model) ∞ (Subtype.val : W → M) (g v) :=
    (contMDiff_subtype_val (I := 𝓘(ℝ, Model)) (n := ∞)).contMDiffAt
  have hder :
      mfderiv 𝓘(ℝ, CubeModel) 𝓘(ℝ, Model) cube v =
        (mfderiv 𝓘(ℝ, Model) 𝓘(ℝ, Model) (Subtype.val : W → M) (g v)).comp
          (mfderiv 𝓘(ℝ, CubeModel) 𝓘(ℝ, Model) g v) := by
    have hEq :
        mfderiv 𝓘(ℝ, CubeModel) 𝓘(ℝ, Model) (Subtype.val ∘ g) v =
          mfderiv 𝓘(ℝ, CubeModel) 𝓘(ℝ, Model) cube v := by
      apply ContinuousLinearMap.ext
      intro w
      exact DFunLike.congr_fun ((hval v hv).mfderiv_eq
        (I := 𝓘(ℝ, CubeModel)) (I' := 𝓘(ℝ, Model))) w
    exact hEq.symm.trans (mfderiv_comp v
      (hInc.mdifferentiableAt (by simp)) (hg'.mdifferentiableAt (by simp)))
  let kT (i : Fin 1) := (NormedSpace.fromTangentSpace (𝕜 := ℝ) v).symm (k i)
  change eval rootSection (g v) *
    (η.val (g v).val) (fun i =>
      mfderiv 𝓘(ℝ, Model) 𝓘(ℝ, Model) (Subtype.val : W → M) (g v)
        (mfderiv 𝓘(ℝ, CubeModel) 𝓘(ℝ, Model) g v (kT i))) = _ at hOnCube
  have hProj :
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).smulRight
        (x.val - y.val)) (k 0) = x.val - y.val := by
    simp [k]
  rw [hProj] at hOnCube
  have hVec :
      (fun i => mfderiv 𝓘(ℝ, Model) 𝓘(ℝ, Model) (Subtype.val : W → M) (g v)
        (mfderiv 𝓘(ℝ, CubeModel) 𝓘(ℝ, Model) g v (kT i))) =
        (fun i => mfderiv 𝓘(ℝ, CubeModel) 𝓘(ℝ, Model) cube v (kT i)) := by
    funext i
    exact DFunLike.congr_fun hder.symm (kT i)
  have hOne : eval 1 (g v) = 1 := by simp
  rw [hVec, hyVal, hOne, one_mul, hcompact v hv] at hOnCube
  rw [ManifoldCubeIntegration.manifoldCubePullback_apply]
  apply (eq_div_iff (D.root_ne_zero (hBall v hv))).mpr
  change (η.val (cube v) (fun i =>
    mfderiv 𝓘(ℝ, CubeModel) 𝓘(ℝ, Model) cube v (kT i))) * D.root (ℓ v) = x.val - y.val
  rw [mul_comm]
  exact hOnCube

#print axioms compactPeriodStraightForm_coefficient

end

end MumfordUpstream.CyclicPeriodCompactCurve
