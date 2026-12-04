import MumfordUpstream.CubicSphereBoxRelativeBetti
import OAI.Analysis.DifferentialForms.Manifold.IntrinsicOpenEquivalence
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! A top form expressed in the complex coordinate volume pulls back
to a real cube by the complex determinant of the actual tangent columns. -/

namespace MumfordUpstream.CubicAnalyticJets

open MeasureTheory Set TopologicalSpace
open OAI.Analysis.DifferentialForms.Manifold
open OAI.AlgebraicTopology.DeRham.Comparison.ManifoldCubeIntegration
open scoped ContDiff Manifold

noncomputable section
set_option maxHeartbeats 1000000

/-- The actual determinant coefficient in the OAI manifold cube
integral. The smooth form may be represented by any scalar times the
complex coordinate volume on the open set. -/
theorem manifoldCubeIntegration_complexCoordinateDet
    {n : ℕ} (W : Opens (Fin n → ℂ)) (σ : SmoothManifoldCube (Fin n → ℂ) W n)
    (form : Algebra.SmoothManifoldForm (Fin n → ℂ) W n) (a : W → ℂ)
    (hForm : ∀ (x : W) (v : Fin n → TangentSpace 𝓘(ℝ, Fin n → ℂ) x),
      form x v = a x * (Matrix.of (fun i j =>
        mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) (Subtype.val : W → (Fin n → ℂ)) x
          (v j) i)).det) :
    manifoldCubeIntegration σ form =
      ∫ x in Icc (fun _ : Fin n => (0 : ℝ)) (fun _ => 1), a (σ x) *
        (Matrix.of (fun i j => fderiv ℝ (fun y => (σ y).val) x (Pi.single j 1) i)).det := by
  rw [manifoldCubeIntegration_eq_integral]
  apply setIntegral_congr_fun measurableSet_Icc
  intro x _
  rw [manifoldCubePullback_apply]
  change form (σ x) (fun j => mfderiv 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℂ) σ.toFun x
    (Pi.single j 1)) = _
  rw [hForm]
  let I := 𝓘(ℝ, Fin n → ℝ)
  let I' := 𝓘(ℝ, Fin n → ℂ)
  let f := σ.toFun
  let g : W → (Fin n → ℂ) := Subtype.val
  have hcomp := mfderiv_comp (I := I) (I' := I') (I'' := I') (f := f) (g := g) x
    ((contMDiff_subtype_val (I := I') (U := W) (n := ∞)).mdifferentiableAt (by simp))
    (σ.smooth.mdifferentiableAt (by simp))
  have hChain (j : Fin n) :
      fderiv ℝ (fun y => (σ y).val) x (Pi.single j 1) =
        (mfderiv I' I' g (σ x)) ((mfderiv I I' f x) (Pi.single j 1)) := by
    have h := DFunLike.congr_fun hcomp (Pi.single j 1)
    rw [mfderiv_eq_fderiv] at h
    exact h
  simp only [hChain, f, g]
  rfl

/-- The chain rule for a real parametrization followed by a holomorphic
map is matrix multiplication on the complex tangent columns. -/
theorem fderiv_complexMap_realParameter_matrix
    {ι ν κ : Type*} [Fintype ι] [Fintype ν] [Fintype κ]
    [DecidableEq ι] [DecidableEq ν]
    {f : (ι → ℝ) → (ν → ℂ)} {g : (ν → ℂ) → (κ → ℂ)}
    {F : (ι → ℝ) →L[ℝ] (ν → ℂ)} {G : (ν → ℂ) →L[ℂ] (κ → ℂ)}
    {x : ι → ℝ} (hf : HasFDerivAt f F x) (hg : HasFDerivAt g G (f x)) :
    (Matrix.of fun (i : κ) (j : ι) =>
      fderiv ℝ (g ∘ f) x (Pi.single j 1) i) =
      (Matrix.of fun (i : κ) (k : ν) => G (Pi.single k 1) i) *
        (Matrix.of fun (k : ν) (j : ι) => F (Pi.single j 1) k) := by
  have h := (hg.restrictScalars ℝ).comp x hf
  rw [h.fderiv]
  ext i j
  let v := F (Pi.single j 1)
  have hv : (∑ k : ν, v k • (Pi.single k 1 : ν → ℂ)) = v := by
    funext k
    simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  change G v i = ∑ k : ν, G (Pi.single k 1) i * v k
  calc
    _ = G (∑ k : ν, v k • (Pi.single k 1 : ν → ℂ)) i :=
      congrArg (fun w => G w i) hv.symm
    _ = _ := by
      simp only [map_sum, Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
      apply Finset.sum_congr rfl
      intro k _
      exact mul_comm _ _

#print axioms manifoldCubeIntegration_complexCoordinateDet
#print axioms fderiv_complexMap_realParameter_matrix

end
end MumfordUpstream.CubicAnalyticJets
