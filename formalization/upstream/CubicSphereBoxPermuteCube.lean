import MumfordUpstream.CubicSphereBoxAxisCube

/-! Relabelling the ambient coordinates of a sphere cube changes its
top-form period by the sign of the relabelling. -/

namespace MumfordUpstream.CubicAnalyticJets

open MeasureTheory Metric Set TopologicalSpace
open Mumford.Cubic MumfordUpstream.CubicFacetPoleResidues MumfordUpstream.CubicCubeBettiDetection
open OAI.Analysis.DifferentialForms.Manifold
open OAI.AlgebraicTopology.DeRham.Comparison.ManifoldCubeIntegration
open OAI.AlgebraicTopology.DeRham.Comparison.StokesF.SingularCubeStokes
open scoped ContDiff Manifold

noncomputable section
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false

attribute [local instance] ComplexCharts.complexManifold_isRealSmooth

private abbrev E := Fin 5 → ℂ
private abbrev B := Fin 5 → ℝ

private def sphereBoxOrder : Fin 5 ≃ NewtonVariable where
  toFun := sphereBoxNewtonCoordinate
  invFun
    | .t => 0
    | .q => 1
    | .p => 2
    | .z => 3
    | .r => 4
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by cases i <;> rfl

private def sphereBoxPerm (π : Equiv.Perm NewtonVariable) : Equiv.Perm (Fin 5) :=
  (sphereBoxOrder.trans π).trans sphereBoxOrder.symm

private def sphereBoxPermMap (π : Equiv.Perm NewtonVariable) : E →L[ℝ] E :=
  ContinuousLinearMap.pi fun i =>
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℂ) (sphereBoxPerm π i)

private theorem sphereBoxPermMap_newton (π : Equiv.Perm NewtonVariable) (v : E) :
    sphereBoxCoordinateToNewton (sphereBoxPermMap π v) = sphereBoxCoordinateToNewton v ∘ π := by
  have h (y : E) : sphereBoxCoordinateToNewton y = y ∘ sphereBoxOrder.symm := by
    funext i
    cases i <;> rfl
  rw [h,h]
  funext i
  change v (sphereBoxOrder.symm (π (sphereBoxOrder (sphereBoxOrder.symm i)))) =
    v (sphereBoxOrder.symm (π i))
  rw [Equiv.apply_symm_apply]

private def sphereBoxPermutePoint (π : Equiv.Perm NewtonVariable)
    (F : MvPolynomial NewtonVariable ℂ) (ε : ℝ) (hε : 0 < ε)
    (x : sphereBoxDeletedBall (MvPolynomial.rename π F) ε) : sphereBoxDeletedBall F ε := by
  refine ⟨sphereBoxPermMap π x.val,?_⟩
  change sphereBoxCoordinateToNewton (sphereBoxPermMap π x.val) ∈ ball 0 ε ∧
    MvPolynomial.eval (sphereBoxCoordinateToNewton (sphereBoxPermMap π x.val)) F ≠ 0
  rw [sphereBoxPermMap_newton]
  refine ⟨?_,?_⟩
  · have hx : sphereBoxCoordinateToNewton x.val ∈ ball 0 ε := x.property.1
    rw [mem_ball_zero_iff, pi_norm_lt_iff hε] at hx ⊢
    intro i
    exact hx (π i)
  · simpa only [MvPolynomial.eval_rename] using x.property.2

private def sphereBoxPermuteCube (π : Equiv.Perm NewtonVariable)
    (F : MvPolynomial NewtonVariable ℂ) (ε : ℝ) (hε : 0 < ε)
    (σ : SmoothManifoldCube E (sphereBoxDeletedBall (MvPolynomial.rename π F) ε) 5) :
    SmoothManifoldCube E (sphereBoxDeletedBall F ε) 5 := by
  refine ⟨sphereBoxPermutePoint π F ε hε ∘ σ,?_⟩
  rw [← ContMDiff.subtypeVal_comp_iff]
  change ContMDiff _ _ _ ((sphereBoxPermMap π) ∘ (Subtype.val ∘ σ))
  exact (sphereBoxPermMap π).contDiff.contMDiff.comp (contMDiff_subtype_val.comp σ.smooth)

/-- A closed smooth cube detects the pole both before and after the
same permutation of the numerator and the denominator variables. -/
theorem sphereBox_betti_ne_zero_of_renamed_cube
    (π : Equiv.Perm NewtonVariable) (F N : MvPolynomial NewtonVariable ℂ)
    (ε : ℝ) (hε : 0 < ε)
    (σ : SmoothManifoldCube E (sphereBoxDeletedBall (MvPolynomial.rename π F) ε) 5)
    (hFaces : ∀ i : Fin 5, manifoldCubeFace σ i 1 = manifoldCubeFace σ i 0 ∨
      (IsDegenerateManifoldCube (manifoldCubeFace σ i 1) ∧
       IsDegenerateManifoldCube (manifoldCubeFace σ i 0)))
    (hI : manifoldCubeIntegration σ
      (sphereBoxDoublePoleSmoothCocycle (MvPolynomial.rename π F) (MvPolynomial.rename π N) ε).val ≠ 0) :
    sphereBoxDoublePoleBettiClass F N ε ≠ 0 := by
  let F' := MvPolynomial.rename π F
  let N' := MvPolynomial.rename π N
  let τ := sphereBoxPermuteCube π F ε hε σ
  let P := sphereBoxPermutePoint π F ε hε
  have hτ : ∀ i : Fin 5, manifoldCubeFace τ i 1 = manifoldCubeFace τ i 0 ∨
      (IsDegenerateManifoldCube (manifoldCubeFace τ i 1) ∧
       IsDegenerateManifoldCube (manifoldCubeFace τ i 0)) := by
    intro i
    rcases hFaces i with h|⟨h,h'⟩
    · left
      apply SmoothManifoldCube.ext
      funext x
      exact congrArg (fun c : SmoothManifoldCube E _ 4 => P (c x)) h
    · right
      obtain ⟨j,hj⟩ := h
      obtain ⟨k,hk⟩ := h'
      exact ⟨⟨j,fun x t => congrArg P (hj x t)⟩,⟨k,fun x t => congrArg P (hk x t)⟩⟩
  let a := sphereBoxPoleFunction F N
  let a' := sphereBoxPoleFunction F' N'
  have hForm := scalarCoordinateHolomorphicForm_eval (sphereBoxDeletedBall F ε) a
    (sphereBoxPoleFunction_smooth F N ε)
  have hForm' := scalarCoordinateHolomorphicForm_eval (sphereBoxDeletedBall F' ε) a'
    (sphereBoxPoleFunction_smooth F' N' ε)
  have he := manifoldCubeIntegration_complexCoordinateDet (sphereBoxDeletedBall F ε) τ
    (sphereBoxDoublePoleSmoothCocycle F N ε).val (fun x => a x.val) hForm
  have he' := manifoldCubeIntegration_complexCoordinateDet (sphereBoxDeletedBall F' ε) σ
    (sphereBoxDoublePoleSmoothCocycle F' N' ε).val (fun x => a' x.val) hForm'
  let f : B → E := Subtype.val ∘ σ
  let L := sphereBoxPermMap π
  let τf : B → E := L ∘ f
  let χ : ℂ := (Equiv.Perm.sign (sphereBoxPerm π) : ℤ)
  have hχ : χ ≠ 0 := by
    dsimp only [χ]
    exact_mod_cast (Units.ne_zero (Equiv.Perm.sign (sphereBoxPerm π)))
  have hf : ContDiff ℝ ∞ f := (contMDiff_subtype_val.comp σ.smooth).contDiff
  have hD (x : B) : fderiv ℝ τf x = L.comp (fderiv ℝ f x) :=
    (L.hasFDerivAt.comp x ((hf.differentiable (by simp) x).hasFDerivAt)).fderiv
  have hCoeff (v : E) : a (L v) = a' v := by
    dsimp only [a,a',L,F',N',sphereBoxPoleFunction]
    rw [sphereBoxPermMap_newton,MvPolynomial.eval_rename,MvPolynomial.eval_rename]
  have hProduct : manifoldCubeIntegration τ (sphereBoxDoublePoleSmoothCocycle F N ε).val =
      χ * manifoldCubeIntegration σ (sphereBoxDoublePoleSmoothCocycle F' N' ε).val := by
    rw [he,he',← MeasureTheory.integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Icc
    intro x _
    let A := Matrix.of fun i j => fderiv ℝ f x (Pi.single j 1) i
    change a (τf x) * (Matrix.of (fun i j => fderiv ℝ τf x (Pi.single j 1) i)).det =
      χ * (a' (f x) * A.det)
    rw [hD]
    change a (L (f x)) * (A.submatrix (sphereBoxPerm π) id).det = _
    rw [hCoeff,Matrix.det_permute]
    change a' (f x) * (χ*A.det) = χ * (a' (f x)*A.det)
    ring
  exact cubeIntegration_singularClass_ne_zero (n := 4) τ hτ _ (hProduct.trans_ne (mul_ne_zero hχ hI))

#print axioms sphereBox_betti_ne_zero_of_renamed_cube

end
end MumfordUpstream.CubicAnalyticJets
