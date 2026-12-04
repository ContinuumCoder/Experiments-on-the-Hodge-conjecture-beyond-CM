import OAI.AlgebraicTopology.DeRham.Comparison.Euclidean
import OAI.AlgebraicTopology.Cohomology.Singular.GlobalSmoothComparison
import OAI.AlgebraicTopology.Cohomology.Singular.Representatives

/-! A smooth cube with cancelling or degenerate faces can test the
actual singular de Rham comparison of a local holomorphic pole. -/

namespace MumfordUpstream.CubicCubeBettiDetection

open CategoryTheory HomologicalComplex TopologicalSpace
open OAI.Analysis.DifferentialForms.Manifold
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.DeRham.Comparison
open OAI.AlgebraicTopology.DeRham.Comparison.ManifoldCubeIntegration
open scoped Manifold ContDiff

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

private abbrev smoothComplex (W : Opens E) := ManifoldDeRham.manifoldDeRhamComplex E W

/-- Boundary faces may pair by equality or may both be geometrically
degenerate. Either case gives zero on the exterior derivative by Stokes. -/
theorem cubeIntegration_d_eq_zero {W : Opens E} {n : ℕ}
    (σ : SmoothManifoldCube E W (n+1))
    (hFace : ∀ i : Fin (n+1), manifoldCubeFace σ i 1 = manifoldCubeFace σ i 0 ∨
      (IsDegenerateManifoldCube (manifoldCubeFace σ i 1) ∧
       IsDegenerateManifoldCube (manifoldCubeFace σ i 0)))
    (form : Algebra.SmoothManifoldForm E W n) :
    manifoldCubeIntegration σ (Algebra.SmoothManifoldForm.d form) = 0 := by
  rw [manifoldCubeStokes]
  apply Finset.sum_eq_zero
  intro i _
  rcases hFace i with h | ⟨h₁,h₀⟩
  · rw [h, sub_self, smul_zero]
  · rw [manifoldCubeIntegration_eq_zero_of_isDegenerate _ h₁,
      manifoldCubeIntegration_eq_zero_of_isDegenerate _ h₀, sub_self, smul_zero]

/-- The actual smooth singular comparison detects every cocycle with
a nonzero integral on a cube whose boundary cancels. No comparison
between cubical and simplicial chains is needed for this test. -/
theorem cubeIntegration_singularClass_ne_zero {W : Opens E} {n : ℕ}
    (σ : SmoothManifoldCube E W (n+1))
    (hFace : ∀ i : Fin (n+1), manifoldCubeFace σ i 1 = manifoldCubeFace σ i 0 ∨
      (IsDegenerateManifoldCube (manifoldCubeFace σ i 1) ∧
       IsDegenerateManifoldCube (manifoldCubeFace σ i 0)))
    (form : Representatives.cochainCocycles (smoothComplex W) (n+1))
    (hForm : manifoldCubeIntegration σ form.val ≠ 0) :
    (GlobalSmoothComparison.manifoldSmoothCohomologyIso E W (n+1)).inv
      (SimplexIntegrationCochain.smoothSimplexIntegrationCohomologyMap E W (n+1)
        (Representatives.cochainClass (smoothComplex W) (n+1) form)) ≠ 0 := by
  let I := SimplexIntegrationCochain.smoothSimplexIntegrationCochainMap E W
  let J := (GlobalSmoothComparison.manifoldSmoothCohomologyIso E W (n+1)).inv
  let e := Representatives.cochainClass (smoothComplex W) (n+1)
  haveI : QuasiIso I := Euclidean.smoothSimplexIntegrationCochainMap_quasiIso_euclideanOpen E W
  haveI : IsIso (homologyMap I (n+1)) := by
    change IsIso (isoOfQuasiIsoAt I (n+1)).hom
    infer_instance
  have hI : Function.Injective (homologyMap I (n+1)) :=
    (ModuleCat.mono_iff_injective _).mp inferInstance
  have hJ : Function.Injective J := (ModuleCat.mono_iff_injective _).mp inferInstance
  intro hh
  change J (homologyMap I (n+1) (e form)) = 0 at hh
  have hzero : e form = e 0 := by
    rw [map_zero]
    apply hI
    rw [map_zero]
    apply hJ
    rw [map_zero]
    exact hh
  obtain ⟨primitive,hPrimitive⟩ :=
    (Representatives.cochainClass_eq_iff_exists_succ (smoothComplex W) n form 0).mp hzero
  have hExact : form.val = Algebra.SmoothManifoldForm.d primitive := by
    rw [← ManifoldDeRham.manifoldDeRhamComplex_d_apply]
    simpa only [sub_zero, ZeroMemClass.coe_zero] using hPrimitive.symm
  apply hForm
  rw [hExact]
  exact cubeIntegration_d_eq_zero σ hFace primitive

#print axioms cubeIntegration_singularClass_ne_zero

end
end MumfordUpstream.CubicCubeBettiDetection
