import MumfordUpstream.CubicSphereBoxHolomorphicPole
import MumfordUpstream.CubicMovingSphereBoxPolePeriod

/-! A nonzero radial jet has nonzero ordinary Betti class on every
deleted ball in the actual corrected cubic charts. -/

namespace MumfordUpstream.CubicAnalyticJets

open CategoryTheory Complex HomologicalComplex MeasureTheory Metric Polynomial Set TopologicalSpace
open Mumford.Cubic Mumford.CubicPlaneConfiguration Mumford.CubicDivisorTransition
open MumfordUpstream.CubicFacetPoleResidues MumfordUpstream.CubicWeightedPoleChart
open MumfordUpstream.CubicCubeBettiDetection
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.Analysis.DifferentialForms.Manifold
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.DeRham.Comparison
open OAI.AlgebraicTopology.DeRham.Comparison.ManifoldCubeIntegration
open scoped ContDiff Manifold

noncomputable section
set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency false

attribute [local instance] ComplexCharts.complexManifold_isRealSmooth

private abbrev V := Fin 5 → ℂ

/-- Inverse of the ordering of the Newton variables in the parameter box. -/
def sphereBoxCoordinateToNewton (x : V) : NewtonVariable → ℂ
  | .t => x 0
  | .q => x 1
  | .p => x 2
  | .z => x 3
  | .r => x 4

@[simp] theorem sphereBoxCoordinateToNewton_fromNewton (x : NewtonVariable → ℂ) :
    sphereBoxCoordinateToNewton (x ∘ sphereBoxNewtonCoordinate) = x := by
  funext i
  cases i <;> rfl

theorem continuous_sphereBoxCoordinateToNewton : Continuous sphereBoxCoordinateToNewton := by
  apply continuous_pi
  intro i
  cases i <;> exact continuous_apply _

private theorem sphereBoxPolynomial_analyticAt (F : MvPolynomial NewtonVariable ℂ) (x : V) :
    AnalyticAt ℂ (fun v : V => MvPolynomial.eval (sphereBoxCoordinateToNewton v) F) x := by
  induction F using MvPolynomial.induction_on with
  | C c => simpa only [MvPolynomial.eval_C] using
      (analyticAt_const : AnalyticAt ℂ (fun _ : V => c) x)
  | add p q hp hq => simpa only [map_add, Pi.add_def] using hp.add hq
  | mul_X p i hp =>
    have hi : AnalyticAt ℂ (fun v : V => sphereBoxCoordinateToNewton v i) x := by
      cases i <;> exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) _).analyticAt x
    simpa only [map_mul, MvPolynomial.eval_X, Pi.mul_def] using hp.mul hi

/-- The actual deleted ball of a polynomial in Newton coordinates,
expressed by means of the explicit coordinate order of the box. -/
def sphereBoxDeletedBall (F : MvPolynomial NewtonVariable ℂ) (ε : ℝ) : Opens V :=
  ⟨{v | sphereBoxCoordinateToNewton v ∈ ball 0 ε ∧
    MvPolynomial.eval (sphereBoxCoordinateToNewton v) F ≠ 0}, by
    exact (isOpen_ball.preimage continuous_sphereBoxCoordinateToNewton).inter
      ((isOpen_ne (x := (0 : ℂ))).preimage <| continuous_iff_continuousAt.mpr
        (fun x => (sphereBoxPolynomial_analyticAt F x).continuousAt))⟩

def sphereBoxPoleFunction (F N : MvPolynomial NewtonVariable ℂ) (v : V) : ℂ :=
  MvPolynomial.eval (sphereBoxCoordinateToNewton v) N /
    (MvPolynomial.eval (sphereBoxCoordinateToNewton v) F)^2

theorem sphereBoxPoleFunction_smooth (F N : MvPolynomial NewtonVariable ℂ) (ε : ℝ) :
    ContDiffOn ℂ ∞ (sphereBoxPoleFunction F N) (sphereBoxDeletedBall F ε : Set V) := by
  intro x hx
  exact (((sphereBoxPolynomial_analyticAt N x).div
    ((sphereBoxPolynomial_analyticAt F x).pow 2) (pow_ne_zero _ hx.2)).contDiffAt).contDiffWithinAt

/-- The actual relative-chart pole cocycle before applying the
localization connecting map. -/
def sphereBoxDoublePoleSmoothCocycle (F N : MvPolynomial NewtonVariable ℂ) (ε : ℝ) :=
  scalarCoordinateSmoothCocycle (n := 5) (sphereBoxDeletedBall F ε)
    (sphereBoxPoleFunction F N) (sphereBoxPoleFunction_smooth F N ε)

/-- The ordinary singular Betti class of the chosen normalized pole. -/
def sphereBoxDoublePoleBettiClass (F N : MvPolynomial NewtonVariable ℂ) (ε : ℝ) :=
  (GlobalSmoothComparison.manifoldSmoothCohomologyIso V (sphereBoxDeletedBall F ε) 5).inv
    (SimplexIntegrationCochain.smoothSimplexIntegrationCohomologyMap V (sphereBoxDeletedBall F ε) 5
      (Representatives.cochainClass _ 5 (sphereBoxDoublePoleSmoothCocycle F N ε)))

private theorem boxRawOrdered_contDiff (κ : ℂ) (hκ : κ ≠ 0) {η ρ R : ℝ}
    (hη : 0 < η) (hρ : 0 < ρ) (hρR : ρ < R)
    (u : ℂ × ℂ × ℂ → ℂ) (hu : AnalyticOnNhd ℂ u (facetRootDomain R)) :
    ContDiff ℝ ∞ (fun x => sphereBoxRadialRaw κ hη hρ u x ∘ sphereBoxNewtonCoordinate) := by
  apply contDiff_pi.mpr
  intro i
  exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : NewtonVariable => ℂ)
    (sphereBoxNewtonCoordinate i)).contDiff.comp (sphereBoxRadialRaw_contDiff κ hκ hη hρ hρR u hu)

def sphereBoxCorrectedCube (F : MvPolynomial NewtonVariable ℂ) (ε : ℝ)
    (κ : ℂ) (hκ : κ ≠ 0) {η ρ R : ℝ}
    (hη : 0 < η) (hρ : 0 < ρ) (hρR : ρ < R)
    (u : ℂ × ℂ × ℂ → ℂ) (hu : AnalyticOnNhd ℂ u (facetRootDomain R))
    (hSafe : ∀ x, sphereBoxRadialRaw κ hη hρ u x ∈ ball 0 ε ∧
      MvPolynomial.eval (sphereBoxRadialRaw κ hη hρ u x) F ≠ 0) :
    SmoothManifoldCube V (sphereBoxDeletedBall F ε) 5 := by
  let f (x : Fin 5 → ℝ) : sphereBoxDeletedBall F ε :=
    ⟨sphereBoxRadialRaw κ hη hρ u x ∘ sphereBoxNewtonCoordinate, by
      change sphereBoxCoordinateToNewton (_ ∘ _) ∈ ball 0 ε ∧
        MvPolynomial.eval (sphereBoxCoordinateToNewton (_ ∘ _)) F ≠ 0
      simpa only [sphereBoxCoordinateToNewton_fromNewton] using hSafe x⟩
  refine ⟨f,?_⟩
  rw [← ContMDiff.subtypeVal_comp_iff]
  exact (boxRawOrdered_contDiff κ hκ hη hρ hρR u hu).contMDiff

theorem sphereBoxCorrectedCube_faces (F : MvPolynomial NewtonVariable ℂ) (ε : ℝ)
    (κ : ℂ) (hκ : κ ≠ 0) {η ρ R : ℝ}
    (hη : 0 < η) (hρ : 0 < ρ) (hρR : ρ < R)
    (u : ℂ × ℂ × ℂ → ℂ) (hu : AnalyticOnNhd ℂ u (facetRootDomain R))
    (hSafe : ∀ x, sphereBoxRadialRaw κ hη hρ u x ∈ ball 0 ε ∧
      MvPolynomial.eval (sphereBoxRadialRaw κ hη hρ u x) F ≠ 0) :
    let σ := sphereBoxCorrectedCube F ε κ hκ hη hρ hρR u hu hSafe
    ∀ i : Fin 5, manifoldCubeFace σ i 1 = manifoldCubeFace σ i 0 ∨
      (IsDegenerateManifoldCube (manifoldCubeFace σ i 1) ∧
       IsDegenerateManifoldCube (manifoldCubeFace σ i 0)) := by
  let σ := sphereBoxCorrectedCube F ε κ hκ hη hρ hρR u hu hSafe
  let K (p : (sphere (0 : ℂ) η : Set ℂ) × FacetSphereTube ρ) : V :=
    fun j => p.1.val^firstCompactFacetWeight (sphereBoxNewtonCoordinate j) *
      facetSphereWeightedCoordinates κ ρ u p.2 (sphereBoxNewtonCoordinate j)
  change ∀ i : Fin 5, manifoldCubeFace σ i 1 = manifoldCubeFace σ i 0 ∨
      (IsDegenerateManifoldCube (manifoldCubeFace σ i 1) ∧
       IsDegenerateManifoldCube (manifoldCubeFace σ i 0))
  intro i
  by_cases hi : i = 3
  · subst i
    right
    have hCaps (e : ℝ) (he : e = 0 ∨ e = 1) :
        IsDegenerateManifoldCube (manifoldCubeFace σ 3 e) := by
      refine ⟨3, fun x t => Subtype.ext ?_⟩
      exact congrArg K (sphereBoxParameters_faces_ignore_longitude hη hρ e he x t)
    exact ⟨hCaps 1 (Or.inr rfl), hCaps 0 (Or.inl rfl)⟩
  · left
    apply SmoothManifoldCube.ext
    funext x
    apply Subtype.ext
    exact congrArg K (sphereBoxParameters_faces_periodic hη hρ i hi x)

/-- The same computed integral is the integral of the actual native
holomorphic form on the actual box in the corrected open chart. -/
theorem sphereBoxCorrectedCube_integral (F N : MvPolynomial NewtonVariable ℂ) (ε : ℝ)
    (κ δ : ℂ) (φ ψ : ℂ[X]) (hκ : κ ≠ 0) {η ρ R : ℝ}
    (hη : 0 < η) (hρ : 0 < ρ) (hρR : ρ < R)
    (u : ℂ × ℂ × ℂ → ℂ) (hu : AnalyticOnNhd ℂ u (facetRootDomain R))
    (hE : ∀ x ∈ facetRootDomain R, (u x)^2 = x.2.2 - φ.eval x.1 - ψ.eval x.2.1 - δ)
    (hSafe : ∀ x, sphereBoxRadialRaw κ hη hρ u x ∈ ball 0 ε ∧
      MvPolynomial.eval (sphereBoxRadialRaw κ hη hρ u x) F ≠ 0) :
    manifoldCubeIntegration (sphereBoxCorrectedCube F ε κ hκ hη hρ hρR u hu hSafe)
      (sphereBoxDoublePoleSmoothCocycle F N ε).val =
      ∫ x in unitBox 5, sphereBoxDoublePoleCoefficient F N κ hη hρ u x := by
  let σ := sphereBoxCorrectedCube F ε κ hκ hη hρ hρR u hu hSafe
  let f (x : Fin 5 → ℝ) := sphereBoxRadialRaw κ hη hρ u x ∘ sphereBoxNewtonCoordinate
  let a := sphereBoxPoleFunction F N
  let d (x : Fin 5 → ℝ) := (Matrix.of (fun i j => fderiv ℝ f x (Pi.single j 1) i)).det
  let s := sphereBoxDoublePoleCoefficient F N κ hη hρ u
  have hc := sphereBoxPoleFunction_smooth F N ε
  have hForm := scalarCoordinateHolomorphicForm_eval (sphereBoxDeletedBall F ε) a hc
  have hI := manifoldCubeIntegration_complexCoordinateDet (sphereBoxDeletedBall F ε) σ
    (sphereBoxDoublePoleSmoothCocycle F N ε).val (fun x => a x.val) hForm
  change manifoldCubeIntegration σ (sphereBoxDoublePoleSmoothCocycle F N ε).val =
    ∫ x in unitBox 5, s x
  rw [hI]
  have hVol : (fun _ : Fin 5 => (0 : ℝ)) = 0 := rfl
  rw [hVol]
  change (∫ x in unitBox 5, a (f x) * d x) = _
  apply setIntegral_congr_fun (s := unitBox 5) measurableSet_Icc
  intro x hx
  have hf : ContDiff ℝ ∞ f := boxRawOrdered_contDiff κ hκ hη hρ hρR u hu
  have hAA : Continuous (a ∘ f) := by
    have hn := continuous_iff_continuousAt.mpr (fun x => (sphereBoxPolynomial_analyticAt N x).continuousAt)
    have hF := continuous_iff_continuousAt.mpr (fun x => (sphereBoxPolynomial_analyticAt F x).continuousAt)
    exact (hn.comp hf.continuous).div ((hF.comp hf.continuous).pow 2) (fun x => by
      change (MvPolynomial.eval (sphereBoxCoordinateToNewton (f x)) F)^2 ≠ 0
      rw [show sphereBoxCoordinateToNewton (f x) = sphereBoxRadialRaw κ hη hρ u x by simp [f]]
      exact pow_ne_zero _ (hSafe x).2)
  have hD : Continuous d := by
    apply (continuous_complexMatrixDet 5).comp
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    exact (continuous_apply i).comp ((hf.continuous_fderiv_apply (by simp)).comp
      (continuous_id.prodMk continuous_const))
  have hS : Continuous s := sphereBoxDoublePoleCoefficient_continuous F N κ hκ hη hρ hρR
    u hu (fun x => (hSafe x).2)
  let U (t : ℝ) := Function.update x 3 t
  have hU : Continuous U := by
    have hP : Continuous (fun t : ℝ => (x,t)) := continuous_const.prodMk continuous_id
    exact (continuous_update (3 : Fin 5)).comp hP
  let C := {t | a (f (U t)) * d (U t) = s (U t)}
  have hClosed : IsClosed C := isClosed_eq ((hAA.comp hU).mul (hD.comp hU)) (hS.comp hU)
  have hInside : Ioo (0 : ℝ) 1 ⊆ C := by
    intro t ht
    change a (f (U t)) * d (U t) = s (U t)
    have hUt : U t 3 ∈ Ioo (0 : ℝ) 1 := by simpa [U] using ht
    change (MvPolynomial.eval (sphereBoxCoordinateToNewton (f (U t))) N /
      (MvPolynomial.eval (sphereBoxCoordinateToNewton (f (U t))) F)^2) * d (U t) = s (U t)
    rw [show sphereBoxCoordinateToNewton (f (U t)) = sphereBoxRadialRaw κ hη hρ u (U t) by simp [f]]
    exact sphereBoxDoublePoleCoefficient_eq_det F N κ δ φ ψ hκ hη hρ hρR u hu hE (U t) hUt
  have hLat : x 3 ∈ closure (Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
    exact ⟨hx.1 3, hx.2 3⟩
  have hC := closure_minimal hInside hClosed hLat
  change a (f (U (x 3))) * d (U (x 3)) = s (U (x 3)) at hC
  simpa only [U, Function.update_eq_self] using hC

#print axioms sphereBoxCorrectedCube_integral

/-- A polynomial double pole with nonzero radial first derivative has
a nonzero ordinary singular class in every deleted ball at either
actual corrected singular point. -/
theorem movingFirstFacet_doublePole_betti_ne_zero
    (T : PlaneRows ℂ) (lam : ℂ)
    (h₀ : T.entries 0 2 ≠ 0) (h₁ : T.entries 1 2 ≠ 0)
    (hA : (coefficients T lam).a5Base ≠ 0)
    (hdet : sectionChartEvaluation T lam h₀ h₁ hA sectionFrameDeterminant ≠ 0)
    (hOpen : NewtonFaceFamily.fieldPoint (framedConfigurationPoint T lam h₀ h₁ hA hdet) ∈
      configurationNewtonFaces.principalOpen) (j : Fin 2) :
    ∃ D : Fin 4 → BranchPolynomial ℂ, D 3 = 0 ∧ (∀ i, (D i).IsHomogeneous 2) ∧
      let F := MvPolynomial.X NewtonVariable.z ^ 2 + MvPolynomial.rename branchToNewton
        (branchCorrection D (actualFramedBranchEquation T lam h₀ h₁ hA hdet j))
      ∀ ε : ℝ, 0 < ε → ∀ N : MvPolynomial NewtonVariable ℂ,
        N.coeff 0 = 0 → N.coeff (Finsupp.single .t 1) ≠ 0 →
          sphereBoxDoublePoleBettiClass F N ε ≠ 0 := by
  let H := configurationNewtonAtPoint T lam h₀ h₁ hA hdet
  have hc : H.certificate ≠ 0 :=
    (configurationNewtonFaces.fieldPoint_mem_principalOpen _).mp hOpen
  have hκ : H.cubic j ≠ 0 := (H.quarticFaceTests_of_certificate_ne_zero hc j).1
  obtain ⟨D,hD₀,hD,u,R,ρ,hρ,hρR,hu₀,hu,hRoot,hSmall⟩ :=
    movingFirstFacet_sphereBoxDoublePole_period T lam h₀ h₁ hA hdet hOpen j
  refine ⟨D,hD₀,hD,fun ε hε N hN hNonzero => ?_⟩
  let F := MvPolynomial.X NewtonVariable.z ^ 2 + MvPolynomial.rename branchToNewton
    (branchCorrection D (actualFramedBranchEquation T lam h₀ h₁ hA hdet j))
  obtain ⟨B,hB,hFamily⟩ := hSmall ε hε
  let η := B/2
  have hη : 0 < η := half_pos hB
  have hηB : η < B := half_lt_self hB
  obtain ⟨hSafe,hValue⟩ := hFamily η hη hηB
  let σ := sphereBoxCorrectedCube F ε (H.cubic j) hκ hη hρ hρR u hu hSafe
  have hFace := sphereBoxCorrectedCube_faces F ε (H.cubic j) hκ hη hρ hρR u hu hSafe
  have hI := sphereBoxCorrectedCube_integral F N ε (H.cubic j) (H.constant j)
    (H.quartic j .q) (H.quartic j .r) hκ hη hρ hρR u hu hRoot hSafe
  have hSpeed : boxCircleSpeed ≠ 0 := by
    unfold boxCircleSpeed
    exact mul_ne_zero (mul_ne_zero two_ne_zero
      (Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos))) Complex.I_ne_zero
  have hPeriod : manifoldCubeIntegration σ (sphereBoxDoublePoleSmoothCocycle F N ε).val ≠ 0 :=
    hI.trans_ne ((hValue N hN).trans_ne (mul_ne_zero
      (mul_ne_zero (by norm_num) (pow_ne_zero _ hSpeed))
      (div_ne_zero hNonzero (mul_ne_zero hκ (mul_ne_zero two_ne_zero hu₀)))))
  exact cubeIntegration_singularClass_ne_zero (n := 4) σ hFace _ hPeriod

#print axioms movingFirstFacet_doublePole_betti_ne_zero

end
end MumfordUpstream.CubicAnalyticJets
