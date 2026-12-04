import MumfordUpstream.CubicSphereBoxHolomorphicDetection

/-! The compact sphere over the equation circle, with its first axis
parameter allowed to follow a smooth contour in the axis double cover. -/

namespace MumfordUpstream.CubicFacetPoleResidues

open Complex MeasureTheory Metric Polynomial Set Topology
open Mumford.Cubic MumfordUpstream.CubicWeightedPoleChart
open MumfordUpstream.CubicAnalyticJets
open OAI.Analysis.DifferentialForms.Manifold
open OAI.AlgebraicTopology.DeRham.Comparison.StokesF.SingularCubeStokes
open OAI.AlgebraicTopology.DeRham.Comparison.ManifoldCubeIntegration
open scoped ContDiff Manifold

noncomputable section
set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency false

attribute [local instance] ComplexCharts.complexManifold_isRealSmooth

private abbrev Box := Fin 5 → ℝ

/-- The four coordinates on the compact facet. At the sphere poles the
formula is smooth, with no division by the transverse axis. -/
def axisSpherePoint (κ : ℂ) (ρ : ℝ) (q : ℝ → ℂ) (u : ℝ → ℂ × ℂ → ℂ)
    (t : ℝ) (v : ℂ) (w : ℂ × ℝ) : NewtonVariable → ℂ :=
  let r := (ρ : ℂ) * w.1
  let s := u t (r,v)
  firstFacetCoordinates ((w.2 : ℂ)*s) (star w.1*s^2/(κ*q t*(ρ : ℂ))) (q t) r

private theorem axisSphere_facetSphere (w : ℂ × ℝ) (hw : w ∈ facetSphere) :
    (w.2 : ℂ)^2 + star w.1 * w.1 = 1 := by
  change ‖w.1‖^2 + w.2^2 = 1 at hw
  change (w.2 : ℂ)^2 + (starRingEnd ℂ) w.1 * w.1 = 1
  rw [Complex.conj_mul']
  exact_mod_cast (add_comm (w.2^2) (‖w.1‖^2)).trans hw

theorem axisSpherePoint_equation (κ δ : ℂ) (ρ : ℝ) (φ ψ : ℂ[X])
    (q : ℝ → ℂ) (u : ℝ → ℂ × ℂ → ℂ) (t : ℝ) (v : ℂ) (w : ℂ × ℝ)
    (hκ : κ ≠ 0) (hρ : 0 < ρ) (hq : q t ≠ 0) (hw : w ∈ facetSphere)
    (hU : (u t ((ρ : ℂ)*w.1,v))^2 = v - φ.eval (q t) - ψ.eval ((ρ : ℂ)*w.1) - δ) :
    let y := axisSpherePoint κ ρ q u t v w
    facetEquation κ δ φ ψ (y .z) (y .p) (y .q) (y .r) = v := by
  let s := u t ((ρ : ℂ)*w.1,v)
  let r : ℂ := ρ
  have hS := axisSphere_facetSphere w hw
  have he : κ * q t * r ≠ 0 :=
    mul_ne_zero (mul_ne_zero hκ hq) (Complex.ofReal_ne_zero.mpr hρ.ne')
  change (((w.2 : ℂ)*s)^2 + κ * (star w.1*s^2/(κ*q t*r)) * q t * (r*w.1)) +
    φ.eval (q t) + ψ.eval (r*w.1) + δ = v
  have hM : κ * (star w.1*s^2/(κ*q t*r)) * q t * (r*w.1) = (star w.1*w.1)*s^2 := by
    calc
      _ = (star w.1*s^2/(κ*q t*r))*(κ*q t*r)*w.1 := by ring
      _ = _ := by rw [div_mul_cancel₀ _ he]; ring
  change s^2 = _ at hU
  rw [hM,mul_pow,← add_mul,hS,one_mul,hU]
  ring

theorem axisSphere_transverse_mem {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ < R)
    {v : ℂ} (hv : v ∈ sphere 0 ρ) {w : ℂ × ℝ} (hw : w ∈ facetSphere) :
    ((ρ : ℂ)*w.1,v) ∈ ball 0 R ×ˢ ball 0 R := by
  have hB : ‖w.1‖ ≤ 1 := by
    change ‖w.1‖^2 + w.2^2 = 1 at hw
    nlinarith [norm_nonneg w.1,sq_nonneg w.2]
  have hr : ‖(ρ : ℂ)*w.1‖ ≤ ρ := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hρ]
    exact mul_le_of_le_one_right hρ.le hB
  exact ⟨mem_ball_zero_iff.mpr (hr.trans_lt hρR),
    mem_ball_zero_iff.mpr ((mem_sphere_zero_iff_norm.mp hv).trans_lt hρR)⟩

/-- Weighted radial scaling of the sphere over a smooth axis contour. -/
def axisSphereRaw (κ : ℂ) (η ρ : ℝ) (q : ℝ → ℂ) (u : ℝ → ℂ × ℂ → ℂ)
    (x : Box) (i : NewtonVariable) : ℂ :=
  sphereBoxCircle η (x 0)^firstCompactFacetWeight i *
    axisSpherePoint κ ρ q u (x 1) (sphereBoxCircle ρ (x 2)) (sphereBoxPole (x 3) (x 4)) i

theorem axisSphereRaw_contDiff (κ : ℂ) (hκ : κ ≠ 0) {η ρ R : ℝ}
    (hρ : 0 < ρ) (hρR : ρ < R) (q : ℝ → ℂ) (u : ℝ → ℂ × ℂ → ℂ)
    (hQ : ContDiff ℝ ∞ q) (hq : ∀ t, q t ≠ 0)
    (hU : ∀ t p, p ∈ ball 0 R ×ˢ ball 0 R →
      ContDiffAt ℝ ∞ (fun x : ℝ × (ℂ × ℂ) => u x.1 x.2) (t,p)) :
    ContDiff ℝ ∞ (axisSphereRaw κ η ρ q u) := by
  let Q (x : Box) := q (x 1)
  let V (x : Box) := sphereBoxCircle ρ (x 2)
  let W (x : Box) := (sphereBoxPole (x 3) (x 4)).1
  let S (x : Box) : ℂ := (sphereBoxPole (x 3) (x 4)).2
  let Y (x : Box) : ℝ × (ℂ × ℂ) := (x 1,(ρ : ℂ)*W x,V x)
  have hProj (i : Fin 5) : ContDiff ℝ ∞ (fun x : Box => x i) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) i).contDiff
  have hq' : ContDiff ℝ ∞ Q := hQ.comp (hProj 1)
  have hV : ContDiff ℝ ∞ V := (sphereBoxCircle_contDiff ρ).comp (hProj 2)
  have hAngle : ContDiff ℝ ∞ (fun x : Box => Real.pi * x 3) := contDiff_const.mul (hProj 3)
  have hW : ContDiff ℝ ∞ W :=
    (Complex.ofRealCLM.contDiff.comp (Real.contDiff_sin.comp hAngle)).mul
      ((sphereBoxCircle_contDiff 1).comp (hProj 4))
  have hS : ContDiff ℝ ∞ S := Complex.ofRealCLM.contDiff.comp (Real.contDiff_cos.comp hAngle)
  have hY : ContDiff ℝ ∞ Y := (hProj 1).prodMk ((contDiff_const.mul hW).prodMk hV)
  let U (x : Box) := u (Y x).1 (Y x).2
  have hUs : ContDiff ℝ ∞ U := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    have hDom : (Y x).2 ∈ ball 0 R ×ˢ ball 0 R :=
      axisSphere_transverse_mem hρ hρR (circleMap_mem_sphere 0 hρ.le _)
        (sphereBoxPole_mem_facetSphere _ _)
    exact (hU (Y x).1 (Y x).2 hDom).comp x hY.contDiffAt
  have hStar : ContDiff ℝ ∞ (fun x : Box => star (W x)) :=
    Complex.conjCLE.toContinuousLinearMap.contDiff.comp hW
  have hDen : ContDiff ℝ ∞ (fun x : Box => κ * Q x * (ρ : ℂ)) :=
    (contDiff_const.mul hq').mul contDiff_const
  have hP : ContDiff ℝ ∞ (fun x : Box => star (W x) * (U x)^2 / (κ * Q x * (ρ : ℂ))) := by
    simp only [div_eq_mul_inv]
    exact (hStar.mul (hUs.pow 2)).mul (hDen.inv
      (fun x => mul_ne_zero (mul_ne_zero hκ (hq (x 1))) (Complex.ofReal_ne_zero.mpr hρ.ne')))
  have hA : ContDiff ℝ ∞ (fun x : Box => sphereBoxCircle η (x 0)) :=
    (sphereBoxCircle_contDiff η).comp (hProj 0)
  apply contDiff_pi.mpr
  intro i
  have hi := hA.pow (firstCompactFacetWeight i)
  cases i
  · exact hi.mul (hS.mul hUs)
  · exact hi.mul contDiff_const
  · exact hi.mul hP
  · exact hi.mul hq'
  · exact hi.mul (contDiff_const.mul hW)

theorem axisSphereRaw_faces (κ : ℂ) (η ρ : ℝ) (q : ℝ → ℂ) (u : ℝ → ℂ × ℂ → ℂ)
    (hq : q 1 = q 0) (hu : u 1 = u 0) (i : Fin 5) (hi : i ≠ 3) (x : Fin 4 → ℝ) :
    axisSphereRaw κ η ρ q u (faceInclusion i 1 x) =
      axisSphereRaw κ η ρ q u (faceInclusion i 0 x) := by
  have same {i j : Fin 5} (hij : j ≠ i) (a b : ℝ) :
      faceInclusion i a x j = faceInclusion i b x j := by
    induction j using Fin.succAboveCases i with
    | x => exact False.elim (hij rfl)
    | p k => simp [faceInclusion]
  have atIndex (i : Fin 5) (a : ℝ) : faceInclusion i a x i = a := by simp [faceInclusion]
  have circ (j : Fin 5) (d : ℝ) :
      sphereBoxCircle d (faceInclusion i 1 x j) = sphereBoxCircle d (faceInclusion i 0 x j) := by
    by_cases h : j = i
    · subst j
      rw [atIndex,atIndex]
      exact (sphereBoxCircle_zero_eq_one d).symm
    · rw [same h 1 0]
  have hPole : sphereBoxPole (faceInclusion i 1 x 3) (faceInclusion i 1 x 4) =
      sphereBoxPole (faceInclusion i 0 x 3) (faceInclusion i 0 x 4) := by
    rw [same hi.symm 1 0]
    by_cases h : i = 4
    · subst i
      rw [atIndex,atIndex]
      exact (sphereBoxPole_longitude_zero_eq_one _).symm
    · rw [same (Ne.symm h) 1 0]
  funext j
  unfold axisSphereRaw
  rw [circ 0 η,circ 2 ρ,hPole]
  by_cases h : i = 1
  · subst i
    rw [atIndex,atIndex]
    simp only [axisSpherePoint,hq,hu]
  · rw [same (Ne.symm h) 1 0]

theorem axisSphereRaw_caps (κ : ℂ) (η ρ : ℝ) (q : ℝ → ℂ) (u : ℝ → ℂ × ℂ → ℂ)
    (e : ℝ) (he : e = 0 ∨ e = 1) (x : Fin 4 → ℝ) (v : ℝ) :
    axisSphereRaw κ η ρ q u (faceInclusion 3 e (Function.update x 3 v)) =
      axisSphereRaw κ η ρ q u (faceInclusion 3 e x) := by
  have h (j : Fin 3) :
      faceInclusion (3 : Fin 5) e (Function.update x 3 v) (Fin.castLE (by decide) j) =
        faceInclusion (3 : Fin 5) e x (Fin.castLE (by decide) j) := by
    fin_cases j
    · exact Function.update_of_ne (by decide : (0 : Fin 4) ≠ 3) v x
    · exact Function.update_of_ne (by decide : (1 : Fin 4) ≠ 3) v x
    · exact Function.update_of_ne (by decide : (2 : Fin 4) ≠ 3) v x
  have h3 (y : Fin 4 → ℝ) : faceInclusion (3 : Fin 5) e y 3 = e := by simp [faceInclusion]
  have hp : sphereBoxPole (faceInclusion (3 : Fin 5) e (Function.update x 3 v) 3)
      (faceInclusion (3 : Fin 5) e (Function.update x 3 v) 4) =
      sphereBoxPole (faceInclusion (3 : Fin 5) e x 3) (faceInclusion (3 : Fin 5) e x 4) := by
    rw [h3,h3]
    rcases he with rfl | rfl
    · rw [(sphereBoxPole_on_caps _).1,(sphereBoxPole_on_caps _).1]
    · rw [(sphereBoxPole_on_caps _).2,(sphereBoxPole_on_caps _).2]
  funext i
  unfold axisSphereRaw
  rw [show faceInclusion (3 : Fin 5) e (Function.update x 3 v) 0 = faceInclusion 3 e x 0 from h 0,
    show faceInclusion (3 : Fin 5) e (Function.update x 3 v) 1 = faceInclusion 3 e x 1 from h 1,
    show faceInclusion (3 : Fin 5) e (Function.update x 3 v) 2 = faceInclusion 3 e x 2 from h 2,hp]

/-- The actual smooth cube in the deleted ball. -/
def axisSphereCube (F : MvPolynomial NewtonVariable ℂ) (ε : ℝ)
    (κ : ℂ) {η ρ : ℝ} (q : ℝ → ℂ) (u : ℝ → ℂ × ℂ → ℂ)
    (hsmooth : ContDiff ℝ ∞ (axisSphereRaw κ η ρ q u))
    (hSafe : ∀ x, axisSphereRaw κ η ρ q u x ∈ ball 0 ε ∧
      MvPolynomial.eval (axisSphereRaw κ η ρ q u x) F ≠ 0) :
    SmoothManifoldCube (Fin 5 → ℂ) (sphereBoxDeletedBall F ε) 5 := by
  let f (x : Box) : sphereBoxDeletedBall F ε :=
    ⟨axisSphereRaw κ η ρ q u x ∘ sphereBoxNewtonCoordinate, by
      change sphereBoxCoordinateToNewton (_ ∘ _) ∈ ball 0 ε ∧
        MvPolynomial.eval (sphereBoxCoordinateToNewton (_ ∘ _)) F ≠ 0
      simpa only [sphereBoxCoordinateToNewton_fromNewton] using hSafe x⟩
  refine ⟨f,?_⟩
  rw [← ContMDiff.subtypeVal_comp_iff]
  apply ContDiff.contMDiff
  apply contDiff_pi.mpr
  intro i
  exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : NewtonVariable => ℂ)
    (sphereBoxNewtonCoordinate i)).contDiff.comp hsmooth

theorem axisSphereCube_faces (F : MvPolynomial NewtonVariable ℂ) (ε : ℝ)
    (κ : ℂ) {η ρ : ℝ} (q : ℝ → ℂ) (u : ℝ → ℂ × ℂ → ℂ)
    (hq : q 1 = q 0) (hu : u 1 = u 0)
    (hsmooth : ContDiff ℝ ∞ (axisSphereRaw κ η ρ q u))
    (hSafe : ∀ x, axisSphereRaw κ η ρ q u x ∈ ball 0 ε ∧
      MvPolynomial.eval (axisSphereRaw κ η ρ q u x) F ≠ 0) :
    let σ := axisSphereCube F ε κ q u hsmooth hSafe
    ∀ i : Fin 5, manifoldCubeFace σ i 1 = manifoldCubeFace σ i 0 ∨
      (IsDegenerateManifoldCube (manifoldCubeFace σ i 1) ∧
       IsDegenerateManifoldCube (manifoldCubeFace σ i 0)) := by
  let σ := axisSphereCube F ε κ q u hsmooth hSafe
  change ∀ i : Fin 5, manifoldCubeFace σ i 1 = manifoldCubeFace σ i 0 ∨
    (IsDegenerateManifoldCube (manifoldCubeFace σ i 1) ∧
     IsDegenerateManifoldCube (manifoldCubeFace σ i 0))
  intro i
  by_cases hi : i = 3
  · subst i
    right
    have caps (e : ℝ) (he : e = 0 ∨ e = 1) :
        IsDegenerateManifoldCube (manifoldCubeFace σ 3 e) := by
      refine ⟨3, fun x t => Subtype.ext ?_⟩
      exact congrArg (fun f => f ∘ sphereBoxNewtonCoordinate) (axisSphereRaw_caps κ η ρ q u e he x t)
    exact ⟨caps 1 (Or.inr rfl),caps 0 (Or.inl rfl)⟩
  · left
    apply SmoothManifoldCube.ext
    funext x
    apply Subtype.ext
    exact congrArg (fun f => f ∘ sphereBoxNewtonCoordinate) (axisSphereRaw_faces κ η ρ q u hq hu i hi x)

/-- Integration on the actual cube uses the complex determinant of the
real angular differential on the normalized polynomial chart. -/
theorem axisSphereCube_integral (F N : MvPolynomial NewtonVariable ℂ) (ε : ℝ)
    (κ : ℂ) {η ρ : ℝ} (q : ℝ → ℂ) (u : ℝ → ℂ × ℂ → ℂ)
    (hsmooth : ContDiff ℝ ∞ (axisSphereRaw κ η ρ q u))
    (hSafe : ∀ x, axisSphereRaw κ η ρ q u x ∈ ball 0 ε ∧
      MvPolynomial.eval (axisSphereRaw κ η ρ q u x) F ≠ 0) :
    let f (x : Box) := axisSphereRaw κ η ρ q u x ∘ sphereBoxNewtonCoordinate
    manifoldCubeIntegration (axisSphereCube F ε κ q u hsmooth hSafe)
      (sphereBoxDoublePoleSmoothCocycle F N ε).val =
      ∫ x in unitBox 5, sphereBoxPoleFunction F N (f x) *
        (Matrix.of (fun i j => fderiv ℝ f x (Pi.single j 1) i)).det := by
  let σ := axisSphereCube F ε κ q u hsmooth hSafe
  let a := sphereBoxPoleFunction F N
  have hForm := scalarCoordinateHolomorphicForm_eval (sphereBoxDeletedBall F ε) a
    (sphereBoxPoleFunction_smooth F N ε)
  exact manifoldCubeIntegration_complexCoordinateDet (sphereBoxDeletedBall F ε) σ
    (sphereBoxDoublePoleSmoothCocycle F N ε).val (fun x => a x.val) hForm

#print axioms axisSphereRaw_contDiff
#print axioms axisSphereRaw_faces
#print axioms axisSphereRaw_caps
#print axioms axisSphereCube_faces
#print axioms axisSphereCube_integral

end
end MumfordUpstream.CubicFacetPoleResidues
