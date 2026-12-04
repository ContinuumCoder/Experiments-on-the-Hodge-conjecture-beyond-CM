import MumfordUpstream.CubicSphereBoxScalarPeriod
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.LinearAlgebra.Matrix.Block

/-! The real angular parameter map of the five-box has a triangular
complex tangent matrix. The longitude radius varies with latitude. -/

namespace MumfordUpstream.CubicFacetPoleResidues

open Complex Matrix
open scoped ContDiff

noncomputable section

private def angularOrdinary (η ρ : ℝ) (q : ℝ → ℂ) : Fin 4 → ℝ → ℂ :=
  ![sphereBoxCircle η, q, sphereBoxCircle ρ, fun t => (Real.cos (Real.pi*t) : ℂ)]

/-- Ordered coordinates are radial parameter, first axis, equation,
sphere height, and second axis. -/
def axisSphereAngularCoordinates (η ρ : ℝ) (q : ℝ → ℂ) (x : Fin 5 → ℝ) : Fin 5 → ℂ :=
  Fin.snoc (fun i => angularOrdinary η ρ q i (x i.castSucc))
    ((ρ * Real.sin (Real.pi * x 3) : ℝ) * sphereBoxCircle 1 (x 4))

def sphereBoxAngularCoordinates (η ρ : ℝ) :=
  axisSphereAngularCoordinates η ρ (sphereBoxCircle ρ)

theorem axisSphereAngularCoordinates_contDiff (η ρ : ℝ) (q : ℝ → ℂ) (hq : ContDiff ℝ ∞ q) :
    ContDiff ℝ ∞ (axisSphereAngularCoordinates η ρ q) := by
  have h (i : Fin 5) : ContDiff ℝ ∞ (fun x : Fin 5 → ℝ => x i) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) i).contDiff
  have hAngle : ContDiff ℝ ∞ (fun x : Fin 5 → ℝ => Real.pi * x 3) :=
    contDiff_const.mul (h 3)
  apply contDiff_pi.mpr
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [axisSphereAngularCoordinates, Fin.snoc_last]
    exact (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (Real.contDiff_sin.comp hAngle))).mul
      ((sphereBoxCircle_contDiff 1).comp (h 4))
  · simp only [axisSphereAngularCoordinates, Fin.snoc_castSucc]
    fin_cases j
    · exact (sphereBoxCircle_contDiff η).comp (h 0)
    · exact hq.comp (h 1)
    · exact (sphereBoxCircle_contDiff ρ).comp (h 2)
    · exact Complex.ofRealCLM.contDiff.comp (Real.contDiff_cos.comp hAngle)

theorem sphereBoxAngularCoordinates_contDiff (η ρ : ℝ) :
    ContDiff ℝ ∞ (sphereBoxAngularCoordinates η ρ) :=
  axisSphereAngularCoordinates_contDiff η ρ _ (sphereBoxCircle_contDiff ρ)

private theorem complexCoordinate_fderiv_apply {n : ℕ} {f : (Fin n → ℝ) → (Fin n → ℂ)}
    {x : Fin n → ℝ} (h : DifferentiableAt ℝ f x) (i j : Fin n) :
    fderiv ℝ f x (Pi.single j 1) i = deriv (fun t => f (Function.update x j t) i) (x j) := by
  have hD : HasFDerivAt f (fderiv ℝ f x) (Function.update x j (x j)) := by
    rw [Function.update_eq_self]
    exact h.hasFDerivAt
  have hLine := hasDerivAt_update x j (x j)
  have hComp := hD.comp_hasDerivAt (x j) hLine
  let p := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℂ) i
  exact (p.hasFDerivAt.comp_hasDerivAt (x j) hComp).deriv.symm

private theorem angularHeight_hasDerivAt (t : ℝ) :
    HasDerivAt (fun a : ℝ => (Real.cos (Real.pi*a) : ℂ)) (latitudeSpeed t : ℂ) t := by
  have hC := (Real.hasDerivAt_cos (Real.pi*t)).scomp t ((hasDerivAt_id t).const_mul Real.pi)
  have hD : HasDerivAt (fun a => Real.cos (Real.pi*a)) (latitudeSpeed t) t := by
    convert hC using 1
    · rfl
    · simp [latitudeSpeed]
  exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hD

/-- The determinant of the actual real Fréchet derivative, taken on
its complex columns, includes the varying-radius longitude speed. -/
theorem axisSphereAngularCoordinates_det (η ρ : ℝ) (q : ℝ → ℂ) (hq : ContDiff ℝ ∞ q)
    (x : Fin 5 → ℝ) :
    (Matrix.of (fun i j => fderiv ℝ (axisSphereAngularCoordinates η ρ q) x (Pi.single j 1) i)).det =
        (boxCircleSpeed * sphereBoxCircle η (x 0)) *
        deriv q (x 1) *
        (boxCircleSpeed * sphereBoxCircle ρ (x 2)) *
        (latitudeSpeed (x 3) : ℂ) *
        (boxCircleSpeed * axisSphereAngularCoordinates η ρ q x 4) := by
  let g := axisSphereAngularCoordinates η ρ q
  let A : Matrix (Fin 5) (Fin 5) ℂ :=
    Matrix.of fun i j => fderiv ℝ g x (Pi.single j 1) i
  have hDiff := (axisSphereAngularCoordinates_contDiff η ρ q hq).differentiable (by simp) x
  have hA (i j : Fin 5) : A i j =
      deriv (fun t => g (Function.update x j t) i) (x j) :=
    complexCoordinate_fderiv_apply hDiff i j
  have hTri : A.IsLowerTriangular := by
    intro i j hi
    rw [hA]
    revert hi
    refine Fin.lastCases ?_ (fun k hk => ?_) i
    · intro ht
      exact False.elim ((not_lt_of_ge (Fin.le_last j)) ht)
    · have he : k.castSucc ≠ j := ne_of_lt hk
      simp [g, axisSphereAngularCoordinates, Function.update_of_ne he]
  have hOrd (i : Fin 4) :
      A i.castSucc i.castSucc = deriv (angularOrdinary η ρ q i) (x i.castSucc) := by
    rw [hA]
    simp only [g, axisSphereAngularCoordinates, Fin.snoc_castSucc, Function.update_self]
  have hEnd : A 4 4 = boxCircleSpeed * g x 4 := by
    rw [hA]
    change deriv (fun t : ℝ =>
      g (Function.update x (Fin.last 4) t) (Fin.last 4))
      (x (Fin.last 4)) = boxCircleSpeed * g x (Fin.last 4)
    simp only [g, axisSphereAngularCoordinates, Fin.snoc_last,
      Function.update_of_ne (show (3 : Fin 5) ≠ Fin.last 4 by decide)]
    change deriv (fun t : ℝ => (↑(ρ * Real.sin (Real.pi * x 3)) : ℂ) *
      sphereBoxCircle 1 (Function.update x 4 t 4)) (x 4) = _
    simp only [Function.update_self]
    rw [((sphereBoxCircle_hasDerivAt 1 (x 4)).const_mul
      (↑(ρ * Real.sin (Real.pi * x 3)) : ℂ)).deriv]
    ring
  change A.det = _
  rw [Matrix.det_of_isLowerTriangular A hTri]
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]
  change A 0 0 * (A 1 1 * (A 2 2 * (A 3 3 * A 4 4))) = _
  have h0 := hOrd 0
  have h1 := hOrd 1
  have h2 := hOrd 2
  have h3 := hOrd 3
  change A 0 0 = deriv (sphereBoxCircle η) (x 0) at h0
  change A 1 1 = deriv q (x 1) at h1
  change A 2 2 = deriv (sphereBoxCircle ρ) (x 2) at h2
  change A 3 3 = deriv (fun t : ℝ => (Real.cos (Real.pi*t) : ℂ)) (x 3) at h3
  rw [(sphereBoxCircle_hasDerivAt η (x 0)).deriv] at h0
  rw [(sphereBoxCircle_hasDerivAt ρ (x 2)).deriv] at h2
  rw [(angularHeight_hasDerivAt (x 3)).deriv] at h3
  rw [h0,h1,h2,h3,hEnd]
  ring

theorem sphereBoxAngularCoordinates_det (η ρ : ℝ) (x : Fin 5 → ℝ) :
    (Matrix.of (fun i j => fderiv ℝ (sphereBoxAngularCoordinates η ρ) x (Pi.single j 1) i)).det =
        (boxCircleSpeed * sphereBoxCircle η (x 0)) *
        (boxCircleSpeed * sphereBoxCircle ρ (x 1)) *
        (boxCircleSpeed * sphereBoxCircle ρ (x 2)) *
        (latitudeSpeed (x 3) : ℂ) *
        (boxCircleSpeed * sphereBoxAngularCoordinates η ρ x 4) := by
  rw [sphereBoxAngularCoordinates, axisSphereAngularCoordinates_det η ρ _ (sphereBoxCircle_contDiff ρ),
    (sphereBoxCircle_hasDerivAt ρ (x 1)).deriv]

#print axioms sphereBoxAngularCoordinates_det

end
end MumfordUpstream.CubicFacetPoleResidues
