import MumfordUpstream.CubicUnframedSphereTube
import OAI.AlgebraicTopology.DeRham.Comparison.ManifoldCubeIntegration

/-! Parameters for a smooth five-dimensional tube. Three angular
coordinates are periodic, and the latitude faces are independent
of the remaining longitude coordinate. -/

namespace MumfordUpstream.CubicFacetPoleResidues

open Complex Metric Set
open OAI.AlgebraicTopology.DeRham.Comparison.StokesF.SingularCubeStokes
open scoped ContDiff

noncomputable section

/-- One traverse of the circle on the unit interval. -/
def sphereBoxCircle (ρ t : ℝ) : ℂ := circleMap 0 ρ (2 * Real.pi * t)

theorem sphereBoxCircle_zero_eq_one (ρ : ℝ) : sphereBoxCircle ρ 0 = sphereBoxCircle ρ 1 := by
  rw [sphereBoxCircle, sphereBoxCircle, circleMap_zero, circleMap_zero]
  simp [Complex.exp_two_pi_mul_I]

theorem sphereBoxCircle_contDiff (ρ : ℝ) : ContDiff ℝ ∞ (sphereBoxCircle ρ) := by
  have hEq : sphereBoxCircle ρ = fun t : ℝ => (ρ : ℂ) * Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I) :=
    funext fun t => circleMap_zero _ _
  rw [hEq]
  have h : ContDiff ℝ ∞ (fun t : ℝ => ((2 * Real.pi * t : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)
  exact contDiff_const.mul ((Complex.contDiff_exp (𝕜 := ℝ)).comp (h.mul contDiff_const))

/-- Polar coordinates on the unit sphere, with both angular parameters
normalized to the unit interval. The formula extends smoothly to all
real parameters and lands on the sphere everywhere. -/
def sphereBoxPole (a b : ℝ) : ℂ × ℝ :=
  ((Real.sin (Real.pi*a) : ℂ) * sphereBoxCircle 1 b, Real.cos (Real.pi*a))

theorem sphereBoxPole_mem_facetSphere (a b : ℝ) : sphereBoxPole a b ∈ facetSphere := by
  change ‖(Real.sin (Real.pi*a) : ℂ) * sphereBoxCircle 1 b‖^2 + (Real.cos (Real.pi*a))^2 = 1
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, sphereBoxCircle, norm_circleMap_zero,
    abs_one, mul_one, sq_abs]
  exact Real.sin_sq_add_cos_sq _

theorem sphereBoxPole_on_caps (b : ℝ) :
    sphereBoxPole 0 b = (0,1) ∧ sphereBoxPole 1 b = (0,-1) := by
  simp [sphereBoxPole]

theorem sphereBoxPole_longitude_zero_eq_one (a : ℝ) :
    sphereBoxPole a 0 = sphereBoxPole a 1 := by
  rw [sphereBoxPole, sphereBoxPole, sphereBoxCircle_zero_eq_one]

/-- The radial angle comes first, followed by the two facet angles,
the sphere's latitude, and its longitude. -/
def sphereBoxParameters {η ρ : ℝ} (hη : 0 < η) (hρ : 0 < ρ) (x : Fin 5 → ℝ) :
    (sphere (0 : ℂ) η : Set ℂ) × FacetSphereTube ρ :=
  (⟨sphereBoxCircle η (x 0), circleMap_mem_sphere 0 hη.le _⟩,
    ⟨sphereBoxCircle ρ (x 1), circleMap_mem_sphere 0 hρ.le _⟩,
    ⟨sphereBoxCircle ρ (x 2), circleMap_mem_sphere 0 hρ.le _⟩,
    ⟨sphereBoxPole (x 3) (x 4), sphereBoxPole_mem_facetSphere _ _⟩)

private theorem sphereBoxParameters_eq {η ρ : ℝ} (hη : 0 < η) (hρ : 0 < ρ) (x y : Fin 5 → ℝ)
    (h0 : sphereBoxCircle η (x 0) = sphereBoxCircle η (y 0))
    (h1 : sphereBoxCircle ρ (x 1) = sphereBoxCircle ρ (y 1))
    (h2 : sphereBoxCircle ρ (x 2) = sphereBoxCircle ρ (y 2))
    (h34 : sphereBoxPole (x 3) (x 4) = sphereBoxPole (y 3) (y 4)) :
    sphereBoxParameters hη hρ x = sphereBoxParameters hη hρ y :=
  Prod.ext (Subtype.ext h0) (Prod.ext (Subtype.ext h1) (Prod.ext (Subtype.ext h2) (Subtype.ext h34)))

private theorem faceInclusion_apply_ne {n : ℕ} {i j : Fin (n+1)} (h : j ≠ i)
    (a b : ℝ) (x : Fin n → ℝ) :
    faceInclusion i a x j = faceInclusion i b x j := by
  induction j using Fin.succAboveCases i with
  | x => exact False.elim (h rfl)
  | p k => simp [faceInclusion]

private theorem faceInclusion_apply_same {n : ℕ} (i : Fin (n+1)) (a : ℝ) (x : Fin n → ℝ) :
    faceInclusion i a x i = a := by
  simp [faceInclusion]

private theorem faceInclusion_periodic_circle {i j : Fin 5} (ρ : ℝ) (x : Fin 4 → ℝ) :
    sphereBoxCircle ρ (faceInclusion i 1 x j) = sphereBoxCircle ρ (faceInclusion i 0 x j) := by
  by_cases h : j = i
  · subst j
    rw [faceInclusion_apply_same, faceInclusion_apply_same]
    exact (sphereBoxCircle_zero_eq_one ρ).symm
  · exact congrArg (sphereBoxCircle ρ) (faceInclusion_apply_ne h 1 0 x)

theorem sphereBoxParameters_faces_periodic {η ρ : ℝ} (hη : 0 < η) (hρ : 0 < ρ)
    (i : Fin 5) (hi : i ≠ 3) (x : Fin 4 → ℝ) :
    sphereBoxParameters hη hρ (faceInclusion i 1 x) =
      sphereBoxParameters hη hρ (faceInclusion i 0 x) := by
  apply sphereBoxParameters_eq hη hρ
  · exact faceInclusion_periodic_circle η x
  · exact faceInclusion_periodic_circle ρ x
  · exact faceInclusion_periodic_circle ρ x
  · rw [faceInclusion_apply_ne hi.symm]
    by_cases h : i = 4
    · subst i
      rw [faceInclusion_apply_same, faceInclusion_apply_same]
      exact (sphereBoxPole_longitude_zero_eq_one _).symm
    · rw [faceInclusion_apply_ne (show (4 : Fin 5) ≠ i from Ne.symm h)]

private theorem sphereBoxParameters_latitude_faces {η ρ : ℝ} (hη : 0 < η) (hρ : 0 < ρ)
    (e : ℝ) (he : e = 0 ∨ e = 1) (x y : Fin 4 → ℝ)
    (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) :
    sphereBoxParameters hη hρ (faceInclusion 3 e x) =
      sphereBoxParameters hη hρ (faceInclusion 3 e y) := by
  apply sphereBoxParameters_eq hη hρ
  · exact congrArg (sphereBoxCircle η) h0
  · exact congrArg (sphereBoxCircle ρ) h1
  · exact congrArg (sphereBoxCircle ρ) h2
  · rw [faceInclusion_apply_same, faceInclusion_apply_same]
    rcases he with rfl | rfl
    · rw [(sphereBoxPole_on_caps _).1, (sphereBoxPole_on_caps _).1]
    · rw [(sphereBoxPole_on_caps _).2, (sphereBoxPole_on_caps _).2]

/-- At either latitude face the parametrization forgets the longitude. -/
theorem sphereBoxParameters_faces_ignore_longitude {η ρ : ℝ} (hη : 0 < η) (hρ : 0 < ρ)
    (e : ℝ) (he : e = 0 ∨ e = 1) (x : Fin 4 → ℝ) (t : ℝ) :
    sphereBoxParameters hη hρ (faceInclusion 3 e (Function.update x 3 t)) =
      sphereBoxParameters hη hρ (faceInclusion 3 e x) := by
  apply sphereBoxParameters_latitude_faces hη hρ e he
  · rw [Function.update_of_ne (show (0 : Fin 4) ≠ 3 by decide)]
  · rw [Function.update_of_ne (show (1 : Fin 4) ≠ 3 by decide)]
  · rw [Function.update_of_ne (show (2 : Fin 4) ≠ 3 by decide)]

#print axioms sphereBoxParameters_faces_periodic
#print axioms sphereBoxParameters_faces_ignore_longitude

end
end MumfordUpstream.CubicFacetPoleResidues
