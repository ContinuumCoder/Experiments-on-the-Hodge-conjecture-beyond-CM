import Mumford.DoubleSolidCover

/-! Algebraic transition of the actual quadratic cover on two projective
base charts. A change of projective normalization by `u` multiplies
the branch quartic by `u⁴`, and the covering coordinate by `u²`. -/

namespace Mumford.DoubleSolid

open MvPolynomial Mumford.QuadraticCover

noncomputable section

variable {K R ι : Type*} [CommRing K] [CommRing R]

theorem eval₂_homogeneous_scale (φ : K →+* R) (F : MvPolynomial ι K) (n : ℕ)
    (hF : F.IsHomogeneous n) (r : R) (x : ι → R) :
    eval₂ φ (fun i => r * x i) F = r^n * eval₂ φ x F := by
  classical
  conv_lhs => rw [F.as_sum]
  conv_rhs => rw [F.as_sum]
  simp only [eval₂_sum,eval₂_monomial,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have hd := hF.degree_eq_sum_deg_support hm
  simp only [Finsupp.prod,mul_pow,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,← hd]
  ring

/-- If the homogeneous representative in the second chart is `u` times
that in the first, multiplication by `u²` identifies their quadratic
algebras over the common base ring. -/
def quadraticProjectiveTransition (φ : K →+* R) (F : MvPolynomial (Fin 4) K)
    (hF : F.IsHomogeneous 4) (x : Fin 4 → R) (u : Rˣ) (a : R) :
    RootAlgebra (a * eval₂ φ (fun i => (u : R) * x i) F) ≃ₐ[R] RootAlgebra (a * eval₂ φ x F) :=
  scaleRootEquiv _ _ (u^2) (by
    rw [eval₂_homogeneous_scale φ F 4 hF, Units.val_pow_eq_pow_val]
    ring)

theorem quadraticProjectiveTransition_coordinate (φ : K →+* R) (F : MvPolynomial (Fin 4) K)
    (hF : F.IsHomogeneous 4) (x : Fin 4 → R) (u : Rˣ) (a : R) :
    quadraticProjectiveTransition φ F hF x u a (rootCoordinate (a * eval₂ φ (fun i => (u : R) * x i) F)) =
      algebraMap R _ ((u : R)^2) * rootCoordinate (a * eval₂ φ x F) := by
  unfold quadraticProjectiveTransition
  rw [scaleRootEquiv_coordinate, Units.val_pow_eq_pow_val]

/-- The root scaling applies on every overlap of the actual quartic
pencil, with no condition on the branch value at the point. -/
def branchQuarticProjectiveTransition (p : Mumford.Cubic.IncidenceIndex → ℂ) (v w : ℂ)
    (φ : ℂ →+* R) (x : Fin 4 → R) (u : Rˣ) (a : R) :
    let F := Mumford.CubicPlaneConfiguration.branchQuarticPencil p v w
    RootAlgebra (a * eval₂ φ (fun i => (u : R) * x i) F) ≃ₐ[R] RootAlgebra (a * eval₂ φ x F) :=
  quadraticProjectiveTransition φ _ (branchQuartic_isHomogeneous p v w) x u a

#print axioms quadraticProjectiveTransition_coordinate
#print axioms branchQuarticProjectiveTransition

end

end Mumford.DoubleSolid
