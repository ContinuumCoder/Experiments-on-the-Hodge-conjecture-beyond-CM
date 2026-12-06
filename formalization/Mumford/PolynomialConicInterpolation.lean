import Mumford.ConicSecondIntersection
import Mumford.PrimitivePolynomialVector
import Mumford.TernaryQuadraticPolynomialSolution

/-! Two points on smooth fibres of a ternary quadratic polynomial
family can be interpolated by one rational section. -/

namespace Mumford

open LinearMap
open scoped Polynomial BigOperators

noncomputable section

/-- The form with the specified matrix in the coordinate basis. -/
def ternaryBilinear {R : Type*} [CommRing R] (a : Fin 3 → Fin 3 → R) :
    LinearMap.BilinForm R (Fin 3 → R) :=
  LinearMap.mk₂ R (fun x y => ∑ i, ∑ j, a i j * x i * y j)
    (by
      intro x y z
      simp only [Pi.add_apply,mul_add,add_mul,Finset.sum_add_distrib])
    (by
      intro r x y
      simp only [Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring)
    (by
      intro x y z
      simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib])
    (by
      intro r x y
      simp only [Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring)

theorem ternaryBilinear_apply {R : Type*} [CommRing R] (a : Fin 3 → Fin 3 → R)
    (v w : Fin 3 → R) : ternaryBilinear a v w = ∑ i, ∑ j, a i j * v i * w j := rfl

theorem ternaryBilinear_symm {R : Type*} [CommRing R] (a : Fin 3 → Fin 3 → R)
    (h : ∀ i j, a i j = a j i) (v w : Fin 3 → R) : ternaryBilinear a v w = ternaryBilinear a w v := by
  rw [ternaryBilinear_apply,ternaryBilinear_apply,Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [h i j]
  ring

theorem ternaryBilinear_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (a : Fin 3 → Fin 3 → R) (v w : Fin 3 → R) :
    f (ternaryBilinear a v w) = ternaryBilinear (fun i j => f (a i j)) (fun i => f (v i)) (fun i => f (w i)) := by
  simp only [ternaryBilinear_apply,map_sum,map_mul]

variable {k : Type*} [Field k] [CharZero k] [IsAlgClosed k]

omit [CharZero k] in
theorem exists_primitive_ternary_isotropic_vector (a : Fin 3 → Fin 3 → k[X]) :
    ∃ p : Fin 3 → k[X], ternaryBilinear a p p = 0 ∧
      ∀ t : k, (fun i => (p i).eval t) ≠ 0 := by
  obtain ⟨u,hu,hQ⟩ := ternaryQuadratic_exists_polynomial_zero a
  obtain ⟨g,hg,p,hP,h⟩ := exists_primitive_polynomial_vector u hu
  refine ⟨p,?_,h⟩
  have hEq : u = g • p := funext hP
  have hBu : ternaryBilinear a u u = 0 := hQ
  have hFormula : ternaryBilinear a u u = g ^ 2 * ternaryBilinear a p p := by
    simp only [hEq,map_smul,LinearMap.smul_apply,smul_eq_mul]
    ring
  rw [hFormula] at hBu
  exact (mul_eq_zero.mp hBu).resolve_left (pow_ne_zero 2 hg)

private theorem conicSecondIntersection_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (a : Fin 3 → Fin 3 → R) (p v : Fin 3 → R) :
    (fun i => f (conicSecondIntersection (ternaryBilinear a) p v i)) =
      conicSecondIntersection (ternaryBilinear (fun i j => f (a i j)))
        (fun i => f (p i)) (fun i => f (v i)) := by
  funext i
  simp only [conicSecondIntersection,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,map_sub,map_add,map_mul,ternaryBilinear_map]

/-- A quadratic family with nonsingular specializations at 0 and 1 admits
a polynomial homogeneous solution through two prescribed fibre points,
each up to a nonzero projective scalar. -/
theorem exists_polynomial_conic_solution_interpolating
    (a : Fin 3 → Fin 3 → k[X]) (hSym : ∀ i j, a i j = a j i)
    (y₀ y₁ : Fin 3 → k) (hy₀ : y₀ ≠ 0) (hy₁ : y₁ ≠ 0)
    (B₀ B₁ : LinearMap.BilinForm k (Fin 3 → k))
    (hB₀ : B₀ = ternaryBilinear (fun i j => (a i j).eval 0))
    (hB₁ : B₁ = ternaryBilinear (fun i j => (a i j).eval 1))
    (hn₀ : B₀.Nondegenerate) (hn₁ : B₁.Nondegenerate)
    (hY₀ : B₀ y₀ y₀ = 0) (hY₁ : B₁ y₁ y₁ = 0) :
    ∃ (u : Fin 3 → k[X]) (s₀ s₁ : k), s₀ ≠ 0 ∧ s₁ ≠ 0 ∧
      ternaryBilinear a u u = 0 ∧ (fun i => (u i).eval 0) = s₀ • y₀ ∧
      (fun i => (u i).eval 1) = s₁ • y₁ := by
  classical
  obtain ⟨p,hQ,hp⟩ := exists_primitive_ternary_isotropic_vector a
  let p₀ (i : Fin 3) := (p i).eval 0
  let p₁ (i : Fin 3) := (p i).eval 1
  have hQ₀ : B₀ p₀ p₀ = 0 := by
    rw [hB₀]
    have h := ternaryBilinear_map (Polynomial.evalRingHom (0 : k)) a p p
    rw [hQ,map_zero] at h
    exact h.symm
  have hQ₁ : B₁ p₁ p₁ = 0 := by
    rw [hB₁]
    have h := ternaryBilinear_map (Polynomial.evalRingHom (1 : k)) a p p
    rw [hQ,map_zero] at h
    exact h.symm
  have hDim : Module.finrank k (Fin 3 → k) = 3 := by simp
  have hS₀ : ∀ v w, B₀ v w = B₀ w v := by
    rw [hB₀]
    exact ternaryBilinear_symm _ (fun i j => congrArg (Polynomial.eval 0) (hSym i j))
  have hS₁ : ∀ v w, B₁ v w = B₁ w v := by
    rw [hB₁]
    exact ternaryBilinear_symm _ (fun i j => congrArg (Polynomial.eval 1) (hSym i j))
  obtain ⟨w₀,s₀,hs₀,he₀⟩ := exists_conicSecondIntersection_eq_smul hn₀ hS₀ hDim (hp 0) hy₀ hQ₀ hY₀
  obtain ⟨w₁,s₁,hs₁,he₁⟩ := exists_conicSecondIntersection_eq_smul hn₁ hS₁ hDim (hp 1) hy₁ hQ₁ hY₁
  let w (i : Fin 3) : k[X] := (1 - Polynomial.X) * Polynomial.C (w₀ i) + Polynomial.X * Polynomial.C (w₁ i)
  have hw₀ : (fun i => (w i).eval 0) = w₀ := by funext i; simp [w]
  have hw₁ : (fun i => (w i).eval 1) = w₁ := by funext i; simp [w]
  refine ⟨conicSecondIntersection (ternaryBilinear a) p w,s₀,s₁,hs₀,hs₁,
    conicSecondIntersection_isotropic (ternaryBilinear a) p w hQ,?_,?_⟩
  · have hm := conicSecondIntersection_map (Polynomial.evalRingHom (0 : k)) a p w
    change (fun i => (conicSecondIntersection (ternaryBilinear a) p w i).eval 0) =
      conicSecondIntersection (ternaryBilinear (fun i j => (a i j).eval 0)) p₀
        (fun i => (w i).eval 0) at hm
    rw [← hB₀,hw₀] at hm
    exact hm.trans he₀
  · have hm := conicSecondIntersection_map (Polynomial.evalRingHom (1 : k)) a p w
    change (fun i => (conicSecondIntersection (ternaryBilinear a) p w i).eval 1) =
      conicSecondIntersection (ternaryBilinear (fun i j => (a i j).eval 1)) p₁
        (fun i => (w i).eval 1) at hm
    rw [← hB₁,hw₁] at hm
    exact hm.trans he₁

#print axioms exists_primitive_ternary_isotropic_vector
#print axioms exists_polynomial_conic_solution_interpolating

end
end Mumford
