import Mumford.CubicPlaneConfiguration
import Mumford.CubicNewtonFiltration

/-! # The two prescribed singular points for the plane configuration -/

namespace Mumford.CubicPlaneConfiguration

open MvPolynomial Mumford.Cubic Mumford.CubicDivisorTransition

noncomputable section

variable {K : Type*} [Field K]

/-- The translated equation on `e = 1`, with variables ordered `h,b,f,X,z`. -/
def translatedFiniteEquation (A : CubicCoefficients K) (p : Fin 5 → K) : JetPolynomial K :=
  let v (i : Fin 5) := C (p i) + X i
  finiteEquation (A.map C) (v 0) 1 (v 1) (v 2) (v 3) (v 4)

private theorem finiteLinear_map (L : LinearCoefficients K) (g : K →+* JetPolynomial K)
    (h e b f x : JetPolynomial K) :
    constantCoeff (finiteLinear (L.map g) h e b f x) =
      finiteLinear (L.map (constantCoeff.comp g)) (constantCoeff h) (constantCoeff e)
        (constantCoeff b) (constantCoeff f) (constantCoeff x) := by
  simp only [finiteLinear, LinearCoefficients.map, map_add, map_mul, RingHom.comp_apply]

private theorem translatedLinear_mem (L : LinearCoefficients K) (p : Fin 5 → K)
    (h : finiteLinear L (p 0) 1 (p 1) (p 2) (p 3) = 0) :
    finiteLinear (L.map C) (C (p 0) + X 0) 1 (C (p 1) + X 1) (C (p 2) + X 2) (C (p 3) + X 3) ∈
      originIdeal K := by
  change constantCoeff _ = 0
  rw [finiteLinear_map L C]
  have hC : (constantCoeff : JetPolynomial K →+* K).comp C = RingHom.id K := by ext x; simp
  rw [hC]
  simpa only [map_add, constantCoeff_C, constantCoeff_X, map_one, add_zero,
    show L.map (RingHom.id K) = L from by cases L; rfl] using h

private theorem translatedAffineForm_mem (a b t : K) (h : a + b * t = 0) :
    C a + C b * (C t + (X 0 : JetPolynomial K)) ∈ originIdeal K := by
  change constantCoeff _ = 0
  simpa using h

private theorem triple_mem_cube {a b c : JetPolynomial K}
    (ha : a ∈ originIdeal K) (hb : b ∈ originIdeal K) (hc : c ∈ originIdeal K) :
    a * b * c ∈ (originIdeal K) ^ 3 := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, pow_two]
  exact Ideal.mul_mem_mul (Ideal.mul_mem_mul ha hb) hc

private theorem coordinate_mem_origin (i : Fin 5) : (X i : JetPolynomial K) ∈ originIdeal K := by
  simp [coeff_X]

/-- At the first section, the part of the local equation independent of the
covering coordinate has order at least three for every plane configuration. -/
theorem firstSection_branch_mem_cube (C₀ : PlaneRows K) (lambdaValue : K) :
    translatedFiniteEquation (coefficients C₀ lambdaValue) 0 - (X 4 : JetPolynomial K) ^ 2 ∈ (originIdeal K) ^ 3 := by
  let A := coefficients C₀ lambdaValue
  let U : JetPolynomial K := finiteLinear (A.u.map C) (X 0) 1 (X 1) (X 2) (X 3)
  let V : JetPolynomial K := finiteLinear (A.v.map C) (X 0) 1 (X 1) (X 2) (X 3)
  let L : JetPolynomial K := finiteLinear (A.a6.map C) (X 0) 1 (X 1) (X 2) (X 3)
  let P : JetPolynomial K := finiteLinear (A.j7.map C) (X 0) 1 (X 1) (X 2) (X 3)
  let Q : JetPolynomial K := finiteLinear (A.j8.map C) (X 0) 1 (X 1) (X 2) (X 3)
  have hu : U ∈ originIdeal K := by
    simpa [U] using translatedLinear_mem A.u 0 (by simp [A, finiteLinear, coefficients, uCoefficients])
  have hl : L ∈ originIdeal K := by
    simpa [L] using translatedLinear_mem A.a6 0 (by simp [A, finiteLinear, coefficients, a6Coefficients])
  have hp : P ∈ originIdeal K := by
    simpa [P] using translatedLinear_mem A.j7 0 (by simp [A, finiteLinear, coefficients, jCoefficients])
  have hq : Q ∈ originIdeal K := by
    simpa [Q] using translatedLinear_mem A.j8 0 (by simp [A, finiteLinear, coefficients, jCoefficients])
  have hhb : (X 0 : JetPolynomial K) * X 1 * U ∈ (originIdeal K) ^ 3 :=
    triple_mem_cube (coordinate_mem_origin 0) (coordinate_mem_origin 1) hu
  have hq₁ := ((originIdeal K) ^ 3).mul_mem_left (-(C A.lambda * V)) hhb
  have hq₂ := ((originIdeal K) ^ 3).mul_mem_left (-(C A.a5 + C A.a5Base * X 0)) (triple_mem_cube hl hp hq)
  have he : translatedFiniteEquation A 0 - (X 4 : JetPolynomial K)^2 =
      -(C A.lambda * V) * (X 0 * X 1 * U) + -(C A.a5 + C A.a5Base * X 0) * (L * P * Q) := by
    simp only [translatedFiniteEquation, finiteEquation, CubicCoefficients.map, Pi.zero_apply, map_zero, zero_add,
      one_mul, U, V, L, P, Q]
    ring
  rw [he]
  exact ((originIdeal K) ^ 3).add_mem hq₁ hq₂

theorem u_at_secondSection (C₀ : PlaneRows K) (lambdaValue h : K) (hc : C₀.entries 0 2 ≠ 0) :
    C₀.entries 0 2 * finiteLinear (coefficients C₀ lambdaValue).u h 1 0 (-1) 1 =
      (coefficients C₀ lambdaValue).a5 + (coefficients C₀ lambdaValue).a5Base * h := by
  simp only [coefficients, uCoefficients, finiteLinear, div_eq_mul_inv]
  field_simp [hc]
  ring

theorem j_at_secondSection (C₀ : PlaneRows K) (j : Fin 4) (h : K)
    (hu : finiteLinear (uCoefficients C₀) h 1 0 (-1) 1 = 0) :
    finiteLinear (jCoefficients C₀ j) h 1 0 (-1) 1 = 0 := by
  simp only [finiteLinear, jCoefficients] at ⊢
  have he : (uCoefficients C₀).e = 0 := rfl
  simp only [finiteLinear, he, zero_add] at hu
  linear_combination C₀.entries j 2 * hu

theorem a6_at_secondSection (C₀ : PlaneRows K) (h : K) (hc : C₀.entries 1 2 ≠ 0)
    (hu : finiteLinear (uCoefficients C₀) h 1 0 (-1) 1 = 0) :
    finiteLinear (a6Coefficients C₀) h 1 0 (-1) 1 = 0 := by
  have he : (uCoefficients C₀).e = 0 := rfl
  have hx : C₀.entries 1 2 * (uCoefficients C₀).x = -C₀.entries 1 3 := by
    change C₀.entries 1 2 * -(C₀.entries 1 3 / C₀.entries 1 2) = -C₀.entries 1 3
    rw [mul_neg, mul_comm (C₀.entries 1 2), div_mul_cancel₀ _ hc]
  have hh : C₀.entries 1 2 * (uCoefficients C₀).xBase = -C₀.entries 1 0 := by
    change C₀.entries 1 2 * -(C₀.entries 1 0 / C₀.entries 1 2) = -C₀.entries 1 0
    rw [mul_neg, mul_comm (C₀.entries 1 2), div_mul_cancel₀ _ hc]
  simp only [finiteLinear, a6Coefficients]
  simp only [finiteLinear, he, zero_add] at hu
  linear_combination C₀.entries 1 2 * hu - hh * h - hx

/-- The second section of the cubic, at a root of the linear factor from the fifth plane. -/
def secondSectionCoordinates (h : K) : Fin 5 → K := ![h, 0, -1, 1, 0]

/-- The branch part of the equation also has order at least three on the
second section. The root can vary with the plane coefficients. -/
theorem secondSection_branch_mem_cube (C₀ : PlaneRows K) (lambdaValue h : K)
    (hc : C₀.entries 0 2 ≠ 0) (hroot : (coefficients C₀ lambdaValue).a5 + (coefficients C₀ lambdaValue).a5Base * h = 0) :
    translatedFiniteEquation (coefficients C₀ lambdaValue) (secondSectionCoordinates h) - (X 4 : JetPolynomial K)^2 ∈
      (originIdeal K) ^ 3 := by
  let A := coefficients C₀ lambdaValue
  let p := secondSectionCoordinates h
  let H : JetPolynomial K := C h + X 0
  let F : JetPolynomial K := C (-1 : K) + X 2
  let Y : JetPolynomial K := 1 + X 3
  let U := finiteLinear (A.u.map C) H 1 (X 1) F Y
  let V := finiteLinear (A.v.map C) H 1 (X 1) F Y
  let L := finiteLinear (A.a6.map C) H 1 (X 1) F Y
  let P := finiteLinear (A.j7.map C) H 1 (X 1) F Y
  let Q := finiteLinear (A.j8.map C) H 1 (X 1) F Y
  have hu₀ : finiteLinear A.u h 1 0 (-1) 1 = 0 :=
    (mul_eq_zero.mp ((u_at_secondSection C₀ lambdaValue h hc).trans hroot)).resolve_left hc
  have hu : U ∈ originIdeal K := by
    simpa [U, H, F, Y, p, secondSectionCoordinates] using translatedLinear_mem A.u p hu₀
  have hv : V ∈ originIdeal K := by
    simpa [V, H, F, Y, p, secondSectionCoordinates] using translatedLinear_mem A.v p (by
      simp [A, coefficients, vCoefficients, finiteLinear, p, secondSectionCoordinates])
  have hp : P ∈ originIdeal K := by
    simpa [P, H, F, Y, p, secondSectionCoordinates] using translatedLinear_mem A.j7 p
      (j_at_secondSection C₀ 2 h hu₀)
  have hq : Q ∈ originIdeal K := by
    simpa [Q, H, F, Y, p, secondSectionCoordinates] using translatedLinear_mem A.j8 p
      (j_at_secondSection C₀ 3 h hu₀)
  have ha : C A.a5 + C A.a5Base * H ∈ originIdeal K := translatedAffineForm_mem _ _ _ hroot
  have hq₁ := ((originIdeal K) ^ 3).mul_mem_left (-(C A.lambda * H)) (triple_mem_cube (coordinate_mem_origin 1) hu hv)
  have hq₂ := ((originIdeal K) ^ 3).mul_mem_left (-L) (triple_mem_cube ha hp hq)
  have he : translatedFiniteEquation A p - (X 4 : JetPolynomial K)^2 =
      -(C A.lambda * H) * (X 1 * U * V) + -L * ((C A.a5 + C A.a5Base * H) * P * Q) := by
    simp [translatedFiniteEquation, finiteEquation, CubicCoefficients.map, p, secondSectionCoordinates, H, F, Y, U, V, L, P, Q]
    ring
  rw [he]
  exact ((originIdeal K) ^ 3).add_mem hq₁ hq₂

private theorem jacobian_zero_of_branch_mem_cube (f : JetPolynomial K)
    (hf : f - X 4 ^ 2 ∈ (originIdeal K) ^ 3) :
    eval (0 : Fin 5 → K) f = 0 ∧ ∀ j, eval (0 : Fin 5 → K) (pderiv j f) = 0 := by
  have hle : (originIdeal K) ^ 3 ≤ (originIdeal K) ^ 2 := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ]
    exact Ideal.mul_le_left
  have hz : (X 4 : JetPolynomial K)^2 ∈ (originIdeal K)^2 := by
    rw [pow_two, pow_two]
    exact Ideal.mul_mem_mul (by simp [coeff_X]) (by simp [coeff_X])
  have h : f ∈ (originIdeal K)^2 := by simpa using ((originIdeal K)^2).add_mem (hle hf) hz
  have hle' : (originIdeal K)^2 ≤ originIdeal K := by rw [pow_two]; exact Ideal.mul_le_left
  exact ⟨by simpa only [eval_zero, constantCoeff_eq, ← mem_originIdeal] using hle' h,
    fun j => by simpa only [eval_zero, constantCoeff_eq, ← mem_originIdeal] using derivative_mem_originIdeal_of_mem_sq h j⟩

theorem prescribedMovingPoints_jacobian (C₀ : PlaneRows K) (lambdaValue : K)
    (hc : C₀.entries 0 2 ≠ 0) (hs : (coefficients C₀ lambdaValue).a5Base ≠ 0) :
    let h := -(coefficients C₀ lambdaValue).a5 / (coefficients C₀ lambdaValue).a5Base
    ∀ p ∈ ({0, secondSectionCoordinates h} : Set (Fin 5 → K)),
      eval (0 : Fin 5 → K) (translatedFiniteEquation (coefficients C₀ lambdaValue) p) = 0 ∧
        ∀ j, eval (0 : Fin 5 → K) (pderiv j (translatedFiniteEquation (coefficients C₀ lambdaValue) p)) = 0 := by
  dsimp only
  let A := coefficients C₀ lambdaValue
  let h := -A.a5 / A.a5Base
  have hr : A.a5 + A.a5Base * h = 0 := by
    dsimp only [h]
    rw [mul_comm A.a5Base, div_mul_cancel₀ _ hs, add_neg_cancel]
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl
  · exact jacobian_zero_of_branch_mem_cube _ (firstSection_branch_mem_cube C₀ lambdaValue)
  · exact jacobian_zero_of_branch_mem_cube _ (secondSection_branch_mem_cube C₀ lambdaValue h hc hr)

#print axioms firstSection_branch_mem_cube
#print axioms secondSection_branch_mem_cube
#print axioms prescribedMovingPoints_jacobian

end

end Mumford.CubicPlaneConfiguration
