import Mumford.CubicQuarticReduction

/-!
# Homogeneous face polynomials and their partial derivatives

This file relates the affine tests at `t=1` to the homogeneous quartics
on the torus. Each axis contribution is the degree-four homogenization
of a univariate polynomial with zero constant term.
-/

namespace Mumford.Cubic

open Polynomial

noncomputable section

inductive NewtonVariable where
  | z
  | t
  | p
  | q
  | r
  deriving DecidableEq

instance : Fintype NewtonVariable where
  elems := {.z, .t, .p, .q, .r}
  complete := by intro v; cases v <;> simp

def NewtonAxis.coordinate : NewtonAxis → NewtonVariable
  | .p => .p
  | .q => .q
  | .r => .r

namespace NewtonAxis

@[simp] theorem coordinate_ne_t (a : NewtonAxis) : a.coordinate ≠ .t := by cases a <;> decide
@[simp] theorem t_ne_coordinate (a : NewtonAxis) : .t ≠ a.coordinate := (coordinate_ne_t a).symm
@[simp] theorem coordinate_ne_z (a : NewtonAxis) : a.coordinate ≠ .z := by cases a <;> decide
@[simp] theorem z_ne_coordinate (a : NewtonAxis) : .z ≠ a.coordinate := (coordinate_ne_z a).symm

theorem coordinate_injective : Function.Injective coordinate := by
  intro a b h
  cases a <;> cases b <;> simp [coordinate] at h ⊢

end NewtonAxis

variable {K : Type*} [Field K]

local notation "𝕏" => MvPolynomial.X
local notation "𝒞" => MvPolynomial.C
local notation "∂" => MvPolynomial.pderiv

/-- The four monomials of the homogenized contribution of a single axis. -/
def axisQuartic (a : NewtonAxis) (f : K[X]) : MvPolynomial NewtonVariable K :=
  𝒞 (f.coeff 1) * 𝕏 a.coordinate * 𝕏 .t ^ 3 +
    𝒞 (f.coeff 2) * 𝕏 a.coordinate ^ 2 * 𝕏 .t ^ 2 +
    𝒞 (f.coeff 3) * 𝕏 a.coordinate ^ 3 * 𝕏 .t +
    𝒞 (f.coeff 4) * 𝕏 a.coordinate ^ 4

theorem axisQuartic_homogeneous (a : NewtonAxis) (f : K[X]) :
    (axisQuartic a f).IsHomogeneous 4 := by
  have h1 : (𝒞 (f.coeff 1) * 𝕏 a.coordinate * 𝕏 NewtonVariable.t ^ 3).IsHomogeneous 4 :=
    (MvPolynomial.isHomogeneous_C_mul_X _ _).mul (MvPolynomial.isHomogeneous_X_pow _ _)
  have h2 : (𝒞 (f.coeff 2) * 𝕏 a.coordinate ^ 2 * 𝕏 NewtonVariable.t ^ 2).IsHomogeneous 4 :=
    (MvPolynomial.isHomogeneous_C_mul_X_pow _ _ _).mul (MvPolynomial.isHomogeneous_X_pow _ _)
  have h3 : (𝒞 (f.coeff 3) * 𝕏 a.coordinate ^ 3 * 𝕏 NewtonVariable.t).IsHomogeneous 4 :=
    (MvPolynomial.isHomogeneous_C_mul_X_pow _ _ _).mul (MvPolynomial.isHomogeneous_X _ _)
  exact ((h1.add h2).add h3).add (MvPolynomial.isHomogeneous_C_mul_X_pow _ _ _)

private theorem quartic_coeff_expansion (f : K[X]) (hd : f.natDegree ≤ 4) (h0 : f.coeff 0 = 0) :
    f = C (f.coeff 1) * X + C (f.coeff 2) * X ^ 2 +
      C (f.coeff 3) * X ^ 3 + C (f.coeff 4) * X ^ 4 := by
  have h := f.as_sum_range_C_mul_X_pow' (n := 5) (Nat.lt_succ_of_le hd)
  simpa [Finset.sum_range_succ, h0] using h

theorem axisQuartic_eval (a : NewtonAxis) {f : K[X]} (hd : f.natDegree ≤ 4)
    (h0 : f.coeff 0 = 0) (x : NewtonVariable → K) (ht : x .t ≠ 0) :
    MvPolynomial.eval x (axisQuartic a f) = x .t ^ 4 * f.eval (x a.coordinate / x .t) := by
  conv_rhs => rw [quartic_coeff_expansion f hd h0]
  simp [axisQuartic]
  field_simp

theorem axisQuartic_pderiv_eval (a : NewtonAxis) {f : K[X]} (hd : f.natDegree ≤ 4)
    (h0 : f.coeff 0 = 0) (x : NewtonVariable → K) (ht : x .t ≠ 0) :
    MvPolynomial.eval x (∂ a.coordinate (axisQuartic a f)) =
      x .t ^ 3 * f.derivative.eval (x a.coordinate / x .t) := by
  conv_rhs => rw [quartic_coeff_expansion f hd h0]
  simp [axisQuartic, smul_eq_mul, Polynomial.derivative_pow, Polynomial.derivative_mul,
    MvPolynomial.eval_ofNat]
  field_simp

@[simp] theorem axisQuartic_pderiv_z (a : NewtonAxis) (f : K[X]) :
    ∂ .z (axisQuartic a f) = 0 := by
  simp [axisQuartic, smul_eq_mul]

theorem axisQuartic_pderiv_other {a b : NewtonAxis} (hab : a ≠ b) (f : K[X]) :
    ∂ a.coordinate (axisQuartic b f) = 0 := by
  have h : b.coordinate ≠ a.coordinate := fun he => hab (NewtonAxis.coordinate_injective he.symm)
  simp [axisQuartic, h, smul_eq_mul]

theorem eval_eq_zero_of_homogeneous_pderiv_eq_zero [CharZero K]
    {g : MvPolynomial NewtonVariable K} (hg : g.IsHomogeneous 4)
    (x : NewtonVariable → K) (h : ∀ j, MvPolynomial.eval x (∂ j g) = 0) :
    MvPolynomial.eval x g = 0 := by
  have he := congrArg (MvPolynomial.eval x) hg.sum_X_mul_pderiv
  have hz : (4 : K) * MvPolynomial.eval x g = 0 := by
    simpa [h, nsmul_eq_mul] using he.symm
  exact (mul_eq_zero.mp hz).resolve_left (by norm_num)

theorem edge0_coeff_zero (a : NewtonAxis) : (edge0 K a).coeff 0 = 0 := by
  rw [coeff_zero_eq_eval_zero, edge0, eval_sub, eval_C]
  have he := map_newtonQuartic0 (evalRingHom (0 : K)) (C (150 : K)⁻¹) (C (35 : K)⁻¹)
    (a.slice X)
  simp only [mapNewtonCoordinates_slice, coe_evalRingHom, eval_X, eval_C] at he
  rw [he]
  cases a <;> simp [NewtonAxis.slice, delta0]

theorem edge1_coeff_zero (a : NewtonAxis) : (edge1 K a).coeff 0 = 0 := by
  rw [coeff_zero_eq_eval_zero, edge1, eval_sub, eval_C]
  have he := map_newtonQuartic1 (evalRingHom (0 : K)) (C (150 : K)⁻¹) (C (25 : K)⁻¹)
    (a.slice X)
  simp only [mapNewtonCoordinates_slice, coe_evalRingHom, eval_X, eval_C] at he
  rw [he]
  cases a <;> simp [NewtonAxis.slice, delta1]

open NewtonCoefficientRing in
theorem delta0_ne_zero [CharZero K] : delta0 K ≠ 0 := by
  intro h
  have hz := toCharZero_injective K ((localizedDelta0_toCharZero K).trans
    (h.trans (map_zero (toCharZero K)).symm))
  have hm : reduce19 localizedDelta0 = 0 := by rw [hz, map_zero]
  rw [localizedDelta0_reduce19] at hm
  exact (by decide : (17 : ZMod 19) ≠ 0) hm

open NewtonCoefficientRing in
theorem delta1_ne_zero [CharZero K] : delta1 K ≠ 0 := by
  intro h
  have hz := toCharZero_injective K ((localizedDelta1_toCharZero K).trans
    (h.trans (map_zero (toCharZero K)).symm))
  have hm : reduce13 localizedDelta1 = 0 := by rw [hz, map_zero]
  rw [localizedDelta1_reduce13] at hm
  exact (by decide : (6 : ZMod 13) ≠ 0) hm

end

end Mumford.Cubic
