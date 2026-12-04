import Mumford.CubicNewtonOpenness

/-! Real axis roots at the rational witness, for taking periods around
an interval joining adjacent real branch points. -/

namespace Mumford.Cubic

open Polynomial Set

noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

/-- The sorted real roots of the six affine axis quartics. -/
def witnessAxisRoots (j : Fin 2) (a : NewtonAxis) : Fin 4 → ℝ :=
  if j = 0 then
    match a with
    | .p => ![2/23,3/17,4/11,1]
    | .q => ![-2/5,-4/31,-2/33,1]
    | .r => ![4/49,1/7,2/7,1]
  else
    match a with
    | .p => ![4/49,1/11,2/17,1]
    | .q => ![2/7,1/3,4/9,1]
    | .r => ![1,6/5,4/3,10/7]

/-- The leading coefficients, in the same affine axis coordinates. -/
def witnessAxisLeading (j : Fin 2) (a : NewtonAxis) : ℝ :=
  if j = 0 then
    match a with
    | .p => 137632/5145
    | .q => -16368/343
    | .r => 224/5
  else
    match a with
    | .p => -36652/25
    | .q => -756/25
    | .r => -14/25

theorem witnessAxisRoots_increasing (j : Fin 2) (a : NewtonAxis) :
    witnessAxisRoots j a 0 < witnessAxisRoots j a 1 ∧
      witnessAxisRoots j a 1 < witnessAxisRoots j a 2 ∧
      witnessAxisRoots j a 2 < witnessAxisRoots j a 3 := by
  fin_cases j <;> cases a <;> norm_num [witnessAxisRoots, Fin.ext_iff]

/-- The real interval between the first two roots avoids the deleted
axis coordinate zero in all six cases. -/
theorem witnessAxisRoots_firstInterval_ne_zero (j : Fin 2) (a : NewtonAxis) :
    ∀ x ∈ Icc (witnessAxisRoots j a 0) (witnessAxisRoots j a 1), x ≠ 0 := by
  intro x hx hzero
  subst x
  fin_cases j <;> cases a <;> norm_num [witnessAxisRoots, Fin.ext_iff] at hx

theorem witnessAxisLeading_ne_zero (j : Fin 2) (a : NewtonAxis) :
    witnessAxisLeading j a ≠ 0 := by
  fin_cases j <;> cases a <;> norm_num [witnessAxisLeading, Fin.ext_iff]

private theorem witnessFirstAxis_quartic {K : Type*} [Field K] (a : NewtonAxis) (x : K) :
    (edge0 K a).eval x + delta0 K =
      newtonQuartic0 (150 : K)⁻¹ (35 : K)⁻¹ (a.slice x) := by
  change (evalRingHom x) (newtonQuartic0 (C (150 : K)⁻¹) (C (35 : K)⁻¹) (a.slice X) -
    C (delta0 K)) + delta0 K = _
  simp only [map_sub, map_newtonQuartic0, mapNewtonCoordinates_slice, coe_evalRingHom, eval_C,
    eval_X, sub_add_cancel]

private theorem witnessSecondAxis_quartic {K : Type*} [Field K] (a : NewtonAxis) (x : K) :
    (edge1 K a).eval x + delta1 K =
      newtonQuartic1 (150 : K)⁻¹ (25 : K)⁻¹ (a.slice x) := by
  change (evalRingHom x) (newtonQuartic1 (C (150 : K)⁻¹) (C (25 : K)⁻¹) (a.slice X) -
    C (delta1 K)) + delta1 K = _
  simp only [map_sub, map_newtonQuartic1, mapNewtonCoordinates_slice, coe_evalRingHom, eval_C,
    eval_X, sub_add_cancel]

/-- Factor the quartic on each of the three axes at each witness point,
with the coefficient and ordered roots computed from its equation. -/
theorem witnessAxisFactorization (j : Fin 2) (a : NewtonAxis) (x : ℝ) :
    ((checkedFaceCoefficients ℝ).quartic j a).eval x + (checkedFaceCoefficients ℝ).constant j =
      witnessAxisLeading j a * (x - witnessAxisRoots j a 0) * (x - witnessAxisRoots j a 1) *
        (x - witnessAxisRoots j a 2) * (x - witnessAxisRoots j a 3) := by
  rcases show j = 0 ∨ j = 1 by omega with rfl | rfl
  · rw [show (checkedFaceCoefficients ℝ).quartic 0 a = edge0 ℝ a by simp [checkedFaceCoefficients],
      show (checkedFaceCoefficients ℝ).constant 0 = delta0 ℝ by simp [checkedFaceCoefficients],
      witnessFirstAxis_quartic]
    cases a <;> norm_num [newtonQuartic0, scaleDirection, scaledQuartic0, localForms0,
      inverseNumerator0, NewtonAxis.slice, witnessAxisRoots, witnessAxisLeading] <;> ring
  · rw [show (checkedFaceCoefficients ℝ).quartic 1 a = edge1 ℝ a by simp [checkedFaceCoefficients],
      show (checkedFaceCoefficients ℝ).constant 1 = delta1 ℝ by simp [checkedFaceCoefficients],
      witnessSecondAxis_quartic]
    cases a <;> norm_num [newtonQuartic1, scaleDirection, scaledQuartic1, localForms1,
      inverseNumerator1, NewtonAxis.slice, witnessAxisRoots, witnessAxisLeading] <;> ring

/-- The same checked real root factorization in the complex coordinate
ring, so it applies to paths slightly off the real interval. -/
theorem witnessAxisFactorization_complex (j : Fin 2) (a : NewtonAxis) (x : ℂ) :
    ((checkedFaceCoefficients ℂ).quartic j a).eval x + (checkedFaceCoefficients ℂ).constant j =
      (witnessAxisLeading j a : ℂ) * (x - (witnessAxisRoots j a 0 : ℂ)) *
        (x - (witnessAxisRoots j a 1 : ℂ)) *
        (x - (witnessAxisRoots j a 2 : ℂ)) *
        (x - (witnessAxisRoots j a 3 : ℂ)) := by
  rcases show j = 0 ∨ j = 1 by omega with rfl | rfl
  · rw [show (checkedFaceCoefficients ℂ).quartic 0 a = edge0 ℂ a by simp [checkedFaceCoefficients],
      show (checkedFaceCoefficients ℂ).constant 0 = delta0 ℂ by simp [checkedFaceCoefficients],
      witnessFirstAxis_quartic]
    cases a <;> norm_num [newtonQuartic0, scaleDirection, scaledQuartic0, localForms0,
      inverseNumerator0, NewtonAxis.slice, witnessAxisRoots, witnessAxisLeading] <;> ring
  · rw [show (checkedFaceCoefficients ℂ).quartic 1 a = edge1 ℂ a by simp [checkedFaceCoefficients],
      show (checkedFaceCoefficients ℂ).constant 1 = delta1 ℂ by simp [checkedFaceCoefficients],
      witnessSecondAxis_quartic]
    cases a <;> norm_num [newtonQuartic1, scaleDirection, scaledQuartic1, localForms1,
      inverseNumerator1, NewtonAxis.slice, witnessAxisRoots, witnessAxisLeading] <;> ring

#print axioms witnessAxisRoots_firstInterval_ne_zero
#print axioms witnessAxisFactorization
#print axioms witnessAxisFactorization_complex

end
end Mumford.Cubic
