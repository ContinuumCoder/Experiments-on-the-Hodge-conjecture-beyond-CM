import Mathlib.Analysis.Calculus.Deriv.Inv
import Mumford.CubicHolomorphicNumerator
import Mumford.CubicJacobian
import Mumford.ProjectiveTopVolume

/-! # Holomorphic double-pole volumes on the two base charts -/

namespace Mumford.Cubic

open Matrix ProjectiveTopVolume ProjectiveVolumeContraction

noncomputable section

private def poleDiagonal (k : ℂ) : Fin 5 → ℂ := ![k, 1, 1, k, k⁻¹]

private theorem poleFibreTransition_eq_diagonal (k : ℂ) (u : PoleFibre) (i : Fin 5) :
    poleFibreTransition k u i = poleDiagonal k i * u i := by
  fin_cases i <;> simp [poleFibreTransition, poleDiagonal]

private theorem topVolume_diagonal_mul (d x : PoleFibre) (v : Fin 4 → PoleFibre) :
    topVolume (fun i => d i * x i) (fun j i => d i * v j i) = (∏ i, d i) * topVolume x v := by
  have h : columnMatrix (Fin.cons (fun i => d i * x i) (fun j i => d i * v j i)) =
      Matrix.diagonal d * columnMatrix (Fin.cons x v) := by
    ext a b
    refine Fin.cases ?_ (fun j => ?_) b <;> simp [columnMatrix, Matrix.diagonal_mul]
  simp only [topVolume, h, Matrix.det_mul, Matrix.det_diagonal]

/-- The transition from the infinity chart to the finite chart rescales the homogeneous
volume evaluated on vertical tangent vectors by its determinant. -/
theorem poleFibreTransition_topVolume (k : ℂ) (hk : k ≠ 0) (x : PoleFibre) (v : Fin 4 → PoleFibre) :
    topVolume (poleFibreTransition k x) (fun j => poleFibreTransition k (v j)) = k * topVolume x v := by
  have hprod : (∏ i, poleDiagonal k i) = k := by simp [poleDiagonal, Fin.prod_univ_succ, hk]
  simpa only [← poleFibreTransition_eq_diagonal, hprod] using topVolume_diagonal_mul (poleDiagonal k) x v

private def poleFibreLinear (k : ℂ) : PoleFibre →L[ℂ] PoleFibre :=
  ContinuousLinearMap.pi (fun i => poleDiagonal k i • ContinuousLinearMap.proj i)

theorem poleFibreTransition_fderiv (k : ℂ) (x v : PoleFibre) :
    fderiv ℂ (poleFibreTransition k) x v = poleFibreTransition k v := by
  have h : (poleFibreLinear k : PoleFibre → PoleFibre) = poleFibreTransition k := by
    funext w i
    exact (poleFibreTransition_eq_diagonal k w i).symm
  rw [← h, (poleFibreLinear k).fderiv]

def finitePoleEquation (h : ℂ) (x : PoleFibre) : ℂ :=
  scaledCubicEquation h (x 0) (x 1) (x 2) (x 3) (x 4)

def infinityPoleEquation (k : ℂ) (x : PoleFibre) : ℂ :=
  scaledCubicInfinity k (x 0) (x 1) (x 2) (x 3) (x 4)

theorem infinityPoleEquation_transition (k : ℂ) (hk : k ≠ 0) (x : PoleFibre) :
    infinityPoleEquation k x = k * finitePoleEquation k⁻¹ (poleFibreTransition k x) := by
  simpa [infinityPoleEquation, finitePoleEquation, poleFibreTransition, one_div, div_eq_mul_inv, mul_comm] using
    scaledCubicInfinity_transition k (x 0) (x 1) (x 2) (x 3) (x 4) hk

/-- The local double-pole volume, evaluated on four vertical vectors and
on a lift of the unit base vector in the infinity chart. -/
def infinityDoublePoleVolume (k : ℂ) (x : PoleFibre) (v : Fin 4 → PoleFibre) : ℂ :=
  topVolume x v / infinityPoleEquation k x ^ 2

/-- The same ordered tangent vectors evaluated in the finite chart.
The vertical part of the base lift drops out on wedging with the base differential. -/
def finiteDoublePoleVolumeOnInfinity (k : ℂ) (x : PoleFibre) (v : Fin 4 → PoleFibre) : ℂ :=
  topVolume (poleFibreTransition k x) (fun j => fderiv ℂ (poleFibreTransition k) x (v j)) *
    deriv (fun t : ℂ => t⁻¹) k / finitePoleEquation k⁻¹ (poleFibreTransition k x) ^ 2

/-- The volume factor in the paper, including the reciprocal base derivative
and the rescaling of the actual cubic equation. -/
theorem doublePoleVolume_transition (k : ℂ) (hk : k ≠ 0) (x : PoleFibre) (v : Fin 4 → PoleFibre)
    (hΘ : infinityPoleEquation k x ≠ 0) :
    finiteDoublePoleVolumeOnInfinity k x v = -k * infinityDoublePoleVolume k x v := by
  let q := finitePoleEquation k⁻¹ (poleFibreTransition k x)
  have hq : q ≠ 0 := by
    intro hq
    apply hΘ
    rw [infinityPoleEquation_transition k hk x]
    exact mul_eq_zero.mpr (Or.inr hq)
  rw [finiteDoublePoleVolumeOnInfinity, infinityDoublePoleVolume]
  simp only [poleFibreTransition_fderiv, poleFibreTransition_topVolume k hk, (hasDerivAt_inv hk).deriv,
    infinityPoleEquation_transition k hk]
  change k * topVolume x v * (-(k ^ 2)⁻¹) / q ^ 2 = -k * (topVolume x v / (k * q) ^ 2)
  field_simp [hk, hq]

/-- Equality of a double-pole form in the two frames forces its numerator
transition whenever the volume evaluation is nonzero. -/
theorem doublePoleNumerator_transition (k : ℂ) (hk : k ≠ 0) (x : PoleFibre) (v : Fin 4 → PoleFibre)
    (hΘ : infinityPoleEquation k x ≠ 0) (hvolume : topVolume x v ≠ 0) (n₀ nInf : ℂ)
    (h : n₀ * finiteDoublePoleVolumeOnInfinity k x v = nInf * infinityDoublePoleVolume k x v) :
    nInf = -k * n₀ := by
  have hΩ : infinityDoublePoleVolume k x v ≠ 0 := div_ne_zero hvolume (pow_ne_zero _ hΘ)
  apply mul_right_cancel₀ hΩ
  rw [doublePoleVolume_transition k hk x v hΘ, ← mul_assoc, mul_comm n₀] at h
  exact h.symm

/-- The chart coordinate tangents give a nonzero test for the numerator
transition at every normalized chart point off the cubic. -/
theorem doublePoleNumerator_transition_on_chart (k : ℂ) (hk : k ≠ 0) (x : PoleFibre) (i : Fin 5)
    (hi : x i = 1) (hΘ : infinityPoleEquation k x ≠ 0) (n₀ nInf : ℂ)
    (h : n₀ * finiteDoublePoleVolumeOnInfinity k x (fun j => Pi.single (i.succAbove j) 1) =
      nInf * infinityDoublePoleVolume k x (fun j => Pi.single (i.succAbove j) 1)) : nInf = -k * n₀ := by
  refine doublePoleNumerator_transition k hk x _ hΘ ?_ n₀ nInf h
  rw [topVolume_coordinateTangents x i hi]
  exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)

private def coverSignDiagonal : PoleFibre := ![1, 1, 1, 1, -1]

private theorem coverSign_eq_diagonal (x : PoleFibre) (i : Fin 5) :
    HolomorphicPoleCharts.coverSign x i = coverSignDiagonal i * x i := by
  fin_cases i <;> simp [HolomorphicPoleCharts.coverSign, coverSignDiagonal]

private theorem coverSign_topVolume (x : PoleFibre) (v : Fin 4 → PoleFibre) :
    topVolume (HolomorphicPoleCharts.coverSign x) (fun j => HolomorphicPoleCharts.coverSign (v j)) =
      -topVolume x v := by
  have hprod : (∏ i, coverSignDiagonal i) = -1 := by simp [coverSignDiagonal, Fin.prod_univ_succ]
  simpa only [← coverSign_eq_diagonal, hprod, neg_one_mul] using topVolume_diagonal_mul coverSignDiagonal x v

/-- The involution fixes the cubic equation and negates the local
double-pole volume, so the odd form has an invariant numerator. -/
theorem oddDoublePoleNumerator_invariant (k : ℂ) (x : PoleFibre) (v : Fin 4 → PoleFibre)
    (hΘ : infinityPoleEquation k x ≠ 0) (hvolume : topVolume x v ≠ 0) (n nSign : ℂ)
    (h : nSign * infinityDoublePoleVolume k (HolomorphicPoleCharts.coverSign x)
      (fun j => HolomorphicPoleCharts.coverSign (v j)) = -(n * infinityDoublePoleVolume k x v)) : nSign = n := by
  have heq : infinityPoleEquation k (HolomorphicPoleCharts.coverSign x) = infinityPoleEquation k x := by
    simp [infinityPoleEquation, scaledCubicInfinity, HolomorphicPoleCharts.coverSign]
  have hvol : infinityDoublePoleVolume k (HolomorphicPoleCharts.coverSign x)
      (fun j => HolomorphicPoleCharts.coverSign (v j)) = -infinityDoublePoleVolume k x v := by
    rw [infinityDoublePoleVolume, coverSign_topVolume, heq, neg_div, infinityDoublePoleVolume]
  have hΩ : infinityDoublePoleVolume k x v ≠ 0 := div_ne_zero hvolume (pow_ne_zero _ hΘ)
  apply mul_right_cancel₀ hΩ
  rw [hvol, mul_neg, neg_inj] at h
  exact h

#print axioms poleFibreTransition_fderiv
#print axioms doublePoleVolume_transition
#print axioms doublePoleNumerator_transition
#print axioms doublePoleNumerator_transition_on_chart
#print axioms oddDoublePoleNumerator_invariant

end

end Mumford.Cubic
