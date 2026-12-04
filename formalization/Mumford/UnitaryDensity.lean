import Mumford.HermitianDensity
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Algebra.Module.Cardinality

/-! # Density at every Hermitian unitary matrix

A small scalar unitary rotation moves any matrix into the Cayley chart.
Along the real scalar Cayley curve, failure of the matrix chart is the
vanishing of a nonzero polynomial in the scalar. This extends the local
density calculation to the entire real unitary group.
-/

namespace Mumford.HermitianDensity

noncomputable section

open Matrix Polynomial Topology

private def scalarCayley (t : ℝ) : ℂ := (1 + Complex.I * (t : ℂ)) / (1 - Complex.I * (t : ℂ))

private theorem scalarCayley_den_ne (t : ℝ) : 1 - Complex.I * (t : ℂ) ≠ 0 := by
  intro h
  have hr := congrArg Complex.re h
  simp [Complex.mul_re] at hr

private theorem continuous_scalarCayley : Continuous scalarCayley := by
  unfold scalarCayley
  have h : Continuous (fun t : ℝ => Complex.I * (t : ℂ)) := continuous_const.mul Complex.continuous_ofReal
  exact (continuous_const.add h).div (continuous_const.sub h) scalarCayley_den_ne

private theorem scalarCayley_injective : Function.Injective scalarCayley := by
  intro x y h
  unfold scalarCayley at h
  have he := (div_eq_div_iff (scalarCayley_den_ne x) (scalarCayley_den_ne y)).mp h
  have hzero : ((2 : ℂ) * Complex.I) * ((x : ℂ) - (y : ℂ)) = 0 := by linear_combination he
  exact Complex.ofReal_injective (sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left (by simp)))

private theorem scalarCayley_unitary (t : ℝ) : star (scalarCayley t) * scalarCayley t = 1 := by
  let y := Complex.I * (t : ℂ)
  have hy : star y = -y := by simp [y, mul_comm]
  have hden : (1 - y) * (1 - y)⁻¹ = 1 := mul_inv_cancel₀ (scalarCayley_den_ne t)
  have hs : star y * (1 : ℂ) + 1 * y = 0 := by simp [hy]
  simpa [scalarCayley, div_eq_mul_inv, y] using
    UnitaryCayley.cayley_unitary (1 : ℂ) y (1 - y)⁻¹ hs hden

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def scalarChartDet (U : Matrix ι ι ℂ) : ℂ[X] :=
  ((X : ℂ[X]) • ((C : ℂ →+* ℂ[X]).mapMatrix U) + (1 : Matrix ι ι ℂ[X])).det

@[simp] private theorem scalarChartDet_eval (U : Matrix ι ι ℂ) (z : ℂ) :
    (scalarChartDet U).eval z = (z • U + 1).det := by
  let ev : ℂ[X] →+* ℂ := evalRingHom z
  change ev (scalarChartDet U) = _
  rw [scalarChartDet, RingHom.map_det, map_add, map_one]
  have he : ev.mapMatrix ((X : ℂ[X]) • ((C : ℂ →+* ℂ[X]).mapMatrix U)) = z • U := by
    apply Matrix.ext
    intro i j
    change (X * C (U i j)).eval z = z * U i j
    rw [eval_mul, eval_X, eval_C]
  rw [he]

/-- Density holds on the full group, including the matrices with `-1`
among their eigenvalues. -/
theorem unitary_in_closure {K : Type*} [Field K] [StarRing K]
    (embedding : K →+* ℂ) (hstar : ∀ a, embedding (star a) = star (embedding a))
    (hdense : DenseRange embedding) (H Hinv : Matrix ι ι K)
    (hH : star H = H) (hHi : star Hinv = Hinv) (hLR : H * Hinv = 1) (hRL : Hinv * H = 1)
    (U : Matrix ι ι ℂ) (hU : star U * embedding.mapMatrix H * U = embedding.mapMatrix H) :
    U ∈ closure (embedding.mapMatrix '' {V : Matrix ι ι K | star V * H * V = H}) := by
  let target := closure (embedding.mapMatrix '' {V : Matrix ι ι K | star V * H * V = H})
  let f (t : ℝ) := scalarCayley t • U
  let bad := scalarCayley ⁻¹' {z | (scalarChartDet U).IsRoot z}
  have hp : scalarChartDet U ≠ 0 := by
    intro h
    have h₀ := scalarChartDet_eval U 0
    rw [h] at h₀
    simp at h₀
  have hbad : bad.Finite := (finite_setOfPred_isRoot hp).preimage scalarCayley_injective.injOn
  have hDense : Dense badᶜ := hbad.countable.dense_compl ℝ
  have hC : Continuous f := continuous_scalarCayley.smul continuous_const
  have hsub : badᶜ ⊆ f ⁻¹' target := by
    intro t ht
    have hchart : IsUnit (f t + 1) := by
      apply (Matrix.isUnit_iff_isUnit_det _).mpr
      apply isUnit_iff_ne_zero.mpr
      change ¬ (scalarChartDet U).eval (scalarCayley t) = 0 at ht
      simpa [f] using ht
    apply unitary_in_closure_on_cayleyChart embedding hstar hdense H Hinv hH hHi hLR hRL (f t) _ hchart
    have hscalar : scalarCayley t * star (scalarCayley t) = 1 :=
      (mul_comm _ _).trans (scalarCayley_unitary t)
    simp only [f, star_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hscalar, one_smul, hU]
  have hall := closure_minimal hsub (isClosed_closure.preimage hC)
  have hz : (0 : ℝ) ∈ closure badᶜ := hDense 0
  simpa [f, scalarCayley, target] using hall hz

end

end Mumford.HermitianDensity
