import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Jacobian of the weighted coordinate map with one radial coordinate. -/

namespace MumfordUpstream.CubicWeightedPoleJacobian

open Matrix

noncomputable section

private abbrev E := (Fin 4 → ℂ) × ℂ

def weightedRadialMap (w : Fin 4 → ℕ) (x : E) : E :=
  (fun i => x.2 ^ w i * x.1 i, x.2)

private def ordinaryProjection (i : Fin 4) : E →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℂ (Fin 4 → ℂ) ℂ)

private abbrev radialProjection : E →L[ℂ] ℂ := ContinuousLinearMap.snd ℂ (Fin 4 → ℂ) ℂ

def weightedRadialDerivative (w : Fin 4 → ℕ) (x : E) : E →L[ℂ] E :=
  (ContinuousLinearMap.pi fun i => (x.2 ^ w i) • ordinaryProjection i +
    ((w i : ℂ) * x.2 ^ (w i - 1) * x.1 i) • radialProjection).prod radialProjection

theorem weightedRadialMap_hasFDerivAt (w : Fin 4 → ℕ) (x : E) :
    HasFDerivAt (weightedRadialMap w) (weightedRadialDerivative w x) x := by
  have h (i : Fin 4) :
      HasFDerivAt (fun y : E => y.2 ^ w i * y.1 i)
        ((x.2 ^ w i) • ordinaryProjection i +
          ((w i : ℂ) * x.2 ^ (w i - 1) * x.1 i) • radialProjection) x := by
    have hD := (radialProjection.hasFDerivAt (x := x)).pow (w i)
    have hD' := hD.mul ((ordinaryProjection i).hasFDerivAt (x := x))
    convert hD' using 1
    · rfl
    · apply ContinuousLinearMap.ext
      intro v
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ordinaryProjection,
        radialProjection, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, nsmul_eq_mul, smul_eq_mul]
      have hs (z : E) : (ContinuousLinearMap.snd ℂ (Fin 4 → ℂ) ℂ) z = z.2 := rfl
      have hf (z : E) : (ContinuousLinearMap.fst ℂ (Fin 4 → ℂ) ℂ) z i = z.1 i := rfl
      simp only [hs, hf]
      ring
  have hf : HasFDerivAt (fun (y : E) i => y.2 ^ w i * y.1 i)
      (ContinuousLinearMap.pi fun i => (x.2 ^ w i) • ordinaryProjection i +
        ((w i : ℂ) * x.2 ^ (w i - 1) * x.1 i) • radialProjection) x := hasFDerivAt_pi.mpr h
  exact hf.prodMk radialProjection.hasFDerivAt

private def coordinate (j : Fin 4 ⊕ Unit) (x : E) : ℂ :=
  j.elim (fun i => x.1 i) (fun _ => x.2)

private def coordinateVector (j : Fin 4 ⊕ Unit) : E :=
  j.elim (fun i => (Pi.single i 1, 0)) (fun _ => (0, 1))

def weightedRadialJacobianMatrix (w : Fin 4 → ℕ) (x : E) : Matrix (Fin 4 ⊕ Unit) (Fin 4 ⊕ Unit) ℂ :=
  Matrix.of fun i j => coordinate i (fderiv ℂ (weightedRadialMap w) x (coordinateVector j))

/-- The coordinate determinant is the radial coordinate to the sum
of the four weights. The derivatives in the radial column are kept. -/
theorem weightedRadialMap_jacobian (w : Fin 4 → ℕ) (x : E) :
    (weightedRadialJacobianMatrix w x).det = x.2 ^ ∑ i, w i := by
  unfold weightedRadialJacobianMatrix
  rw [(weightedRadialMap_hasFDerivAt w x).fderiv]
  have hmat :
      (Matrix.of fun i j : Fin 4 ⊕ Unit => coordinate i
        (weightedRadialDerivative w x (coordinateVector j))) =
      fromBlocks (diagonal fun i => x.2 ^ w i)
        (Matrix.of fun i (_ : Unit) => (w i : ℂ) * x.2 ^ (w i - 1) * x.1 i) 0 (1 : Matrix Unit Unit ℂ) := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        by_cases h : i = j <;> simp [coordinate, coordinateVector, weightedRadialDerivative,
          ordinaryProjection, radialProjection, Pi.single_apply, fromBlocks_apply₁₁, h, eq_comm]
      | inr j => simp [coordinate, coordinateVector, weightedRadialDerivative, ordinaryProjection, radialProjection,
          fromBlocks_apply₁₂]
    | inr i =>
      cases j with
      | inl j => rfl
      | inr j =>
        cases i
        cases j
        simp [coordinate, coordinateVector, weightedRadialDerivative, radialProjection, fromBlocks_apply₂₂]
  rw [hmat, det_fromBlocks_zero₂₁, det_diagonal, det_one, mul_one, Finset.prod_pow_eq_pow_sum]

theorem firstFacet_weightedRadialMap_jacobian (x : E) :
    (weightedRadialJacobianMatrix ![2,2,1,1] x).det = x.2 ^ 6 := by
  rw [weightedRadialMap_jacobian]
  norm_num [Fin.sum_univ_succ]

#print axioms firstFacet_weightedRadialMap_jacobian

end

end MumfordUpstream.CubicWeightedPoleJacobian
