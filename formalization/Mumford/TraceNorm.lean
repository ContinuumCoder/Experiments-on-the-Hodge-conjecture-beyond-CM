import Mathlib.FieldTheory.LinearDisjoint
import Mathlib.RingTheory.Discriminant
import Mathlib.RingTheory.Norm.Basic
import Mathlib.Tactic

/-!
# The determinant calculation in Section 3

The basis is a basis of the cubic field over the ground field. The matrix of the
trace Hermitian line, after restriction to this basis of rational elements, is the
matrix of the weighted trace pairing. The two diagonal blocks are the lines with
weights t and −t·b, as in the trace of the binary form in the manuscript.
-/

open Module Matrix
open scoped Matrix

set_option autoImplicit false

namespace Mumford.TraceNorm

section Trace

variable {k F ι : Type*} [Field k] [Field F] [Algebra k F]
  [Fintype ι] [DecidableEq ι]

/-- The matrix with entries Tr(u·eᵢ·eⱼ). -/
noncomputable def weightedTraceMatrix (e : Basis ι k F) (u : F) : Matrix ι ι k :=
  Matrix.of fun i j => Algebra.trace k F (u * e i * e j)

/-- Column by column, the weighted trace matrix is the trace-pairing matrix
times the matrix of multiplication by the weight. -/
theorem weightedTraceMatrix_eq_mul (e : Basis ι k F) (u : F) :
    weightedTraceMatrix e u = Algebra.traceMatrix k e * Algebra.leftMulMatrix e u := by
  ext i j
  have columnEntry (a : ι) :
      Algebra.leftMulMatrix e u a j = e.equivFun (u * e j) a := by
    rw [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply]
    rfl
  change Algebra.trace k F (u * e i * e j) = _
  calc
    Algebra.trace k F (u * e i * e j) =
        Algebra.trace k F ((u * e j) * e i) := by
          rw [mul_right_comm]
    _ = (Algebra.traceMatrix k e *ᵥ e.equivFun (u * e j)) i :=
      (congrFun (Algebra.traceMatrix_of_basis_mulVec e (u * e j)) i).symm
    _ = (Algebra.traceMatrix k e * Algebra.leftMulMatrix e u) i j := by
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, columnEntry]

theorem det_weightedTraceMatrix (e : Basis ι k F) (u : F) :
    (weightedTraceMatrix e u).det = Algebra.discr k e * Algebra.norm k u := by
  rw [weightedTraceMatrix_eq_mul, Matrix.det_mul, Algebra.discr_def,
    ← Algebra.norm_eq_matrix_det]

end Trace

section DegreeThree

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- The trace matrix of the scaled binary form t⟨1,−b⟩. -/
noncomputable def binaryTraceMatrix (e : Basis (Fin 3) k F) (t b : F) :
    Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) k :=
  Matrix.fromBlocks (weightedTraceMatrix e t) 0 0 (weightedTraceMatrix e (t * -b))

theorem det_binaryTraceMatrix (e : Basis (Fin 3) k F) (t b : F) :
    (binaryTraceMatrix e t b).det =
      (Algebra.discr k e * Algebra.norm k t)^2 * (-Algebra.norm k b) := by
  have hneg : Algebra.norm k (-b) = -Algebra.norm k b := by
    rw [show -b = algebraMap k F (-1) * b by simp, map_mul,
      Algebra.norm_algebraMap_of_basis e]
    norm_num
  rw [binaryTraceMatrix, Matrix.det_fromBlocks_zero₂₁, det_weightedTraceMatrix,
    det_weightedTraceMatrix, map_mul, hneg]
  ring

end DegreeThree

section Compositum

variable {k E : Type*} [Field k] [Field E] [Algebra k E] [FiniteDimensional k E]

/-- In the extended cubic basis, each entry of the weighted trace pairing over
the quadratic field is the image of its entry over the ground field. -/
theorem weightedTraceMatrix_compositum (K F : IntermediateField k E)
    (hdisj : K.LinearDisjoint F) (hgen : K ⊔ F = ⊤) (e : Basis (Fin 3) k F) (u : F) :
    weightedTraceMatrix (hdisj.basisOfBasisRight
        (by simpa [IntermediateField.sup_toSubalgebra_of_isAlgebraic_right]
          using congrArg IntermediateField.toSubalgebra hgen) e) (algebraMap F E u) =
      (weightedTraceMatrix e u).map (algebraMap k K) := by
  apply Matrix.ext
  intro i j
  simp only [weightedTraceMatrix, Matrix.of_apply, Matrix.map_apply,
    IntermediateField.LinearDisjoint.basisOfBasisRight_apply, ← map_mul]
  exact hdisj.trace_algebraMap hgen _

/-- The cubic basis extends to the compositum because degrees two and three
are coprime. -/
noncomputable def compositumCubicBasis (K F : IntermediateField k E)
    (hgen : K ⊔ F = ⊤) (quadratic : Basis (Fin 2) k K) (e : Basis (Fin 3) k F) :
    Basis (Fin 3) K E :=
  let hdisj : K.LinearDisjoint F := IntermediateField.LinearDisjoint.of_finrank_coprime
    (by rw [Module.finrank_eq_card_basis quadratic, Module.finrank_eq_card_basis e]; decide)
  hdisj.basisOfBasisRight
    (by simpa [IntermediateField.sup_toSubalgebra_of_isAlgebraic_right]
      using congrArg IntermediateField.toSubalgebra hgen) e

/-- The actual determinant over the quadratic field of the traced binary form.
The compositum hypothesis and the coprime degrees supply the extended basis. -/
theorem det_binaryTraceMatrix_compositum (K F : IntermediateField k E)
    (hgen : K ⊔ F = ⊤) (quadratic : Basis (Fin 2) k K) (e : Basis (Fin 3) k F) (t b : F) :
    (binaryTraceMatrix (compositumCubicBasis K F hgen quadratic e)
      (algebraMap F E t) (algebraMap F E b)).det =
      algebraMap k K ((Algebra.discr k e * Algebra.norm k t)^2 * (-Algebra.norm k b)) := by
  unfold compositumCubicBasis
  rw [binaryTraceMatrix, Matrix.det_fromBlocks_zero₂₁]
  rw [← map_neg, ← map_mul, weightedTraceMatrix_compositum _ _ _ hgen,
    weightedTraceMatrix_compositum _ _ _ hgen]
  change ((algebraMap k K).mapMatrix (weightedTraceMatrix e t)).det *
      ((algebraMap k K).mapMatrix (weightedTraceMatrix e (t * -b))).det = _
  rw [← RingHom.map_det, ← RingHom.map_det, ← map_mul]
  exact congrArg (algebraMap k K) (by
    simpa only [binaryTraceMatrix, Matrix.det_fromBlocks_zero₂₁] using
      det_binaryTraceMatrix e t b)

end Compositum

section NormClass

variable {k F K : Type*} [Field k] [Field F] [Field K] [Algebra k F] [Algebra k K]

/-- Norm-class equivalence after the determinant calculation. The nonvanishing
hypothesis is the discriminant-times-scale factor in the displayed determinant.
The quaternion corestriction is a separate input in the manuscript. -/
theorem neg_det_binaryTraceMatrix_is_norm_iff
    (e : Basis (Fin 3) k F) (quadratic : Basis (Fin 2) k K) (t b : F)
    (hne : Algebra.discr k e * Algebra.norm k t ≠ 0) :
    (∃ z : K, z ≠ 0 ∧ Algebra.norm k z = -(binaryTraceMatrix e t b).det) ↔
      (∃ z : K, z ≠ 0 ∧ Algebra.norm k z = Algebra.norm k b) := by
  let c := Algebra.discr k e * Algebra.norm k t
  let a : K := algebraMap k K c
  have ha : a ≠ 0 := by
    intro h
    exact hne ((algebraMap k K).injective (h.trans (map_zero _).symm))
  have hn : Algebra.norm k a = c^2 := by
    dsimp [a]
    rw [Algebra.norm_algebraMap_of_basis quadratic]
    simp
  have hdet : -(binaryTraceMatrix e t b).det = c^2 * Algebra.norm k b := by
    rw [det_binaryTraceMatrix]
    dsimp [c]
    ring
  constructor
  · rintro ⟨z, hz, he⟩
    refine ⟨a⁻¹ * z, mul_ne_zero (inv_ne_zero ha) hz, ?_⟩
    have hc : Algebra.norm k a⁻¹ * c^2 = 1 := by
      rw [← hn, ← map_mul, inv_mul_cancel₀ ha, map_one]
    rw [map_mul, he, hdet, ← mul_assoc, hc, one_mul]
  · rintro ⟨z, hz, he⟩
    refine ⟨a * z, mul_ne_zero ha hz, ?_⟩
    rw [map_mul, hn, he, hdet]

/-- The scale of the binary form is nonzero, and the cubic field is separable. -/
theorem neg_det_binaryTraceMatrix_is_norm_iff_of_separable
    [Algebra.IsSeparable k F]
    (e : Basis (Fin 3) k F) (quadratic : Basis (Fin 2) k K) (t b : F)
    (ht : t ≠ 0) :
    (∃ z : K, z ≠ 0 ∧ Algebra.norm k z = -(binaryTraceMatrix e t b).det) ↔
      (∃ z : K, z ≠ 0 ∧ Algebra.norm k z = Algebra.norm k b) := by
  let := Module.Finite.of_basis e
  apply neg_det_binaryTraceMatrix_is_norm_iff e quadratic t b
  exact mul_ne_zero (Algebra.discr_not_zero_of_basis k e)
    ((Algebra.norm_ne_zero_iff_of_basis e).2 ht)

end NormClass

section CompositumNorm

variable {k E : Type*} [Field k] [Field E] [Algebra k E] [FiniteDimensional k E]

/-- The negative determinant over the quadratic field is a quadratic norm if
and only if the norm of the quaternion parameter from the cubic field is. -/
theorem neg_det_compositum_is_norm_iff (K F : IntermediateField k E) [Algebra.IsSeparable k F]
    (hgen : K ⊔ F = ⊤) (quadratic : Basis (Fin 2) k K) (e : Basis (Fin 3) k F) (t b : F)
    (ht : t ≠ 0) :
    (∃ z : K, z ≠ 0 ∧ algebraMap k K (Algebra.norm k z) =
        -(binaryTraceMatrix (compositumCubicBasis K F hgen quadratic e)
          (algebraMap F E t) (algebraMap F E b)).det) ↔
      (∃ z : K, z ≠ 0 ∧ Algebra.norm k z = Algebra.norm k b) := by
  rw [det_binaryTraceMatrix_compositum, ← det_binaryTraceMatrix e, ← map_neg]
  simp only [(algebraMap k K).injective.eq_iff]
  exact neg_det_binaryTraceMatrix_is_norm_iff_of_separable e quadratic t b ht

end CompositumNorm

end Mumford.TraceNorm
