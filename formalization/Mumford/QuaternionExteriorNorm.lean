import Mumford.QuaternionOrientationLine
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! # The exterior norm in the four rational sectors of the cubic tensor -/

namespace Mumford.QuaternionSector

open Matrix Module Mumford.QuaternionTensor Mumford.QuaternionTriple
open scoped Matrix

noncomputable section

set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

variable {K E L : Type*} [Field K] [Field E] [Field L] [Algebra K E] [Algebra K L]
  [FiniteDimensional K E] [Algebra.IsSeparable K E] [IsAlgClosed L]

/-- Coordinates of three elements in the chosen basis of the cubic algebra. -/
def cubicCoordinateMatrix (a : Basis (Fin 3) K E) (v : Fin 3 → E) : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun i j => a.repr (v j) i

/-- Evaluation of three elements at the three ordered embeddings. -/
def cubicEvaluationMatrix (τ : Fin 3 → E →ₐ[K] L) (v : Fin 3 → E) : Matrix (Fin 3) (Fin 3) L :=
  Matrix.of fun i j => τ i (v j)

omit [FiniteDimensional K E] [Algebra.IsSeparable K E] [IsAlgClosed L] in
theorem orientation_mul_cubicCoordinateMatrix (a : Basis (Fin 3) K E) (τ : Fin 3 → E →ₐ[K] L) (v : Fin 3 → E) :
    orientationMatrix a τ * (cubicCoordinateMatrix a v).map (algebraMap K L) = cubicEvaluationMatrix τ v := by
  ext i j
  change (∑ k : Fin 3, τ i (a k) * algebraMap K L (a.repr (v j) k)) = τ i (v j)
  have h := congrArg (τ i) (a.sum_repr (v j))
  simpa only [map_sum, Algebra.smul_def, map_mul, AlgHom.commutes, mul_comm] using h

/-- A column-replacement determinant is represented by this element for
the trace pairing of the cubic algebra. -/
def columnReplacementTrace (a : Basis (Fin 3) K E) (v : Fin 3 → E) (j : Fin 3) : E :=
  ∑ k : Fin 3, ((cubicCoordinateMatrix a v).cramer (Pi.single k 1) j) • a.traceDual k

/-- Combining the three replacement cofactors gives the (E)-valued
sector with a unique distinguished label. -/
def mixedExteriorDeterminant (a : Basis (Fin 3) K E) (u v : Fin 3 → E) : E :=
  ∑ j : Fin 3, columnReplacementTrace a u j * v j

private theorem orientation_mul_traceDual_column (a : Basis (Fin 3) K E) (τ : Fin 3 ≃ (E →ₐ[K] L))
    (i : Fin 3) :
    (orientationMatrix a τ).mulVec (fun k => τ i (a.traceDual k)) = Pi.single i 1 := by
  funext l
  change (∑ k : Fin 3, τ l (a k) * τ i (a.traceDual k)) = (Pi.single i (1 : L) : Fin 3 → L) l
  have h := Mumford.SeparabilityTensor.separabilityTensor_evaluate a (τ l) (τ i)
  simpa [Mumford.SeparabilityTensor.separabilityTensor, τ.injective.eq_iff, Pi.single_apply] using h

private theorem map_cramer_standard (f : K →+* L) (C : Matrix (Fin 3) (Fin 3) K) (k j : Fin 3) :
    f (C.cramer (Pi.single k 1) j) = (C.map f).cramer (Pi.single k 1) j := by
  rw [cramer_apply, cramer_apply, RingHom.map_det]
  congr 1
  ext r s
  change f (C.updateCol j (Pi.single k 1) r s) = ((C.map f).updateCol j (Pi.single k 1)) r s
  by_cases hs : s = j
  · subst s
    simp only [Matrix.map_apply, updateCol_self]
    simp [Pi.single_apply]
  · simp only [Matrix.map_apply, updateCol_ne hs]

/-- The trace-dual cofactor interpolates the normalized row evaluation
at each of the three embeddings. -/
theorem orientation_mul_columnReplacementTrace (a : Basis (Fin 3) K E)
    (τ : Fin 3 ≃ (E →ₐ[K] L)) (u : Fin 3 → E) (i j : Fin 3) :
    (orientationMatrix a τ).det * τ i (columnReplacementTrace a u j) =
      (cubicEvaluationMatrix τ u).cramer (Pi.single i 1) j := by
  let A := orientationMatrix a τ
  let C := (cubicCoordinateMatrix a u).map (algebraMap K L)
  let v : Fin 3 → L := fun k => τ i (a.traceDual k)
  have hV : ∑ k : Fin 3, v k • Pi.single k (1 : L) = v := by
    funext l
    simp [Pi.single_apply, mul_ite]
  have hlinear : τ i (columnReplacementTrace a u j) = C.cramer v j := by
    simp only [columnReplacementTrace, map_sum, Algebra.smul_def, map_mul, AlgHom.commutes,
      map_cramer_standard, C]
    change (∑ k : Fin 3, C.cramer (Pi.single k 1) j * v k) = C.cramer v j
    conv_rhs => rw [← hV]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  rw [hlinear, ← orientation_mul_cubicCoordinateMatrix a τ u]
  change A.det * C.cramer v j = (A * C).cramer (Pi.single i 1) j
  rw [cramer_apply, cramer_apply, ← orientation_mul_traceDual_column a τ i]
  change A.det * (C.updateCol j v).det = ((A * C).updateCol j (A.mulVec v)).det
  rw [← mul_updateCol, det_mul]

private theorem determinant_updateRow_eq_cramer_sum (X : Matrix (Fin 3) (Fin 3) L) (i : Fin 3) (v : Fin 3 → L) :
    (X.updateRow i v).det = ∑ j : Fin 3, X.cramer (Pi.single i 1) j * v j := by
  rw [← cramer_transpose_apply, cramer_eq_adjugate_mulVec, ← adjugate_transpose]
  change (∑ j : Fin 3, X.adjugate j i * v j) = _
  apply Finset.sum_congr rfl
  intro j _
  simp only [cramer_eq_adjugate_mulVec,mulVec_single,MulOpposite.op_one,one_smul,col_apply]

/-- The mixed determinant is the row replacement determinant divided by
the orientation determinant, with no additional field descent choices. -/
theorem orientation_mul_mixedExteriorDeterminant (a : Basis (Fin 3) K E)
    (τ : Fin 3 ≃ (E →ₐ[K] L)) (u v : Fin 3 → E) (i : Fin 3) :
    (orientationMatrix a τ).det * τ i (mixedExteriorDeterminant a u v) =
      ((cubicEvaluationMatrix τ u).updateRow i (τ i ∘ v)).det := by
  rw [mixedExteriorDeterminant, map_sum, Finset.mul_sum, determinant_updateRow_eq_cramer_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_mul, ← mul_assoc, orientation_mul_columnReplacementTrace]
  rfl

/-- The (K,E,E,K) coordinates of the exterior norm in the rational
cubic tensor representation. -/
def cubicExteriorNorm (a : Basis (Fin 3) K E) (v : Fin 3 → E × E) : TensorModule K E :=
  let u₀ := fun j => (v j).1
  let u₁ := fun j => (v j).2
  ((cubicCoordinateMatrix a u₀).det, mixedExteriorDeterminant a u₀ u₁,
    mixedExteriorDeterminant a u₁ u₀, (cubicCoordinateMatrix a u₁).det)

def binaryEvaluationMatrix (τ : Fin 3 → E →ₐ[K] L) (w : Word) (v : Fin 3 → E × E) : Matrix (Fin 3) (Fin 3) L :=
  Matrix.of fun i j => τ i (if w i = 0 then (v j).1 else (v j).2)

private theorem orientation_mul_coordinateDet (a : Basis (Fin 3) K E) (τ : Fin 3 → E →ₐ[K] L)
    (u : Fin 3 → E) : (orientationMatrix a τ).det * algebraMap K L (cubicCoordinateMatrix a u).det =
      (cubicEvaluationMatrix τ u).det := by
  rw [RingHom.map_det, ← det_mul]
  exact congrArg Matrix.det (orientation_mul_cubicCoordinateMatrix a τ u)

private theorem binaryEvaluationMatrix_oneMinority (τ : Fin 3 → E →ₐ[K] L) (v : Fin 3 → E × E) (i : Fin 3) :
    binaryEvaluationMatrix τ (fun j => if j = i then 1 else 0) v =
      (cubicEvaluationMatrix τ (fun j => (v j).1)).updateRow i (fun j => τ i (v j).2) := by
  ext l j
  by_cases h : l = i
  · subst l
    simp [binaryEvaluationMatrix]
  · simp [binaryEvaluationMatrix, cubicEvaluationMatrix, h]

private theorem binaryEvaluationMatrix_zeroMinority (τ : Fin 3 → E →ₐ[K] L) (v : Fin 3 → E × E) (i : Fin 3) :
    binaryEvaluationMatrix τ (fun j => if j = i then 0 else 1) v =
      (cubicEvaluationMatrix τ (fun j => (v j).2)).updateRow i (fun j => τ i (v j).1) := by
  ext l j
  by_cases h : l = i
  · subst l
    simp [binaryEvaluationMatrix]
  · simp [binaryEvaluationMatrix, cubicEvaluationMatrix, h]

/-- Each of the eight marked coordinates of the exterior norm is the
corresponding split determinant with the common orientation denominator. -/
theorem sectorCoordinates_cubicExteriorNorm (a : Basis (Fin 3) K E) (τ : Fin 3 ≃ (E →ₐ[K] L))
    (v : Fin 3 → E × E) (w : Word) :
    (orientationMatrix a τ).det * sectorCoordinates τ (cubicExteriorNorm a v) w =
      (binaryEvaluationMatrix τ w v).det := by
  obtain ⟨i, rfl⟩ := wordEquiv.surjective w
  rw [show wordEquiv i = words i from rfl, sectorCoordinates_words]
  fin_cases i
  · change _ = (binaryEvaluationMatrix τ (words 0) v).det
    rw [show words 0 = (fun _ => 0) by decide]
    exact orientation_mul_coordinateDet a τ (fun j => (v j).1)
  · change _ = (binaryEvaluationMatrix τ (words 1) v).det
    rw [show words 1 = (fun j => if j = 0 then (1 : Fin 2) else 0) by decide,
      binaryEvaluationMatrix_oneMinority]
    exact orientation_mul_mixedExteriorDeterminant a τ (fun j => (v j).1) (fun j => (v j).2) 0
  · change _ = (binaryEvaluationMatrix τ (words 2) v).det
    rw [show words 2 = (fun j => if j = 1 then (1 : Fin 2) else 0) by decide,
      binaryEvaluationMatrix_oneMinority]
    exact orientation_mul_mixedExteriorDeterminant a τ (fun j => (v j).1) (fun j => (v j).2) 1
  · change _ = (binaryEvaluationMatrix τ (words 3) v).det
    rw [show words 3 = (fun j => if j = 2 then (1 : Fin 2) else 0) by decide,
      binaryEvaluationMatrix_oneMinority]
    exact orientation_mul_mixedExteriorDeterminant a τ (fun j => (v j).1) (fun j => (v j).2) 2
  · change _ = (binaryEvaluationMatrix τ (words 4) v).det
    rw [show words 4 = (fun j => if j = 2 then (0 : Fin 2) else 1) by decide,
      binaryEvaluationMatrix_zeroMinority]
    exact orientation_mul_mixedExteriorDeterminant a τ (fun j => (v j).2) (fun j => (v j).1) 2
  · change _ = (binaryEvaluationMatrix τ (words 5) v).det
    rw [show words 5 = (fun j => if j = 1 then (0 : Fin 2) else 1) by decide,
      binaryEvaluationMatrix_zeroMinority]
    exact orientation_mul_mixedExteriorDeterminant a τ (fun j => (v j).2) (fun j => (v j).1) 1
  · change _ = (binaryEvaluationMatrix τ (words 6) v).det
    rw [show words 6 = (fun j => if j = 0 then (0 : Fin 2) else 1) by decide,
      binaryEvaluationMatrix_zeroMinority]
    exact orientation_mul_mixedExteriorDeterminant a τ (fun j => (v j).2) (fun j => (v j).1) 0
  · change _ = (binaryEvaluationMatrix τ (words 7) v).det
    rw [show words 7 = (fun _ => 1) by decide]
    exact orientation_mul_coordinateDet a τ (fun j => (v j).2)

/-- The determinant of the three projected columns times the two line
entries is multilinear in the five distinct arguments. -/
def determinantWithTwoLines {V : Fin 5 → Type*} [∀ i, AddCommMonoid (V i)] [∀ i, Module L (V i)]
    (col : ∀ j : Fin 3, V (j.castAdd 2) →ₗ[L] (Fin 3 → L))
    (line : ∀ j : Fin 2, V (j.natAdd 3) →ₗ[L] L) : MultilinearMap (RingHom.id L) V L :=
  ∑ π : Equiv.Perm (Fin 3), π.sign • (MultilinearMap.mkPiAlgebra L (Fin 5) L).compLinearMap
    (fun i => Fin.addCases (m := 3) (n := 2) (motive := fun j => V j →ₗ[L] L)
      (fun j : Fin 3 => (LinearMap.proj (π j)).comp (col j)) line i)

theorem determinantWithTwoLines_apply {V : Fin 5 → Type*} [∀ i, AddCommMonoid (V i)] [∀ i, Module L (V i)]
    (col : ∀ j : Fin 3, V (j.castAdd 2) →ₗ[L] (Fin 3 → L))
    (line : ∀ j : Fin 2, V (j.natAdd 3) →ₗ[L] L) (v : ∀ j, V j) :
    determinantWithTwoLines col line v =
      (Matrix.of fun i j => col j (v (j.castAdd 2)) i).det * ∏ j : Fin 2, line j (v (j.natAdd 3)) := by
  simp only [determinantWithTwoLines, _root_.sum_apply, _root_.smul_apply,
    MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply, Fin.prod_univ_add (a := 3) (b := 2),
    Fin.addCases_left, Fin.addCases_right, LinearMap.comp_apply, LinearMap.proj_apply,
    det_apply, Matrix.of_apply, Finset.sum_mul, Units.smul_def]
  apply Finset.sum_congr rfl
  intro π _
  simp only [← Int.cast_smul_eq_zsmul L, smul_eq_mul, mul_assoc]

#print axioms orientation_mul_columnReplacementTrace
#print axioms orientation_mul_mixedExteriorDeterminant
#print axioms sectorCoordinates_cubicExteriorNorm
#print axioms determinantWithTwoLines_apply

end

end Mumford.QuaternionSector
