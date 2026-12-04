import Mumford.QuaternionTriple

/-! Coefficient and label transport on the split matrices of the cubic
quaternion standard, including the coset that changes the square root. -/

namespace Mumford.QuaternionTriple

open Matrix Mumford.QuaternionSplit

noncomputable section

variable {L : Type*} [Field L]

local notation "M₂" => Matrix (Fin 2) (Fin 2) L

private def matrixCoefficientEquiv (σ : L ≃+* L) : M₂ ≃+* M₂ where
  __ := σ.toRingHom.mapMatrix
  invFun := σ.symm.toRingHom.mapMatrix
  left_inv M := by ext i j; exact σ.symm_apply_apply (M i j)
  right_inv M := by ext i j; exact σ.apply_symm_apply (M i j)

private def conjugateByUnit (g : M₂ˣ) : M₂ ≃+* M₂ where
  toFun M := (g : M₂) * M * (↑g⁻¹ : M₂)
  invFun M := (↑g⁻¹ : M₂) * M * (g : M₂)
  left_inv M := by simp [mul_assoc]
  right_inv M := by simp [mul_assoc]
  map_mul' M N := by simp [mul_assoc]
  map_add' M N := by simp [mul_add, add_mul]

private theorem secondGenerator_det (b : L) : (secondGenerator b).det = -b := by
  simp [secondGenerator, Matrix.det_fin_two]

private theorem secondGenerator_isUnit (b : L) (hb : b ≠ 0) : IsUnit (secondGenerator b) :=
  (Matrix.isUnit_iff_isUnit_det (secondGenerator b)).2 (by simp [secondGenerator_det, hb])

/-- The matrix of the second quaternion generator is an invertible
change of basis for the square-root-changing coset. -/
def secondGeneratorUnit (b : L) (hb : b ≠ 0) : M₂ˣ :=
  (secondGenerator_isUnit b hb).unit

@[simp] theorem secondGeneratorUnit_coe (b : L) (hb : b ≠ 0) :
    (↑(secondGeneratorUnit b hb) : M₂) = secondGenerator b := by
  exact (secondGenerator_isUnit b hb).unit_spec

/-- A transported split factor, after the coefficient automorphism and
the optional change of sign of the square root. -/
def factorCoefficientTransport (σ : L ≃+* L) (g : M₂ˣ) : M₂ ≃+* M₂ :=
  (matrixCoefficientEquiv σ).trans (conjugateByUnit g)

theorem factorCoefficientTransport_mul_unit (σ : L ≃+* L) (g : M₂ˣ) (M : M₂) :
    factorCoefficientTransport σ g M * (g : M₂) = (g : M₂) * M.map σ := by
  change (g : M₂) * σ.toRingHom.mapMatrix M * (↑g⁻¹ : M₂) * (g : M₂) = _
  simp [mul_assoc]

theorem factorCoefficientTransport_scalar (σ : L ≃+* L) (g : M₂ˣ) (a : L) :
    factorCoefficientTransport σ g (algebraMap L M₂ a) = algebraMap L M₂ (σ a) := by
  have h : (algebraMap L M₂ a).map σ = algebraMap L M₂ (σ a) := by
    ext i j
    by_cases e : i = j <;> simp [Matrix.algebraMap_matrix_apply, e]
  have h' : factorCoefficientTransport σ g (algebraMap L M₂ a) * (g : M₂) =
      algebraMap L M₂ (σ a) * (g : M₂) := by
    rw [factorCoefficientTransport_mul_unit, h]
    exact (Algebra.commutes _ _).symm
  simpa [mul_assoc] using congrArg (fun M : M₂ => M * (↑g⁻¹ : M₂)) h'

/-- Entrywise conjugation followed by relabelling, with an independently
specified unit at each target label, gives the transported tensor action. -/
def coordinateCoefficientTransport (σ : L ≃+* L) (π : Equiv.Perm (Fin 3))
    (g : Fin 3 → M₂ˣ) (v : Word → L) : Word → L :=
  (tensorMatrix fun j => (g j : M₂)).mulVec (fun x => σ (v (x ∘ π)))

theorem tensorMatrix_mulVec_coefficient_relabel (σ : L ≃+* L) (π : Equiv.Perm (Fin 3))
    (M : Factors L) (v : Word → L) :
    (fun x => σ ((tensorMatrix M).mulVec v (x ∘ π))) =
      (tensorMatrix fun j => (M (π.symm j)).map σ).mulVec (fun x => σ (v (x ∘ π))) := by
  funext x
  let e : Word ≃ Word := ⟨fun y => y ∘ π, fun y => y ∘ π.symm,
    fun y => by ext i; simp, fun y => by ext i; simp⟩
  simp only [Matrix.mulVec, dotProduct, map_sum, map_mul]
  symm
  refine Fintype.sum_equiv e _ _ fun y => ?_
  change tensorMatrix (fun j => (M (π.symm j)).map σ) x y * σ (v (y ∘ π)) =
    σ (tensorMatrix M (x ∘ π) (y ∘ π)) * σ (v (y ∘ π))
  rw [show x ∘ π = reorder π x from rfl, show y ∘ π = reorder π y from rfl,
    tensorMatrix_reorder]
  simp [tensorMatrix, Matrix.map_apply, map_prod]

/-- Split matrix action under both coefficient operations used in the
quaternion descent. Take `g = 1` on the square-root-fixing coset and the
second quaternion generator at each label on the other coset. -/
theorem coordinateCoefficientTransport_mulVec (σ : L ≃+* L) (π : Equiv.Perm (Fin 3))
    (g : Fin 3 → M₂ˣ) (M : Factors L) (v : Word → L) :
    coordinateCoefficientTransport σ π g ((tensorMatrix M).mulVec v) =
      (tensorMatrix fun j => factorCoefficientTransport σ (g j) (M (π.symm j))).mulVec
        (coordinateCoefficientTransport σ π g v) := by
  unfold coordinateCoefficientTransport
  rw [tensorMatrix_mulVec_coefficient_relabel, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    tensorMatrix_mul, tensorMatrix_mul]
  congr 2
  funext j
  exact (factorCoefficientTransport_mul_unit σ (g j) (M (π.symm j))).symm

#print axioms factorCoefficientTransport_scalar
#print axioms coordinateCoefficientTransport_mulVec

end

end Mumford.QuaternionTriple
