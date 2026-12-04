import MumfordUpstream.FiniteSplitWordBasis
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Galois.GaloisClosure
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-! # A common finite Galois field for the word basis and the cubic labels -/

namespace Mumford.HodgeCircle

open IntermediateField Module TensorProduct
open scoped TensorProduct

noncomputable section

set_option maxHeartbeats 550000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false

variable {U : Type*} [AddCommGroup U] [Module ℚ U]

/-- Enlarge an existing field of definition of the split basis to a finite
Galois field which also contains every cubic embedding. The new basis is
the scalar extension of the given basis. Its complex comparison and the
complex values of the original cubic labels agree exactly. -/
theorem exists_finite_galois_basis_with_cubic_labels
    {ι F : Type*} [Field F] [Algebra ℚ F] [FiniteDimensional ℚ F]
    (L₀ : IntermediateField ℚ ℂ) [FiniteDimensional ℚ L₀]
    (b : Basis ι L₀ (L₀ ⊗[ℚ] U)) (labels : Fin 3 ≃ (F →ₐ[ℚ] ℂ)) :
    ∃ (L : FiniteGaloisIntermediateField ℚ (algebraicClosure ℚ ℂ))
      (k : L →ₐ[ℚ] ℂ) (e : Fin 3 ≃ (F →ₐ[ℚ] L))
      (c : Basis ι L (L ⊗[ℚ] U)),
      (∀ i, k.comp (e i) = labels i) ∧
      ∀ w, extendCoefficients k U (c w) = extendCoefficients L₀.val U (b w) := by
  let A := algebraicClosure ℚ ℂ
  let j₀ : L₀ →ₐ[ℚ] A := IntermediateField.inclusion (le_algebraicClosure ℚ ℂ L₀)
  let jF (i : Fin 3) : F →ₐ[ℚ] A := (labels i).codRestrict A.toSubalgebra (fun x =>
    mem_algebraicClosure_iff'.2 ((Algebra.IsIntegral.isIntegral x).map (labels i)))
  let L : IntermediateField ℚ A :=
    normalClosure ℚ L₀ A ⊔ normalClosure ℚ F A
  let : FiniteDimensional ℚ (normalClosure ℚ L₀ A) := normalClosure.is_finiteDimensional ℚ L₀ A
  let : FiniteDimensional ℚ (normalClosure ℚ F A) := normalClosure.is_finiteDimensional ℚ F A
  let : FiniteDimensional ℚ L := by dsimp [L]; infer_instance
  let : IsGalois ℚ L := by dsimp [L]; infer_instance
  let k : L →ₐ[ℚ] ℂ := A.val.comp L.val
  let r₀ : L₀ →ₐ[ℚ] L := j₀.codRestrict L.toSubalgebra (fun x =>
    (j₀.fieldRange_le_normalClosure.trans le_sup_left) ⟨x, rfl⟩)
  let rF (i : Fin 3) : F →ₐ[ℚ] L := (jF i).codRestrict L.toSubalgebra (fun x =>
    ((jF i).fieldRange_le_normalClosure.trans le_sup_right) ⟨x, rfl⟩)
  have hr (i : Fin 3) : k.comp (rF i) = labels i := rfl
  let e : Fin 3 ≃ (F →ₐ[ℚ] L) := Equiv.ofBijective rF ⟨by
    intro i j h
    exact labels.injective ((hr i).symm.trans ((congrArg (k.comp ·) h).trans (hr j))), by
    intro f
    let i := labels.symm (k.comp f)
    refine ⟨i, ?_⟩
    apply DFunLike.ext
    intro x
    apply k.injective
    change (k.comp (rF i)) x = (k.comp f) x
    rw [hr]
    exact congrArg (fun g : F →ₐ[ℚ] ℂ => g x) (labels.apply_symm_apply _)⟩
  let : Algebra L₀ L := r₀.toRingHom.toAlgebra
  let : IsScalarTower ℚ L₀ L := IsScalarTower.of_algebraMap_eq fun x => (r₀.commutes x).symm
  let cancel := TensorProduct.AlgebraTensorModule.cancelBaseChange ℚ L₀ L L U
  let c := (b.baseChange L).map cancel
  let Lgal : FiniteGaloisIntermediateField ℚ A := ⟨L⟩
  refine ⟨Lgal, k, e, c, fun i => hr i, fun w => ?_⟩
  have hcomparison (x : L₀ ⊗[ℚ] U) :
      extendCoefficients k U (cancel (1 ⊗ₜ[L₀] x)) = extendCoefficients L₀.val U x := by
    induction x using TensorProduct.inductionOn with
    | tmul a u =>
        simp only [cancel, TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul,
          Algebra.smul_def, mul_one, extendCoefficients_tmul]
        rfl
    | add x y hx hy => simp only [tmul_add, map_add, hx, hy]
  have hc : c w = cancel (1 ⊗ₜ[L₀] b w) := by
    change cancel ((b.baseChange L) w) = _
    rw [Basis.baseChange_apply]
  change extendCoefficients k U (c w) = _
  rw [hc]
  exact hcomparison (b w)

#print axioms exists_finite_galois_basis_with_cubic_labels

end

end Mumford.HodgeCircle
