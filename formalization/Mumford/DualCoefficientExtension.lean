import Mumford.IntertwinerDescent
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Scalar extension of linear functionals -/

namespace Mumford.DualCoefficientExtension

open scoped TensorProduct

noncomputable section

open Mumford.IntertwinerDescent

variable {K V : Type*} [Field K] [Algebra ℚ K] [AddCommGroup V] [Module ℚ V]

private def extendFunctional : Module.Dual ℚ V →ₗ[ℚ] Module.Dual K (K ⊗[ℚ] V) where
  toFun f := (TensorProduct.AlgebraTensorModule.rid ℚ K K).toLinearMap.comp (f.baseChange K)
  map_add' f g := by
    rw [show (f + g).baseChange K = f.baseChange K + g.baseChange K from (LinearMap.baseChangeHom ℚ K V ℚ).map_add f g,
      LinearMap.comp_add]
  map_smul' a f := by
    rw [show (a • f).baseChange K = a • f.baseChange K from (LinearMap.baseChangeHom ℚ K V ℚ).map_smul a f]
    apply LinearMap.ext
    intro x
    exact ((TensorProduct.AlgebraTensorModule.rid ℚ K K).toLinearMap.restrictScalars ℚ).map_smul a (f.baseChange K x)

/-- Extending each functional and multiplying by its new scalar coefficient. -/
def dualCoefficientMap : K ⊗[ℚ] Module.Dual ℚ V →ₗ[K] Module.Dual K (K ⊗[ℚ] V) :=
  TensorProduct.AlgebraTensorModule.lift
    { toFun := fun a => a • extendFunctional
      map_add' := fun a b => add_smul a b _
      map_smul' := fun a b => mul_smul a b _ }

@[simp] theorem dualCoefficientMap_tmul (a b : K) (f : Module.Dual ℚ V) (v : V) :
    dualCoefficientMap (a ⊗ₜ[ℚ] f) (b ⊗ₜ[ℚ] v) = a * (b * algebraMap ℚ K (f v)) := by
  change a * (f v • b) = _
  rw [Algebra.smul_def, mul_comm (algebraMap ℚ K (f v)) b]

/-- Linear functionals remain linearly independent after scalar extension,
even for an infinite-dimensional source. -/
theorem dualCoefficientMap_injective : Function.Injective (dualCoefficientMap (K := K) (V := V)) := by
  have h (c : K →ₗ[ℚ] ℚ) (t : K ⊗[ℚ] Module.Dual ℚ V) (v : V) :
      coefficientProjection c t v = c (dualCoefficientMap t ((1 : K) ⊗ₜ[ℚ] v)) := by
    induction t using TensorProduct.inductionOn with
    | tmul a f =>
      rw [coefficientProjection_tmul, dualCoefficientMap_tmul, one_mul,
        mul_comm a (algebraMap ℚ K (f v)), ← Algebra.smul_def, map_smul]
      exact mul_comm _ _
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  intro a b he
  have hz : dualCoefficientMap (a - b) = 0 := by rw [map_sub, he, sub_self]
  apply sub_eq_zero.mp
  by_contra hn
  obtain ⟨c, hc⟩ := exists_nonzero_coefficient (a - b) hn
  apply hc
  apply LinearMap.ext
  intro v
  rw [h, hz, LinearMap.zero_apply, map_zero, LinearMap.zero_apply]

/-- Every functional on the scalar extension of a finite-dimensional space
has a finite expansion in base-changed rational coordinate functionals. -/
theorem dualCoefficientMap_surjective [Module.Finite ℚ V] :
    Function.Surjective (dualCoefficientMap (K := K) (V := V)) := by
  classical
  let b := Module.finBasis ℚ V
  intro f
  refine ⟨∑ j, f ((1 : K) ⊗ₜ[ℚ] b j) ⊗ₜ[ℚ] b.coord j, ?_⟩
  apply (b.baseChange K).ext
  intro j
  rw [Module.Basis.baseChange_apply, map_sum, LinearMap.sum_apply]
  simp only [dualCoefficientMap_tmul, one_mul, Module.Basis.coord_apply]
  simp [Finsupp.single_apply]

#print axioms dualCoefficientMap_injective
#print axioms dualCoefficientMap_surjective

end

end Mumford.DualCoefficientExtension
