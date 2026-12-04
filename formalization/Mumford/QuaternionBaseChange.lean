import Mumford.QuaternionSplit
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # Scalar extension of the quaternion algebra at a field embedding -/

namespace Mumford.QuaternionSplit

open Module
open scoped Quaternion TensorProduct

noncomputable section

variable {F L : Type*} [Field F] [Field L] [Algebra F L]

abbrev ExtendedQuaternion (a b : F) := ℍ[L, algebraMap F L a, algebraMap F L b]

def quaternionCoefficientMap (a b : F) : ℍ[F,a,b] →ₐ[F] ExtendedQuaternion (L := L) a b where
  toFun x := ⟨algebraMap F L x.re, algebraMap F L x.imI, algebraMap F L x.imJ, algebraMap F L x.imK⟩
  map_one' := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp
  map_mul' x y := by ext <;> simp [QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
    QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul]
  commutes' r := by
    change _ = algebraMap L (ExtendedQuaternion (L := L) a b) (algebraMap F L r)
    ext <;> simp [QuaternionAlgebra.algebraMap_eq]

private def quaternionTensorMap (a b : F) :
    L ⊗[F] ℍ[F,a,b] →ₐ[L] ExtendedQuaternion (L := L) a b :=
  Algebra.TensorProduct.lift (Algebra.ofId L _) (quaternionCoefficientMap a b)
    (fun x y => Algebra.commutes x _)

@[simp] private theorem quaternionTensorMap_tmul (a b : F) (r : L) (q : ℍ[F,a,b]) :
    quaternionTensorMap a b (r ⊗ₜ[F] q) = r • quaternionCoefficientMap (L := L) a b q := by
  change algebraMap L (ExtendedQuaternion (L := L) a b) r * quaternionCoefficientMap a b q = _
  exact (Algebra.smul_def _ _).symm

/-- Base change of the original quaternion algebra applies the embedding to
both defining parameters. Its inverse is obtained from the four quaternion coordinates. -/
def quaternionBaseChange (a b : F) :
    (L ⊗[F] ℍ[F,a,b]) ≃ₐ[L] ExtendedQuaternion (L := L) a b := by
  have hs : Function.Surjective (quaternionTensorMap (L := L) a b) := by
    rintro ⟨x, y, z, w⟩
    refine ⟨x ⊗ₜ[F] (1 : ℍ[F,a,b]) + y ⊗ₜ[F] (⟨0, 1, 0, 0⟩ : ℍ[F,a,b]) +
      z ⊗ₜ[F] (⟨0, 0, 1, 0⟩ : ℍ[F,a,b]) + w ⊗ₜ[F] (⟨0, 0, 0, 1⟩ : ℍ[F,a,b]), ?_⟩
    simp only [map_add, quaternionTensorMap_tmul]
    ext <;> simp [quaternionCoefficientMap]
  have hd : finrank L (L ⊗[F] ℍ[F,a,b]) = finrank L (ExtendedQuaternion (L := L) a b) := by
    simp [Module.finrank_baseChange, QuaternionAlgebra.finrank_eq_four]
  exact AlgEquiv.ofBijective (quaternionTensorMap a b)
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mpr hs, hs⟩

theorem quaternionBaseChange_tmul (a b : F) (r : L) (q : ℍ[F,a,b]) :
    quaternionBaseChange a b (r ⊗ₜ[F] q) = r • quaternionCoefficientMap (L := L) a b q :=
  quaternionTensorMap_tmul a b r q

private def changeFirstParameter {a a' b : L} (h : a = a') : ℍ[L,a,b] ≃ₐ[L] ℍ[L,a',b] :=
  h ▸ AlgEquiv.refl

private theorem changeFirstParameter_apply {a a' b : L} (h : a = a') (x : ℍ[L,a,b]) :
    changeFirstParameter h x = ⟨x.re, x.imI, x.imJ, x.imK⟩ := by
  subst a'
  cases x
  rfl

/-- When the embedded first parameter has a specified square root, the
actual scalar extension carries the usual two-dimensional standard. -/
def splitScalarExtension [CharZero L] (a b : F) (r : L) (hr : r ≠ 0) (hb : b ≠ 0)
    (hroot : algebraMap F L a = r ^ 2) : (L ⊗[F] ℍ[F,a,b]) ≃ₐ[L] Matrix (Fin 2) (Fin 2) L :=
  ((quaternionBaseChange a b).trans (changeFirstParameter hroot)).trans
    (splitEquiv r (algebraMap F L b) hr ((map_ne_zero (algebraMap F L)).2 hb))

theorem splitScalarExtension_tmul [CharZero L] (a b : F) (r : L) (hr : r ≠ 0) (hb : b ≠ 0)
    (hroot : algebraMap F L a = r ^ 2) (s : L) (q : ℍ[F,a,b]) :
    splitScalarExtension a b r hr hb hroot (s ⊗ₜ[F] q) = s • splitMap r (algebraMap F L b)
      (⟨algebraMap F L q.re, algebraMap F L q.imI, algebraMap F L q.imJ, algebraMap F L q.imK⟩) := by
  simp only [splitScalarExtension, AlgEquiv.trans_apply, quaternionBaseChange_tmul, map_smul]
  rw [changeFirstParameter_apply]
  rfl

#print axioms quaternionBaseChange
#print axioms quaternionBaseChange_tmul
#print axioms splitScalarExtension_tmul

end

end Mumford.QuaternionSplit
