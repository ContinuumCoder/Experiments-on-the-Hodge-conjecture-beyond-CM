import Mumford.QuaternionBaseChange
import Mumford.QuaternionFactorTensor

/-! # The conjugate factors of the quaternion tensor product -/

namespace Mumford.QuaternionTriple

open QuaternionSplit
open scoped Quaternion TensorProduct

noncomputable section

variable {k F L : Type*} [Field k] [Field F] [Field L] [Algebra k F] [Algebra k L]

/-- Scalar extension along a particular embedding of the cubic field. -/
abbrev conjugateFactor (σ : F →ₐ[k] L) (a b : F) : Type _ :=
  letI : Algebra F L := σ.toRingHom.toAlgebra
  L ⊗[F] ℍ[F,a,b]

instance conjugateFactorRing (σ : F →ₐ[k] L) (a b : F) : Ring (conjugateFactor σ a b) :=
  letI : Algebra F L := σ.toRingHom.toAlgebra
  inferInstanceAs (Ring (L ⊗[F] ℍ[F,a,b]))

instance conjugateFactorAlgebra (σ : F →ₐ[k] L) (a b : F) : Algebra L (conjugateFactor σ a b) :=
  letI : Algebra F L := σ.toRingHom.toAlgebra
  inferInstanceAs (Algebra L (L ⊗[F] ℍ[F,a,b]))

def conjugateTmul (σ : F →ₐ[k] L) (a b : F) (s : L) (q : ℍ[F,a,b]) : conjugateFactor σ a b :=
  letI : Algebra F L := σ.toRingHom.toAlgebra
  s ⊗ₜ[F] q

variable [CharZero L]

def conjugateFactorEquiv (σ : F →ₐ[k] L) (a b : F) (r : L) (hr : r ≠ 0) (hb : b ≠ 0)
    (ha : σ a = r ^ 2) : conjugateFactor σ a b ≃ₐ[L] MatrixTwo L :=
  letI : Algebra F L := σ.toRingHom.toAlgebra
  splitScalarExtension a b r hr hb ha

theorem conjugateFactorEquiv_tmul (σ : F →ₐ[k] L) (a b : F) (r : L) (hr : r ≠ 0) (hb : b ≠ 0)
    (ha : σ a = r ^ 2) (s : L) (q : ℍ[F,a,b]) :
    conjugateFactorEquiv σ a b r hr hb ha (conjugateTmul σ a b s q) =
      s • splitMap r (σ b) ⟨σ q.re, σ q.imI, σ q.imJ, σ q.imK⟩ := by
  letI : Algebra F L := σ.toRingHom.toAlgebra
  exact splitScalarExtension_tmul a b r hr hb ha s q

/-- Each factor uses the scalar extension along its own embedding. -/
abbrev conjugateTensorProduct (σ : Fin 3 → F →ₐ[k] L) (a b : F) :=
  conjugateFactor (σ 0) a b ⊗[L] (conjugateFactor (σ 1) a b ⊗[L] conjugateFactor (σ 2) a b)

/-- The tensor of the three actual conjugate quaternion algebras is split in word coordinates. -/
def conjugateTensorEquiv (σ : Fin 3 → F →ₐ[k] L) (a b : F) (r : L) (hr : r ≠ 0) (hb : b ≠ 0)
    (ha : ∀ i, σ i a = r ^ 2) : conjugateTensorProduct σ a b ≃ₐ[L] Matrix Word Word L :=
  let s (i : Fin 3) := conjugateFactorEquiv (σ i) a b r hr hb (ha i)
  (Algebra.TensorProduct.congr (s 0) (Algebra.TensorProduct.congr (s 1) (s 2))).trans threeMatrixTensorEquiv

theorem conjugateTensorEquiv_tmul (σ : Fin 3 → F →ₐ[k] L) (a b : F) (r : L) (hr : r ≠ 0) (hb : b ≠ 0)
    (ha : ∀ i, σ i a = r ^ 2) (s : Fin 3 → L) (q : Fin 3 → ℍ[F,a,b]) :
    conjugateTensorEquiv σ a b r hr hb ha
      (conjugateTmul (σ 0) a b (s 0) (q 0) ⊗ₜ[L]
        (conjugateTmul (σ 1) a b (s 1) (q 1) ⊗ₜ[L] conjugateTmul (σ 2) a b (s 2) (q 2))) =
      tensorMatrix (fun i => s i • splitMap r (σ i b)
        ⟨σ i (q i).re, σ i (q i).imI, σ i (q i).imJ, σ i (q i).imK⟩) := by
  simpa [conjugateTensorEquiv, conjugateFactorEquiv_tmul] using threeMatrixTensorEquiv_tmul
    (fun i => s i • splitMap r (σ i b) ⟨σ i (q i).re, σ i (q i).imI, σ i (q i).imJ, σ i (q i).imK⟩)

#print axioms conjugateTensorEquiv_tmul

end

end Mumford.QuaternionTriple
