import Mumford.CorestrictionNorm

/-! # The conjugation on the cubic tensor module

The tensor of three rank-two standards has coordinate sectors indexed by
the number of second basis vectors. The extreme sectors have rank one.
The two middle sectors are copies of the compositum, indexed by singleton
subsets and their complements after splitting. Quaternion conjugation
exchanges a subset with its complement and multiplies by the product of
the parameters in that subset.
-/

namespace Mumford.QuaternionTensor

abbrev TensorModule (K E : Type*) := K × E × E × K

section Operator

variable {k K E : Type*} [Field k] [Field K] [Field E] [Algebra k K]
  [Algebra k E] [Algebra K E]

/-- Conjugation in the empty, singleton, complement and full sectors of the
cubic tensor. Here `b` is the parameter in the compositum and `u` its norm
viewed in the quadratic field. -/
def conjugateTensor (g : K ≃ₐ[k] K) (s : E ≃ₐ[k] E)
    (hs : ∀ x : K, s (algebraMap K E x) = algebraMap K E (g x)) (b : E) (u : K) :
    TensorModule K E →ₛₗ[g.toRingHom] TensorModule K E where
  toFun w := (u * g w.2.2.2,
    (algebraMap K E u / b) * s w.2.2.1, b * s w.2.1, g w.1)
  map_add' w w' := by
    ext <;> simp [mul_add]
  map_smul' x w := by
    ext <;> simp [Algebra.smul_def, hs, mul_left_comm]

@[simp] theorem conjugateTensor_apply (g : K ≃ₐ[k] K) (s : E ≃ₐ[k] E)
    (hs : ∀ x : K, s (algebraMap K E x) = algebraMap K E (g x)) (b : E) (u : K)
    (w : TensorModule K E) :
    conjugateTensor g s hs b u w =
      (u * g w.2.2.2, (algebraMap K E u / b) * s w.2.2.1, b * s w.2.1, g w.1) := rfl

/-- Squaring the explicit tensor operator gives multiplication by the norm
parameter. The automorphism on the compositum fixes the cubic parameter. -/
theorem conjugateTensor_square (g : K ≃ₐ[k] K) (s : E ≃ₐ[k] E)
    (hs : ∀ x : K, s (algebraMap K E x) = algebraMap K E (g x))
    (hg₂ : ∀ x : K, g (g x) = x) (hs₂ : ∀ x : E, s (s x) = x)
    (b : E) (hb : b ≠ 0) (hbs : s b = b) (u : k) (w : TensorModule K E) :
    conjugateTensor g s hs b (algebraMap k K u) (conjugateTensor g s hs b (algebraMap k K u) w) =
      algebraMap k K u • w := by
  let n := algebraMap k K u
  have hleft : (algebraMap K E n / b) * b = algebraMap K E n := div_mul_cancel₀ _ hb
  have hright : b * (algebraMap K E n / b) = algebraMap K E n := by rw [mul_comm, hleft]
  change (n * g (g w.1), (algebraMap K E n / b) * s (b * s w.2.1),
    b * s ((algebraMap K E n / b) * s w.2.2.1), g (n * g w.2.2.2)) = n • w
  have hn : g n = n := g.commutes u
  ext <;> simp [Algebra.smul_def, hs, hbs, hg₂, hs₂, hn, ← mul_assoc, hleft, hright]

end Operator

section Split

open Module

variable {k F K E : Type*} [Field k] [Field F] [Field K] [Field E] [Algebra k F]
  [Algebra k K] [Algebra k E] [Algebra K E] [Algebra F E]
  [FiniteDimensional k F] [FiniteDimensional k K] [FiniteDimensional K E] [IsGalois k K]

/-- On the explicit tensor module, splitting of the commuting matrix action
forces the original cubic norm of the quaternion parameter to be a quadratic
norm. The splitting action is supplied as actual maps on the tensor module. -/
theorem norm_of_split_tensor_action
    (g : K ≃ₐ[k] K) (hg : g ≠ 1) (hK : finrank k K = 2) (hE : finrank K E = 3)
    (s : E ≃ₐ[k] E) (hs : ∀ x : K, s (algebraMap K E x) = algebraMap K E (g x))
    (hg₂ : ∀ x : K, g (g x) = x) (hs₂ : ∀ x : E, s (s x) = x)
    (hsF : ∀ x : F, s (algebraMap F E x) = algebraMap F E x) (b : F) (hb : b ≠ 0)
    (ρ : Matrix (Fin 8) (Fin 8) k →+* Module.End K (TensorModule K E))
    (commute : ∀ (M : Matrix (Fin 8) (Fin 8) k) (v : TensorModule K E),
      conjugateTensor g s hs (algebraMap F E b) (algebraMap k K (Algebra.norm k b)) (ρ M v) =
        ρ M (conjugateTensor g s hs (algebraMap F E b) (algebraMap k K (Algebra.norm k b)) v)) :
    ∃ a : K, a ≠ 0 ∧ Algebra.norm k a = Algebra.norm k b := by
  have hd : finrank K (TensorModule K E) = Fintype.card (Fin 8) := by
    simp [TensorModule, Module.finrank_prod, hE]
  exact Mumford.CorestrictionNorm.norm_of_split_matrix_action g hg hK 0 hd
    (conjugateTensor g s hs (algebraMap F E b) (algebraMap k K (Algebra.norm k b))) ρ commute
      (Algebra.norm k b) (by simpa using hb)
      (conjugateTensor_square g s hs hg₂ hs₂ (algebraMap F E b)
        ((map_ne_zero (algebraMap F E)).2 hb) (hsF b) (Algebra.norm k b))

end Split

end Mumford.QuaternionTensor
