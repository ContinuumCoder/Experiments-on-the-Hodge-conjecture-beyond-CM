import Mumford.QuadraticSemilinearDescent
import Mumford.QuaternionTensor
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! # Endomorphism descent for the quadratic quaternion operator -/

namespace Mumford.QuadraticSemilinearDescent

open Module
open scoped TensorProduct

noncomputable section

variable {k K V : Type*} [Field k] [CharZero k] [Field K] [Algebra k K]
  [AddCommGroup V] [Module K V] [Module k V] [IsScalarTower k K V]

variable (g : K ≃ₐ[k] K) (J : V →ₛₗ[g.toRingHom] V)

/-- The linear endomorphisms of the extended module that commute with the descent operator. -/
def commutingEnd : Subring (Module.End K V) where
  carrier := { f | ∀ v, J (f v) = f (J v) }
  zero_mem' := by
    intro v
    change J 0 = 0
    exact J.map_zero
  one_mem' := by intro v; rfl
  add_mem' := by
    intro f h hf hh v
    change J (f v + h v) = f (J v) + h (J v)
    rw [J.map_add, hf v, hh v]
  mul_mem' := by
    intro f h hf hh v
    change J (f (h v)) = f (h (J v))
    rw [hf, hh]
  neg_mem' := by
    intro f hf v
    change J (-(f v)) = -(f (J v))
    rw [J.map_neg, hf v]

/-- A commuting endomorphism preserves the fixed module. -/
def restrictEnd : commutingEnd g J →+* Module.End k (fixedVectors g J) where
  toFun f := ((f.val.restrictScalars k).comp (fixedVectors g J).subtype).codRestrict
    (fixedVectors g J) fun x => by
      have hx := (mem_fixedVectors g J _).1 x.property
      apply (mem_fixedVectors g J _).2
      change J (f.val x.val) = f.val x.val
      rw [f.property x.val, hx]
  map_zero' := by ext x; rfl
  map_one' := by ext x; rfl
  map_add' _ _ := by ext x; rfl
  map_mul' _ _ := by ext x; rfl

@[simp] theorem restrictEnd_apply (f : commutingEnd g J) (w : fixedVectors g J) :
    (restrictEnd g J f w).val = f.val w.val := rfl

variable [FiniteDimensional k K] [FiniteDimensional K V]

/-- Quadratic descent identifies the commuting ring with the endomorphisms of the fixed form. -/
def commutingEndEquiv (hJ : Function.Involutive J) (hK : finrank k K = 2) (a : K)
    (ha : a ≠ 0) (ha' : g a = -a) : commutingEnd g J ≃+* Module.End k (fixedVectors g J) := by
  let W := fixedVectors g J
  let e := fixedTensorEquiv g J hJ hK a ha ha'
  let p := fixedPairEquiv g J hJ a ha ha'
  have pair (v : V) : (p v).1.val + a • (p v).2.val = v := by
    rw [← fixedPairEquiv_symm_apply g J hJ a ha ha']
    exact p.symm_apply_apply v
  refine RingEquiv.ofBijective (restrictEnd g J) ⟨?_, ?_⟩
  · intro f h heq
    apply Subtype.ext
    ext v
    have hu (w : W) : f.val w.val = h.val w.val :=
      congrArg (fun A : Module.End k W => (A w).val) heq
    rw [← pair v, map_add, map_smul, hu, hu, map_add, map_smul]
  · intro f
    let F : Module.End K V := e.toLinearMap.comp ((f.baseChange K).comp e.symm.toLinearMap)
    have hF (w : W) : F w.val = (f w).val := by
      have he (wt : W) : e ((1 : K) ⊗ₜ[k] wt) = wt.val := by
        rw [fixedTensorEquiv_tmul, one_smul]
      change e (f.baseChange K (e.symm w.val)) = (f w).val
      rw [← he w, e.symm_apply_apply, LinearMap.baseChange_tmul, he]
    have commute (v : V) : J (F v) = F (J v) := by
      rw [← pair v]
      simp only [map_add, map_smul, map_smulₛₗ, hF]
      rw [(mem_fixedVectors g J _).1 (f (p v).1).property,
        (mem_fixedVectors g J _).1 (f (p v).2).property,
        (mem_fixedVectors g J _).1 (p v).1.property,
        (mem_fixedVectors g J _).1 (p v).2.property]
      simp only [hF]
    refine ⟨⟨F, commute⟩, ?_⟩
    apply LinearMap.ext
    intro w
    apply Subtype.ext
    exact hF w

/-- Scaling the conjugation by a nonzero coefficient leaves its centralizer unchanged. -/
theorem commutingEnd_smul (a : K) (ha : a ≠ 0) : commutingEnd g (a • J) = commutingEnd g J := by
  ext f
  change (∀ v, a • J (f v) = f (a • J v)) ↔ ∀ v, J (f v) = f (J v)
  simp only [map_smul]
  exact forall_congr' (fun v => smul_right_injective V ha |>.eq_iff)

/-- The centralizer of the semilinear operator is split exactly when its square parameter is a norm. -/
theorem commutingEnd_isMatrixRing_iff_norm [IsGalois k K] [Nontrivial V]
    {n : ℕ} (i : Fin n) (hV : finrank K V = n) (hg : g ≠ 1) (hK : finrank k K = 2)
    (hgg : Function.Involutive g) (u : k) (hu : u ≠ 0)
    (hSquare : ∀ v, J (J v) = algebraMap k K u • v) :
    Nonempty (commutingEnd g J ≃+* Matrix (Fin n) (Fin n) k) ↔
      ∃ a : K, a ≠ 0 ∧ Algebra.norm k a = u := by
  constructor
  · rintro ⟨e⟩
    let ρ := (commutingEnd g J).subtype.comp e.symm.toRingHom
    exact Mumford.CorestrictionNorm.norm_of_split_matrix_action g hg hK i (by simpa using hV)
      J ρ (fun M => (e.symm M).property) u hu hSquare
  · rintro ⟨a, ha, hNorm⟩
    obtain ⟨b, hb, hgb⟩ := exists_antiInvariant g hg hgg
    have hn : a * g a = algebraMap k K u := by
      rw [← hNorm, Mumford.CorestrictionNorm.norm_eq_mul_conjugate g hg hK, mul_comm]
    let J' := (a⁻¹ : K) • J
    have hJ' : Function.Involutive J' := normalizedInvolution_of_norm g J u a ha hn hSquare
    let : FiniteDimensional k V := FiniteDimensional.trans k K V
    let b₀ := Module.finBasisOfFinrankEq k (fixedVectors g J')
      ((finrank_fixedVectors g J' hJ' hK b hb hgb).trans hV)
    refine ⟨?_⟩
    exact ((RingEquiv.subringCongr (commutingEnd_smul g J a⁻¹ (inv_ne_zero ha))).symm.trans
      (commutingEndEquiv g J' hJ' hK b hb hgb)).trans (LinearMap.toMatrixAlgEquiv b₀).toRingEquiv

#print axioms commutingEndEquiv
#print axioms commutingEnd_smul
#print axioms commutingEnd_isMatrixRing_iff_norm

end

end Mumford.QuadraticSemilinearDescent

namespace Mumford.QuaternionTensor

open Module Mumford.QuadraticSemilinearDescent

/-- For the explicit cubic tensor standard, the centralizer of the quadratic
descent operator is a matrix ring if and only if the cubic norm of the
quaternion parameter is a norm from the quadratic field. -/
theorem descended_tensor_isMatrixRing_iff_norm {k F K E : Type*}
    [Field k] [CharZero k] [Field F] [Field K] [Field E]
    [Algebra k F] [Algebra k K] [Algebra k E] [Algebra K E] [Algebra F E]
    [IsScalarTower k K E] [FiniteDimensional k F] [FiniteDimensional k K]
    [FiniteDimensional K E] [IsGalois k K]
    (g : K ≃ₐ[k] K) (hg : g ≠ 1) (hK : finrank k K = 2) (hE : finrank K E = 3)
    (s : E ≃ₐ[k] E) (hs : ∀ x : K, s (algebraMap K E x) = algebraMap K E (g x))
    (hg₂ : Function.Involutive g) (hs₂ : Function.Involutive s)
    (hsF : ∀ x : F, s (algebraMap F E x) = algebraMap F E x) (b : F) (hb : b ≠ 0) :
    Nonempty (commutingEnd g (conjugateTensor g s hs (algebraMap F E b)
      (algebraMap k K (Algebra.norm k b))) ≃+* Matrix (Fin 8) (Fin 8) k) ↔
      ∃ a : K, a ≠ 0 ∧ Algebra.norm k a = Algebra.norm k b := by
  have hd : finrank K (TensorModule K E) = 8 := by
    simp [TensorModule, Module.finrank_prod, hE]
  exact commutingEnd_isMatrixRing_iff_norm g _ 0 hd hg hK hg₂ (Algebra.norm k b) (by simpa using hb)
    (conjugateTensor_square g s hs hg₂ hs₂ (algebraMap F E b)
      ((map_ne_zero (algebraMap F E)).2 hb) (hsF b) (Algebra.norm k b))

#print axioms descended_tensor_isMatrixRing_iff_norm

end Mumford.QuaternionTensor
