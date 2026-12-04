import Mumford.QuaternionOperatorDescent

/-! # Splitting of the explicitly descended quaternion tensor algebra -/

namespace Mumford.QuaternionMatrixDescent

open Module QuaternionTriple QuaternionTensor QuaternionSector QuadraticSemilinearDescent

noncomputable section

variable {k F K E L : Type*} [Field k] [CharZero k] [Field F] [Field K] [Field E] [Field L]
  [Algebra k F] [Algebra k K] [Algebra k E] [Algebra k L] [Algebra K E] [Algebra K L] [Algebra F E]
  [IsScalarTower k K E] [IsScalarTower k K L] [FiniteDimensional k F] [Algebra.IsSeparable k F]
  [FiniteDimensional k K] [IsGalois k K] [FiniteDimensional K E] [Algebra.IsSeparable K E] [IsAlgClosed L]

/-- For the explicitly descended tensor algebra, being a split matrix
ring is equivalent to the norm condition in the original cubic parameter. -/
theorem descendedOperators_isMatrixRing_iff_norm
    (hK : finrank k K = 2) (hE : finrank K E = 3)
    (g : K ≃ₐ[k] K) (hg : g ≠ 1) (hg₂ : Function.Involutive g)
    (s : E ≃ₐ[k] E) (hs₂ : Function.Involutive s)
    (hs : ∀ x : K, s (algebraMap K E x) = algebraMap K E (g x))
    (hsF : ∀ x : F, s (algebraMap F E x) = algebraMap F E x)
    (τ : Fin 3 ≃ (E →ₐ[K] L)) (σ : Fin 3 ≃ (F →ₐ[k] L))
    (hσ : ∀ i x, τ i (algebraMap F E x) = σ i x)
    (t : L ≃+* L) (ht : ∀ x : K, algebraMap K L (g x) = t (algebraMap K L x))
    (hτ : ∀ i x, τ i (s x) = t (τ i x)) (b : F) (hb : b ≠ 0) :
    Nonempty (operators τ t (fun i => τ i (algebraMap F E b)) ≃+* Matrix (Fin 8) (Fin 8) k) ↔
      ∃ a : K, a ≠ 0 ∧ Algebra.norm k a = Algebra.norm k b := by
  let B (i : Fin 3) := τ i (algebraMap F E b)
  have hNorm : algebraMap K L (algebraMap k K (Algebra.norm k b)) = B 0 * B 1 * B 2 := by
    rw [← IsScalarTower.algebraMap_apply, Algebra.norm_eq_prod_embeddings (K := k) (E := L) b]
    simp only [B, hσ]
    calc
      _ = ∏ i, σ i b := (Equiv.prod_comp σ (fun j => j b)).symm
      _ = _ := Fin.prod_univ_three _
  let J := conjugateTensor g s hs (algebraMap F E b) (algebraMap k K (Algebra.norm k b))
  have hJ (v : TensorModule K E) : sectorCoordinates τ (J v) = quadraticOperator t B (sectorCoordinates τ v) :=
    sectorCoordinates_conjugateTensor τ g s t hs ht hτ (algebraMap F E b)
      ((map_ne_zero (algebraMap F E)).2 hb) _ hNorm v
  let e := operatorsEquivCommutingEnd τ hE g J t B hJ
  have h := descended_tensor_isMatrixRing_iff_norm g hg hK hE s hs hg₂ hs₂ hsF b hb
  constructor
  · rintro ⟨r⟩
    exact h.mp ⟨e.symm.trans r⟩
  · intro a
    obtain ⟨r⟩ := h.mpr a
    exact ⟨e.trans r⟩

#print axioms descendedOperators_isMatrixRing_iff_norm

end

end Mumford.QuaternionMatrixDescent
