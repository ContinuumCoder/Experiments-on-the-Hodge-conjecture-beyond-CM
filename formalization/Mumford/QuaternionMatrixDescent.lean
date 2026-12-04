import Mumford.QuaternionSector
import Mathlib.RingTheory.Norm.Transitivity

/-! # The matrix action in the quaternion tensor descent

An operator in the split tensor preserves the four sectors if it
restricts to their image in the split coordinates. Commuting with the
quadratic descent operator then gives the commuting matrix action over
the quadratic field needed for the norm argument in §3.
-/

namespace Mumford.QuaternionMatrixDescent

noncomputable section

open Module QuaternionTriple QuaternionTensor QuaternionSector

variable {k F K E L : Type*} [Field k] [Field F] [Field K] [Field E] [Field L]
  [Algebra k F] [Algebra k K] [Algebra k E] [Algebra k L] [Algebra K E] [Algebra K L] [Algebra F E]

abbrev SplitModule (L : Type*) := Word → L

def quadraticOperator (t : L ≃+* L) (b : Fin 3 → L) (v : SplitModule L) : SplitModule L :=
  (tensorMatrix (fun i => QuaternionSplit.secondGenerator (b i))).mulVec (fun x => t (v x))

theorem quadraticOperator_zero (t : L ≃+* L) (b : Fin 3 → L) : quadraticOperator t b 0 = 0 := by
  ext x
  simp [quadraticOperator, tensorSecondGenerator_mulVec]

theorem quadraticOperator_add (t : L ≃+* L) (b : Fin 3 → L) (v w : SplitModule L) :
    quadraticOperator t b (v + w) = quadraticOperator t b v + quadraticOperator t b w := by
  ext x
  simp [quadraticOperator, tensorSecondGenerator_mulVec, mul_add]

/-- The split operators preserving the sector image and intertwining the
specified quadratic conjugation form a subring. -/
def operators (τ : Fin 3 → E →ₐ[K] L) (t : L ≃+* L) (b : Fin 3 → L) : Subring (End L (SplitModule L)) where
  carrier := {M | (∀ v ∈ LinearMap.range (sectorCoordinateMap τ), M v ∈ LinearMap.range (sectorCoordinateMap τ)) ∧
    ∀ v, quadraticOperator t b (M v) = M (quadraticOperator t b v)}
  zero_mem' := ⟨fun _ _ => Submodule.zero_mem _, fun _ => quadraticOperator_zero t b⟩
  one_mem' := ⟨fun _ hv => hv, fun _ => rfl⟩
  add_mem' := by
    intro M N hM hN
    exact ⟨fun v hv => Submodule.add_mem _ (hM.1 v hv) (hN.1 v hv), fun v => by
      simp only [LinearMap.add_apply, quadraticOperator_add, hM.2 v, hN.2 v]⟩
  neg_mem' := by
    intro M hM
    refine ⟨fun v hv => Submodule.neg_mem _ (hM.1 v hv), fun v => ?_⟩
    change quadraticOperator t b (-(M v)) = -(M (quadraticOperator t b v))
    apply eq_neg_of_add_eq_zero_left
    rw [← hM.2 v, ← quadraticOperator_add, neg_add_cancel, quadraticOperator_zero]
  mul_mem' := by
    intro M N hM hN
    refine ⟨fun v hv => hM.1 _ (hN.1 v hv), fun v => ?_⟩
    change quadraticOperator t b (M (N v)) = M (N (quadraticOperator t b v))
    rw [hM.2, hN.2]

def restrictOperators (τ : Fin 3 → E →ₐ[K] L) (t : L ≃+* L) (b : Fin 3 → L) :
    operators τ t b →+* End K (TensorModule K E) := by
  let f := sectorCoordinateMap τ
  let e := LinearEquiv.ofInjective f (sectorCoordinates_injective τ)
  let liftM (M : operators τ t b) : End K (TensorModule K E) :=
    e.symm.toLinearMap.comp ((((M : End L (SplitModule L)).restrictScalars K).restrict M.property.1).comp e.toLinearMap)
  have lift_apply (M : operators τ t b) (v : TensorModule K E) : f (liftM M v) = M.val (f v) := by
    change (e (e.symm ⟨M.val (f v), _⟩)).val = _
    rw [e.apply_symm_apply]
  refine { toFun := liftM, map_one' := ?_, map_mul' := ?_, map_zero' := ?_, map_add' := ?_ }
  · apply LinearMap.ext
    intro v
    exact (sectorCoordinates_injective τ) (lift_apply 1 v)
  · intro M N
    apply LinearMap.ext
    intro v
    apply sectorCoordinates_injective τ
    change f (liftM (M * N) v) = f (liftM M (liftM N v))
    rw [lift_apply, lift_apply, lift_apply]
    rfl
  · apply LinearMap.ext
    intro v
    apply sectorCoordinates_injective τ
    change f (liftM 0 v) = f 0
    rw [lift_apply, map_zero]
    rfl
  · intro M N
    apply LinearMap.ext
    intro v
    apply sectorCoordinates_injective τ
    change f (liftM (M + N) v) = f (liftM M v + liftM N v)
    rw [lift_apply, map_add, lift_apply, lift_apply]
    rfl

theorem restrictOperators_coordinates (τ : Fin 3 → E →ₐ[K] L) (t : L ≃+* L) (b : Fin 3 → L)
    (M : operators τ t b) (v : TensorModule K E) :
    sectorCoordinates τ (restrictOperators τ t b M v) = M.val (sectorCoordinates τ v) := by
  unfold restrictOperators
  let f := sectorCoordinateMap τ
  let e := LinearEquiv.ofInjective f (sectorCoordinates_injective τ)
  change (e (e.symm ⟨M.val (f v), _⟩)).val = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

/-- If a unital rational matrix algebra acts through these descended
operators, the norm of the cubic parameter is a norm from the quadratic
extension. The norm is evaluated over the three actual embeddings. -/
theorem norm_of_descended_matrix_action [FiniteDimensional k F] [Algebra.IsSeparable k F]
    [IsAlgClosed L] [IsScalarTower k K L] [FiniteDimensional k K] [IsGalois k K] [FiniteDimensional K E]
    (hK : finrank k K = 2) (hE : finrank K E = 3)
    (g : K ≃ₐ[k] K) (hg : g ≠ 1) (hg₂ : ∀ x : K, g (g x) = x)
    (s : E ≃ₐ[k] E) (hs₂ : ∀ x : E, s (s x) = x)
    (hs : ∀ x : K, s (algebraMap K E x) = algebraMap K E (g x))
    (hsF : ∀ x : F, s (algebraMap F E x) = algebraMap F E x)
    (τ : Fin 3 → E →ₐ[K] L) (σ : Fin 3 ≃ (F →ₐ[k] L))
    (hσ : ∀ i x, τ i (algebraMap F E x) = σ i x)
    (t : L ≃+* L) (ht : ∀ x : K, algebraMap K L (g x) = t (algebraMap K L x))
    (hτ : ∀ i x, τ i (s x) = t (τ i x)) (b : F) (hb : b ≠ 0)
    (ρ : Matrix (Fin 8) (Fin 8) k →+* operators τ t (fun i => τ i (algebraMap F E b))) :
    ∃ a : K, a ≠ 0 ∧ Algebra.norm k a = Algebra.norm k b := by
  have hNorm : algebraMap K L (algebraMap k K (Algebra.norm k b)) =
      τ 0 (algebraMap F E b) * τ 1 (algebraMap F E b) * τ 2 (algebraMap F E b) := by
    rw [← IsScalarTower.algebraMap_apply, Algebra.norm_eq_prod_embeddings (K := k) (E := L) b]
    simp only [hσ]
    calc
      _ = ∏ i, σ i b := (Equiv.prod_comp σ (fun j => j b)).symm
      _ = _ := Fin.prod_univ_three _
  let B := fun i => τ i (algebraMap F E b)
  let r := (restrictOperators τ t B).comp ρ
  apply norm_of_split_tensor_action g hg hK hE s hs hg₂ hs₂ hsF b hb r
  intro M v
  apply sectorCoordinates_injective τ
  have h J := sectorCoordinates_conjugateTensor τ g s t hs ht hτ (algebraMap F E b)
    ((map_ne_zero (algebraMap F E)).2 hb) _ hNorm J
  change sectorCoordinates τ (conjugateTensor g s hs (algebraMap F E b) _ (restrictOperators τ t B (ρ M) v)) =
    sectorCoordinates τ (restrictOperators τ t B (ρ M) (conjugateTensor g s hs (algebraMap F E b) _ v))
  rw [h, restrictOperators_coordinates, restrictOperators_coordinates, h]
  exact (ρ M).property.2 _

end

end Mumford.QuaternionMatrixDescent
