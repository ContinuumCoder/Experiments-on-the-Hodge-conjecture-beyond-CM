import Mumford.BinaryTensorPadding
import Mumford.HighestWeightLevel

/-! # Three symmetric powers in a Mumford tensor power

Tensoring the three equivariant inclusions and regrouping the tensor
positions realizes an absolute constituent in degree equal to the largest
of its highest weights. This is the occurrence step in §6.
-/

namespace Mumford.TensorConstituent

noncomputable section

open Module Mumford.BinaryTensorPadding
open scoped TensorProduct

variable (K : Type) [Field K]

abbrev ThreeStandards := ⨂[K] _ : Fin 3, Standard K

def threeFactorAction (A : Fin 3 → Matrix (Fin 2) (Fin 2) K) : Module.End K (ThreeStandards K) :=
  PiTensorProduct.map (fun i => (A i).mulVecLin)

private def standardBasis := Pi.basisFun K (Fin 2)

private def byLabel (m : ℕ) : Basis (Fin 3 → Fin m → Fin 2) K (⨂[K] _ : Fin 3, Tensor K m) :=
  Basis.piTensorProduct (fun _ => Basis.piTensorProduct (fun _ => standardBasis K))

private def byPosition (m : ℕ) : Basis (Fin m → Fin 3 → Fin 2) K (⨂[K]^m (ThreeStandards K)) :=
  Basis.piTensorProduct (fun _ => Basis.piTensorProduct (fun _ => standardBasis K))

private def swapIndices (m : ℕ) : (Fin 3 → Fin m → Fin 2) ≃ (Fin m → Fin 3 → Fin 2) where
  toFun f i l := f l i
  invFun g l i := g i l
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

def regroup (m : ℕ) : (⨂[K] _ : Fin 3, Tensor K m) ≃ₗ[K] (⨂[K]^m (ThreeStandards K)) :=
  ((byLabel K m).reindex (swapIndices m)).equiv (byPosition K m) (Equiv.refl _)

theorem regroup_tprod (m : ℕ) (v : Fin 3 → Fin m → Standard K) :
    regroup K m (PiTensorProduct.tprod K (fun l => PiTensorProduct.tprod K (v l))) =
      PiTensorProduct.tprod K (fun i => PiTensorProduct.tprod K (fun l => v l i)) := by
  apply (byPosition K m).ext_elem
  intro j
  rw [regroup, Basis.equiv, LinearEquiv.trans_apply, Equiv.refl_symm, Basis.reindex_refl,
    LinearEquiv.apply_symm_apply, Basis.repr_reindex_apply]
  simp only [byLabel, byPosition, Basis.piTensorProduct_repr_tprod_apply]
  change (∏ l : Fin 3, ∏ i : Fin m, (standardBasis K).repr (v l i) (j i l)) =
    ∏ i : Fin m, ∏ l : Fin 3, (standardBasis K).repr (v l i) (j i l)
  exact Finset.prod_comm

theorem regroup_equivariant (m : ℕ) (A : Fin 3 → Matrix (Fin 2) (Fin 2) K)
    (x : ⨂[K] _ : Fin 3, Tensor K m) :
    regroup K m (PiTensorProduct.map (fun l => action K (A l) m) x) =
      PiTensorProduct.map (fun _ : Fin m => threeFactorAction K A) (regroup K m x) := by
  have h : (regroup K m).toLinearMap.comp (PiTensorProduct.map (fun l => action K (A l) m)) =
      (PiTensorProduct.map (fun _ : Fin m => threeFactorAction K A)).comp (regroup K m).toLinearMap := by
    apply (byLabel K m).ext
    intro j
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, byLabel, Basis.piTensorProduct_apply, action,
      PiTensorProduct.map_tprod, regroup_tprod, threeFactorAction]
  exact DFunLike.congr_fun h x

variable {K}

private theorem map_injective {I : Type*} {U V : I → Type*}
    [∀ i, AddCommGroup (U i)] [∀ i, AddCommGroup (V i)] [∀ i, Module K (U i)] [∀ i, Module K (V i)]
    (f : ∀ i, U i →ₗ[K] V i) (hf : ∀ i, Function.Injective (f i)) : Function.Injective (PiTensorProduct.map f) := by
  choose g hg using fun i => (f i).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr (hf i))
  have h : (PiTensorProduct.map g).comp (PiTensorProduct.map f) = LinearMap.id := by
    rw [← PiTensorProduct.map_comp, show (fun i => (g i).comp (f i)) = fun _ => LinearMap.id from funext hg,
      PiTensorProduct.map_id]
  exact Function.LeftInverse.injective (DFunLike.congr_fun h)

variable (K)

/-- All three actual binary symmetric powers occur together in the smallest
tensor degree allowed by the largest highest weight, with parity fixed. -/
theorem absoluteConstituent_occurs [CharZero K] (a : Fin 3 → ℕ)
    (hparity : ∀ i j, a i % 2 = a j % 2) :
    let m := HighestWeightLevel.maximum a
    ∃ f : (⨂[K] i : Fin 3, Sym[K]^(a i) (Standard K)) →ₗ[K] (⨂[K]^m (ThreeStandards K)),
      Function.Injective f ∧ ∀ A : Fin 3 → Matrix (Fin 2) (Fin 2) K, (∀ i, (A i).det = 1) → ∀ x,
        PiTensorProduct.map (fun _ : Fin m => threeFactorAction K A) (f x) =
          f (PiTensorProduct.map (fun i => symmetricAction K (A i) (a i)) x) := by
  intro m
  obtain ⟨j, hj⟩ := HighestWeightLevel.maximum_attained a
  have hp (i : Fin 3) : a i % 2 = m % 2 := by
    change a i % 2 = HighestWeightLevel.maximum a % 2
    rw [← hj]
    exact hparity i j
  choose f hf hact using fun i => symmetricPower_occurs K (a i) m (HighestWeightLevel.le_maximum a i) (hp i)
  refine ⟨(regroup K m).toLinearMap.comp (PiTensorProduct.map f), (regroup K m).injective.comp (map_injective f hf), ?_⟩
  intro A hA x
  change PiTensorProduct.map (fun _ : Fin m => threeFactorAction K A) (regroup K m (PiTensorProduct.map f x)) =
    regroup K m (PiTensorProduct.map f (PiTensorProduct.map (fun i => symmetricAction K (A i) (a i)) x))
  rw [← regroup_equivariant]
  apply congrArg (regroup K m)
  have h : (PiTensorProduct.map (fun i => action K (A i) m)).comp (PiTensorProduct.map f) =
      (PiTensorProduct.map f).comp (PiTensorProduct.map (fun i => symmetricAction K (A i) (a i))) := by
    rw [← PiTensorProduct.map_comp, ← PiTensorProduct.map_comp]
    congr 1
    funext i
    ext y
    exact hact i (A i) (hA i) y
  exact DFunLike.congr_fun h x

#print axioms regroup_equivariant
#print axioms absoluteConstituent_occurs

end

end Mumford.TensorConstituent
