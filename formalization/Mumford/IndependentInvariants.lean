import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Flat.Basic

/-! # Invariants of independent actions on a tensor product

If the two families act independently, every invariant is the image of a
tensor of the invariant subspaces. This is the tensor step for mixed
products in §4, after the Hodge group has been separated.
-/

namespace Mumford.IndependentInvariants

noncomputable section

open scoped TensorProduct

variable {K U V I : Type*} [Field K] [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]

def fixedSpace (f : I → Module.End K U) : Submodule K U := ⨅ i, (f i - LinearMap.id).ker

@[simp] theorem mem_fixedSpace (f : I → Module.End K U) (u : U) :
    u ∈ fixedSpace f ↔ ∀ i, f i u = u := by
  simp [fixedSpace, Submodule.mem_iInf, LinearMap.mem_ker, sub_eq_zero]

private theorem leftCoordinate_action {ι : Type*} [DecidableEq ι] (b : Module.Basis ι K V)
    (f : Module.End K U) (z : U ⊗[K] V) (j : ι) :
    TensorProduct.equivFinsuppOfBasisRight b (TensorProduct.map f LinearMap.id z) j =
    f (TensorProduct.equivFinsuppOfBasisRight b z j) := by
  induction z using TensorProduct.inductionOn with
  | tmul u v => simp
  | add x y hx hy => simp [hx, hy]

private theorem lift_left_fixed (f : I → Module.End K U) (z : U ⊗[K] V)
    (h : ∀ i, TensorProduct.map (f i) LinearMap.id z = z) :
    ∃ v : fixedSpace f ⊗[K] V, TensorProduct.map (fixedSpace f).subtype LinearMap.id v = z := by
  classical
  let b := Module.Free.chooseBasis K V
  let e := TensorProduct.equivFinsuppOfBasisRight (M := U) b
  let c := e z
  have hc (i) : c i ∈ fixedSpace f := (mem_fixedSpace f _).mpr fun g => by
    have hm := leftCoordinate_action b (f g) z i
    rw [h g] at hm
    exact hm.symm
  refine ⟨∑ i ∈ c.support, (⟨c i, hc i⟩ : fixedSpace f) ⊗ₜ[K] b i, ?_⟩
  simp only [map_sum, TensorProduct.map_tmul, Submodule.subtype_apply, LinearMap.id_apply]
  simpa only [e, c, TensorProduct.equivFinsuppOfBasisRight_symm_apply, Finsupp.sum] using
    e.symm_apply_apply z

private theorem comm_map {U' V' : Type*} [AddCommGroup U'] [Module K U'] [AddCommGroup V'] [Module K V']
    (f : U →ₗ[K] U') (g : V →ₗ[K] V') (x : U ⊗[K] V) :
    TensorProduct.comm K U' V' (TensorProduct.map f g x) =
      TensorProduct.map g f (TensorProduct.comm K U V x) := by
  induction x using TensorProduct.inductionOn with
  | tmul => simp
  | add x y hx hy => simp [hx, hy]

/-- Invariance under both separate actions is exactly the image of the
tensor product of the two actual fixed subspaces. -/
theorem invariant_of_independent_actions {J : Type*} (f : I → Module.End K U) (g : J → Module.End K V)
    (z : U ⊗[K] V) (hf : ∀ i, TensorProduct.map (f i) LinearMap.id z = z)
    (hg : ∀ j, TensorProduct.map LinearMap.id (g j) z = z) :
    ∃ w : fixedSpace f ⊗[K] fixedSpace g,
      TensorProduct.map (fixedSpace f).subtype (fixedSpace g).subtype w = z := by
  obtain ⟨x, hx⟩ := lift_left_fixed f z hf
  let i := (fixedSpace f).subtype
  have hinj : Function.Injective (TensorProduct.map i (LinearMap.id : V →ₗ[K] V)) :=
    TensorProduct.map_injective_of_flat_flat i LinearMap.id Subtype.val_injective (fun _ _ h => h)
  have hxg (j : J) : TensorProduct.map LinearMap.id (g j) x = x := by
    apply hinj
    calc
      _ = TensorProduct.map LinearMap.id (g j) (TensorProduct.map i LinearMap.id x) := by
        simp only [TensorProduct.map_map, LinearMap.comp_id, LinearMap.id_comp]
      _ = _ := by
        have he : TensorProduct.map i (LinearMap.id : V →ₗ[K] V) x = z := hx
        rw [he, hg j]
  let x' := TensorProduct.comm K (fixedSpace f) V x
  have hx' (j : J) : TensorProduct.map (g j) LinearMap.id x' = x' := by
    rw [← comm_map, hxg j]
  obtain ⟨w, hw⟩ := lift_left_fixed g x' hx'
  refine ⟨TensorProduct.comm K (fixedSpace g) (fixedSpace f) w, ?_⟩
  have hww : TensorProduct.map (LinearMap.id : fixedSpace f →ₗ[K] fixedSpace f) (fixedSpace g).subtype
      (TensorProduct.comm K (fixedSpace g) (fixedSpace f) w) = x := by
    rw [← comm_map, hw]
    exact (TensorProduct.comm K (fixedSpace f) V).symm_apply_apply x
  simpa only [TensorProduct.map_map, LinearMap.comp_id, LinearMap.id_comp, i] using
    (congrArg (TensorProduct.map i (LinearMap.id : V →ₗ[K] V)) hww).trans hx

#print axioms invariant_of_independent_actions

end

end Mumford.IndependentInvariants
