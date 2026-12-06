import Mathlib.LinearAlgebra.ExteriorPower.Basis

/-! The top exterior coordinate in a specified ordered finite basis. -/

namespace MumfordUpstream

open Module

noncomputable section

private def allIndices (n : ℕ) : Set.powersetCard (Fin n) n := ⟨Finset.univ,by simp⟩

private theorem topIndex_eq {n : ℕ} (s : Set.powersetCard (Fin n) n) : s = allIndices n := by
  apply Subtype.ext
  apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
  rw [Finset.card_univ,Fintype.card_fin,Set.powersetCard.card_eq]

def topExteriorVolumeCoordinate {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    {n : ℕ} (b : Basis (Fin n) A M) : (⋀[A]^n M) ≃ₗ[A] A := by
  let e := (b.exteriorPower n).equivFun
  let f : (Set.powersetCard (Fin n) n → A) ≃ₗ[A] A :=
    { toFun := fun x => x (allIndices n)
      invFun := fun a _ => a
      left_inv := fun x => funext (fun s => congrArg x (topIndex_eq s).symm)
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact e.trans f

theorem topExteriorVolumeCoordinate_apply {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    {n : ℕ} (b : Basis (Fin n) A M) (x : ⋀[A]^n M) :
    topExteriorVolumeCoordinate b x = (b.exteriorPower n).equivFun x (allIndices n) := rfl

#print axioms topExteriorVolumeCoordinate

end
end MumfordUpstream
