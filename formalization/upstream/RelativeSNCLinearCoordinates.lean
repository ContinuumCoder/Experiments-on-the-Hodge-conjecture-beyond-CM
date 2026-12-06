import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Logic.Equiv.Set

/-! Complex coordinate planes with an independent base coordinate. -/

namespace MumfordUpstream.RelativeBoundaryCoordinates

noncomputable section

open Set

variable {τ β : Type} [Fintype τ] [Fintype β]

/-- Numbering the chosen boundary variables gives a real-linear product
chart with the distinguished parameter as its first component. -/
theorem exists_linearNormalCoordinates (axis : β → τ) (hi : Function.Injective axis) :
    ∃ e : ((τ ⊕ Unit) → ℂ) ≃L[ℝ]
        (ℂ × ((Fin (Fintype.card β) → ℂ) × (↥((range axis)ᶜ) → ℂ))),
      (∀ x, (e x).1 = x (.inr Unit.unit)) ∧
      ∀ x, (∃ j, (e x).2.1 j = 0) ↔ ∃ j, x (.inl (axis j)) = 0 := by
  classical
  let b := (Fintype.equivFin β).symm
  let c : Fin (Fintype.card β) ⊕ ((range axis)ᶜ : Set τ) ≃ τ :=
    (Equiv.sumCongr (b.trans (Equiv.ofInjective axis hi)) (Equiv.refl _)).trans (Equiv.Set.sumCompl _)
  have hc (j : Fin (Fintype.card β)) : c (.inl j) = axis (b j) := rfl
  let f : (τ → ℂ) ≃L[ℝ] (Fin (Fintype.card β) → ℂ) × (((range axis)ᶜ : Set τ) → ℂ) :=
    (ContinuousLinearEquiv.piCongrLeft ℝ (fun _ : τ => ℂ) c).symm.trans
      (ContinuousLinearEquiv.sumPiEquivProdPi ℝ _ _ (fun _ => ℂ))
  have hf (x : τ → ℂ) (j : Fin (Fintype.card β)) : (f x).1 j = x (axis (b j)) := hc j ▸ rfl
  let s := ContinuousLinearEquiv.sumPiEquivProdPi ℝ τ Unit (fun _ => ℂ)
  let g := ContinuousLinearEquiv.funUnique Unit ℝ ℂ
  let e := (s.trans (f.prodCongr g)).trans (ContinuousLinearEquiv.prodComm ℝ _ _)
  refine ⟨e,fun x => rfl,?_⟩
  intro x
  change (∃ j, (f (fun i => x (.inl i))).1 j = 0) ↔ _
  simp only [hf]
  constructor
  · rintro ⟨j,h⟩
    exact ⟨b j,h⟩
  · rintro ⟨j,h⟩
    exact ⟨b.symm j, by rwa [b.apply_symm_apply]⟩

#print axioms exists_linearNormalCoordinates

end
end MumfordUpstream.RelativeBoundaryCoordinates
