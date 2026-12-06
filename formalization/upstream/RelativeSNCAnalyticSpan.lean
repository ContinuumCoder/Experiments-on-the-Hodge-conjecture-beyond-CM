import MumfordUpstream.RelativeNormalChartEtaleTransport
import MumfordUpstream.RelativeSNCLinearCoordinates

/-! Relative SNC charts from the ordinary complex coordinates of a pointed span. -/

namespace MumfordUpstream.RelativeBoundaryCoordinates

open Set Filter
open scoped Manifold Topology ContDiff

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {E G M T τ β : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace T] [ChartedSpace G T] [Fintype τ] [Fintype β]

/-- The axes indexed by `β` determine the unlabelled mark in the descended
chart. Every other fibre variable remains a free variable. -/
theorem normalChart_of_coordinateSpan
    (a : T → M) (b : T → (τ ⊕ Unit → ℂ)) (z : T)
    (ha : IsLocalDiffeomorphAt 𝓘(ℝ,G) 𝓘(ℝ,E) ∞ a z)
    (hb : IsLocalDiffeomorphAt 𝓘(ℝ,G) 𝓘(ℝ,τ ⊕ Unit → ℂ) ∞ b z)
    (p : M → ℂ) (Y : Set M) (axis : β → τ) (hi : Function.Injective axis)
    (hBase : ∀ᶠ t in 𝓝 z, p (a t) = b t (.inr Unit.unit))
    (hMark : ∀ᶠ t in 𝓝 z, a t ∈ Y ↔ ∃ j, b t (.inl (axis j)) = 0) :
    let n := Fintype.card β
    letI : Fintype ↥((range axis)ᶜ) := Fintype.ofFinite _
    let K := ↥((range axis)ᶜ) → ℂ
    ∃ c : OpenPartialHomeomorph M (ℂ × ((Fin n → ℂ) × K)),
      a z ∈ c.source ∧
      ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,ℂ × ((Fin n → ℂ) × K)) ∞ c (a z) ∧
      ContMDiffAt 𝓘(ℝ,ℂ × ((Fin n → ℂ) × K)) 𝓘(ℝ,E) ∞ c.symm (c (a z)) ∧
      (∀ᶠ x in 𝓝 (a z), p x = (c x).1) ∧
      (∀ᶠ x in 𝓝 (a z), x ∈ Y ↔ ∃ i, (c x).2.1 i = 0) := by
  classical
  letI : Fintype ↥((range axis)ᶜ) := Fintype.ofFinite _
  obtain ⟨e,heBase,heMark⟩ := exists_linearNormalCoordinates axis hi
  let c := e.toHomeomorph.toOpenPartialHomeomorph
  have hC : ContMDiff 𝓘(ℝ,τ ⊕ Unit → ℂ) 𝓘(ℝ,_) ∞ c := e.contDiff.contMDiff
  have hCi : ContMDiff 𝓘(ℝ,_) 𝓘(ℝ,τ ⊕ Unit → ℂ) ∞ c.symm := e.symm.contDiff.contMDiff
  exact relativeNormalChart_of_localDiffeomorphismSpan a b z ha hb p (fun x => x (.inr Unit.unit)) Y
    {x | ∃ j, x (.inl (axis j)) = 0} hBase hMark _ _ c (by trivial) hC.contMDiffAt hCi.contMDiffAt
    (Eventually.of_forall fun x => (heBase x).symm) (Eventually.of_forall fun x => (heMark x).symm)

#print axioms normalChart_of_coordinateSpan

end
end MumfordUpstream.RelativeBoundaryCoordinates
