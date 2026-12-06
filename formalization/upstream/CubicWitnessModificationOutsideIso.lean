import MumfordUpstream.CubicWitnessProperModification

/-! The compact modification is the identity away from the two centers. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory Limits
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)

/-- The actual restricted morphism of the modification over the
common open is an isomorphism, as specified by its Cartesian square. -/
theorem witnessCompactModification_isIso_outside :
    IsIso ((witnessCompactModification h₀ h₁ hA hdet D hD).toBase ∣_ witnessModelOutside) := by
  let m := witnessCompactModification h₀ h₁ hA hdet D hD
  let a := (isPullback_morphismRestrict m.toBase witnessModelOutside).flip
  let b := m.outside_isPullback
  let e := a.isoIsPullback _ _ b
  have he : e.hom ≫ 𝟙 m.outside.toScheme = (m.toBase ∣_ witnessModelOutside) :=
    a.isoIsPullback_hom_snd _ _ b
  rw [← he]
  infer_instance

#print axioms witnessCompactModification_isIso_outside

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
