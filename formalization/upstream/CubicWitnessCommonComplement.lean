import MumfordUpstream.CubicWitnessCommonReducedBoundary

/-! The complement used for scheme-theoretic closure is the same on
the common pointed étale modification of the two cubic models. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open OAI.AlgebraicGeometry.Resolution.Blowups.Affine.BlowupComplement.Construction

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1450000

private theorem affineCenterComplement_preimage {R B : Type} [CommRing R] [CommRing B]
    (f : R →+* B) (I : Ideal R) :
    (Spec.map (CommRingCat.ofHom f)) ⁻¹ᵁ affineCenterComplement I = affineCenterComplement (I.map f) := by
  ext p
  change (¬ I ≤ p.asIdeal.comap f) ↔ ¬ I.map f ≤ p.asIdeal
  rw [Ideal.map_le_iff_le_comap]

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)

theorem witnessCommonNewton_outside_eq
    {B : Type} [CommRing B] {Y : Scheme}
    (f g : NewtonAmbientRing →+* B) (hIdeal : (witnessAffineCenterUnion h₀ h₁ hA hdet D).map g =
      ampleMonomialIdeal.map f)
    (π : Y ⟶ Spec (CommRingCat.of B))
    (a : Y ⟶ (witnessCompactModification h₀ h₁ hA hdet D hD).globalModel)
    (b : Y ⟶ witnessNewtonScheme)
    (ha : a ≫ (witnessCompactModification h₀ h₁ hA hdet D hD).toBase =
      π ≫ (Spec.map (CommRingCat.ofHom g) ≫ witnessFiniteAffineEmbedding))
    (hb : b ≫ witnessNewtonToAmbient = π ≫ Spec.map (CommRingCat.ofHom f)) :
    (a ≫ (witnessCompactModification h₀ h₁ hA hdet D hD).toBase) ⁻¹ᵁ witnessModelOutside =
      (b ≫ witnessNewtonToAmbient) ⁻¹ᵁ affineCenterComplement ampleMonomialIdeal := by
  rw [ha, hb, Scheme.Hom.comp_preimage, Scheme.Hom.comp_preimage π,
    Scheme.Hom.comp_preimage (Spec.map (CommRingCat.ofHom g)),
    witnessFiniteAffineEmbedding_outside h₀ h₁ hA hdet D hD,
    affineCenterComplement_preimage g, affineCenterComplement_preimage f, hIdeal]

#print axioms witnessCommonNewton_outside_eq

end

end MumfordUpstream.CubicWitnessFiniteAffineAmbient
