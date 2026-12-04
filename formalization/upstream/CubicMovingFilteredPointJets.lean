import MumfordUpstream.CubicMovingGlobalJets
import MumfordUpstream.CubicFilteredPointJet
import MumfordUpstream.CubicCertifiedNeighborhood

/-! The two actual filtered point maps imply vanishing of the global odd
numerator at every certified moving parameter. -/

namespace MumfordUpstream.CubicAnalyticJets

open Mumford.Cubic Mumford.CubicPlaneConfiguration Mumford.PointDirectImage
open MumfordUpstream.CubicAmbientTopology
open OAI.AlgebraicGeometry.ComplexGroups.HolomorphicAlgebraicity.HolomorphicGerms.Constructions.Germs

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable (c : CertifiedCubicPlaneParameter)

private abbrev eqn (j : Fin 2) := unframedMovingChartGerm c.val.rows c.val.2 j
private abbrev nonzero (j : Fin 2) := unframedMovingChartGerm_ne_zero c.val.rows c.val.2 j

/-- The same analytic equivariance criterion gives the four transverse
jets in the original moving chart, with its actual meromorphic derivative. -/
theorem movingDoublePole_jet_zero_iff_filteredPointMap {H : Type*} [AddCommGroup H] [Module ℂ H]
    (j : Fin 2) (F : ℤ → Submodule ℂ H) (hF : Antitone F) (h₅ : F 5 = ⊥)
    [FiniteDimensional ℂ (F 4)] (h₄ : Module.finrank ℂ (F 4) = 4)
    (φ : doublePoleSpace (eqn c j) →ₗ[ℂ] level F 1) (hφ : Function.Surjective φ)
    (heq : ∀ (r : OriginGerm 5) (a : originIdeal 5),
      levelOneDistribution F hF h₅ (φ (numeratorToDoublePole (nonzero c j) (r • a))) =
        pointJetAction 5 r (levelOneDistribution F hF h₅ (φ (numeratorToDoublePole (nonzero c j) a))))
    (hder : ∀ a : doublePoleSpace (eqn c j),
      a.val = meromorphicDerivative (Fin.last 4) (germToMeromorphic (eqn c j))⁻¹ → φ a = 0)
    (p : doublePoleSpace (eqn c j)) : φ p = 0 ↔ doublePoleJet (nonzero c j) p = 0 :=
  analyticDoublePoleQuotient_of_equivariantPointMap (nonzero c j) F hF h₅ h₄ φ hφ heq
    (unframedMovingChart_derivative_z c.val.rows c.val.2 j) hder p

/-- If each actual analytic point quotient annihilates the moving global
pole, the coefficients of its odd numerator vanish on the certified chart. -/
theorem movingOddNumerator_eq_zero_of_filteredPointMaps (H : Fin 2 → Type*)
    [∀ j, AddCommGroup (H j)] [∀ j, Module ℂ (H j)]
    (F : ∀ j, ℤ → Submodule ℂ (H j)) (hF : ∀ j, Antitone (F j)) (h₅ : ∀ j, F j 5 = ⊥)
    [∀ j, FiniteDimensional ℂ (F j 4)] (h₄ : ∀ j, Module.finrank ℂ (F j 4) = 4)
    (φ : ∀ j, doublePoleSpace (eqn c j) →ₗ[ℂ] level (F j) 1) (hφ : ∀ j, Function.Surjective (φ j))
    (heq : ∀ j (r : OriginGerm 5) (a : originIdeal 5),
      levelOneDistribution (F j) (hF j) (h₅ j) (φ j (numeratorToDoublePole (nonzero c j) (r • a))) =
        pointJetAction 5 r (levelOneDistribution (F j) (hF j) (h₅ j) (φ j (numeratorToDoublePole (nonzero c j) a))))
    (hder : ∀ j (a : doublePoleSpace (eqn c j)),
      a.val = meromorphicDerivative (Fin.last 4) (germToMeromorphic (eqn c j))⁻¹ → φ j a = 0)
    (A B C D : Polynomial ℂ) (hreg : globalDoublePoleTransition A B C D 0)
    (hm : ∀ j, movingNumeratorGerm c.val.rows c.val.2 A B C D j ∈ originIdeal 5)
    (hz : ∀ j, φ j (movingDoublePole c.val.rows c.val.2 A B C D j (hm j)) = 0)
    (x b f : ℂ) : A + Polynomial.C x * B + Polynomial.C b * C + Polynomial.C f * D = 0 := by
  obtain ⟨h₀,h₁,hA,hdet,hOpen⟩ := c.property
  apply movingOddDoublePoleNumerator_eq_zero c.val.rows c.val.2 A B C D hreg
    (framedSecondSectionRoot_ne_zero_on_newtonOpen c.val.rows c.val.2 h₀ h₁ hA hdet hOpen) hm _ x b f
  intro j
  exact (movingDoublePole_jet_zero_iff_filteredPointMap c j (F j) (hF j) (h₅ j) (h₄ j) (φ j)
    (hφ j) (heq j) (hder j) _).mp (hz j)

#print axioms movingDoublePole_jet_zero_iff_filteredPointMap
#print axioms movingOddNumerator_eq_zero_of_filteredPointMaps

end

end MumfordUpstream.CubicAnalyticJets
