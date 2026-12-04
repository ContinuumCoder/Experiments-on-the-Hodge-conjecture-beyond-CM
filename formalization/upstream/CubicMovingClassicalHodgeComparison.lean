import MumfordUpstream.CubicFamilyFilteredHodge

/-! Middle Hodge type for the moving cubic under the individual filtered
representative and point comparison hypotheses. -/

namespace MumfordUpstream.CubicAmbientTopology

open Mumford.Cubic Mumford.CubicPlaneConfiguration Mumford.PointDirectImage
open MumfordUpstream.CubicAnalyticJets
open OAI.AlgebraicGeometry.ComplexGroups.HolomorphicAlgebraicity.HolomorphicGerms.Constructions.Germs
open OAI.LinearAlgebra.Foundations.HodgeStructureOf.HodgeStructure

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

private abbrev E (c : CertifiedCubicPlaneParameter) (j : Fin 2) :=
  unframedMovingChartGerm c.val.rows c.val.2 j
private abbrev Enz (c : CertifiedCubicPlaneParameter) (j : Fin 2) :=
  unframedMovingChartGerm_ne_zero c.val.rows c.val.2 j
private abbrev N (c : CertifiedCubicPlaneParameter) (a : Fin 4 → Polynomial ℂ) (j : Fin 2) :=
  movingNumeratorGerm c.val.rows c.val.2 (a 0) (a 1) (a 2) (a 3) j
private abbrev D (c : CertifiedCubicPlaneParameter) (a : Fin 4 → Polynomial ℂ) (j : Fin 2)
    (h : N c a j ∈ originIdeal 5) :=
  movingDoublePole c.val.rows c.val.2 (a 0) (a 1) (a 2) (a 3) j h

/-- The moving endpoint keeps its global filtered representative and its
two point-comparison premises explicit. -/
theorem movingCubicOdd_rational_type22_classical (c : CertifiedCubicPlaneParameter)
    (F : ℤ → Submodule ℂ (ComplexCubicFamilyIH4 c.val))
    (num : (F 3 ⊓ cubicFamilyOddIH4 c.val : Submodule ℂ (ComplexCubicFamilyIH4 c.val)) →ₗ[ℂ]
      (Fin 4 → Polynomial ℂ)) (hRepInj : Function.Injective num)
    (H : Fin 2 → Type*) [∀ j, AddCommGroup (H j)] [∀ j, Module ℂ (H j)]
    (G : ∀ j, ℤ → Submodule ℂ (H j)) (hG : ∀ j, Antitone (G j)) (h₅ : ∀ j, G j 5 = ⊥)
    [∀ j, FiniteDimensional ℂ (G j 4)] (h₄ : ∀ j, Module.finrank ℂ (G j 4) = 4)
    (φ : ∀ j, doublePoleSpace (E c j) →ₗ[ℂ] level (G j) 1) (hPointEpi : ∀ j, Function.Surjective (φ j))
    (hPointAction : ∀ j (r : OriginGerm 5) (a : originIdeal 5),
      levelOneDistribution (G j) (hG j) (h₅ j) (φ j (numeratorToDoublePole (Enz c j) (r • a))) =
        pointJetAction 5 r (levelOneDistribution (G j) (hG j) (h₅ j)
          (φ j (numeratorToDoublePole (Enz c j) a))))
    (hDerivative : ∀ j (a : doublePoleSpace (E c j)),
      a.val = meromorphicDerivative (Fin.last 4) (germToMeromorphic (E c j))⁻¹ → φ j a = 0)
    (hRepBound : ∀ x, globalDoublePoleTransition (num x 0) (num x 1) (num x 2) (num x 3) 0)
    (hRepVanishing : ∀ x j, N c (num x) j ∈ originIdeal 5)
    (hPointCompatibility : ∀ x j, φ j (D c (num x) j (hRepVanishing x j)) = 0)
    (V : Pure (cubicFamilyIntersectionCohomology c.val 4) 4)
    (hHodgeLevel : ∀ p r : ℕ, 3 ≤ p → V.piece p r ≤ F 3)
    (hHodgeDeck : ∀ (p r : ℕ) {x}, x ∈ V.piece p r → cubicFamilyIH4ComplexSign c.val x ∈ V.piece p r)
    (v : cubicFamilyIntersectionCohomology c.val 4) (hv : cubicFamilyIH4Sign c.val v = -v) : v ∈ V.hodgeClasses 2 :=
  cubicFamilyOdd_rational_hodge_of_filtered_zero c.val V F hHodgeLevel hHodgeDeck
    (cubicFamilyOddFiltration_eq_bot_of_filteredPointMaps c F num hRepInj H G hG h₅ h₄ φ hPointEpi
      hPointAction hDerivative hRepBound hRepVanishing hPointCompatibility) v hv

#print axioms cubicFamilyOddFiltration_eq_bot_of_filteredPointMaps
#print axioms movingCubicOdd_rational_type22_classical

end
end MumfordUpstream.CubicAmbientTopology
