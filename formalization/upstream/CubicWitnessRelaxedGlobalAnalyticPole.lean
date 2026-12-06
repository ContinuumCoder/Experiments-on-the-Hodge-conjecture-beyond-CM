import MumfordUpstream.CubicWitnessNativePoleConstraint
import MumfordUpstream.CubicWitnessRelaxedAlgebraicCentreEvaluation
import MumfordUpstream.CubicWitnessRelaxedBettiClass

/-! The actual relaxed compact top section gives the globally constrained
double pole used on the original witness and in the local jet calculation. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open CategoryTheory AlgebraicGeometry TopologicalSpace
open CubicAmbientTopology CubicCompactPivotChart
open Mumford.Cubic Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)

private abbrev L := witnessRelaxedDoublePoleModule h₀ h₁ hA hdet D hD
private abbrev J := witnessGlobalAlgebraicStrictInclusion h₀ h₁ hA hdet D hD
private abbrev Cartier {X Y : Scheme.{0}} (c : Y ⟶ X) :=
  OAI.AlgebraicGeometry.Divisors.LineBundles.Cartier.IdealBundle.Cycles.HasRegularPrincipalImageIdeals c

variable (hForm : ∀ j, ∃ κ δ : ℂ, ∃ f : NewtonAxis → Polynomial ℂ, ∃ G : MvPolynomial NewtonVariable ℂ,
  κ ≠ 0 ∧ QuarticFaceTests δ f ∧ (∀ p ∈ G.support, p .z = 0 ∧ 5 ≤ ∑ i, p i) ∧
  witnessCorrectedNewtonEquation h₀ h₁ hA hdet D j = normalizedLocalPolynomial κ δ f + G)

private abbrev originalSection := witnessRelaxedFiveOriginalNativeSection h₀ h₁ hA hdet D hD

include hForm in
theorem witnessRelaxedFiveNativePoleCentreCondition (hJ : Cartier (J h₀ h₁ hA hdet D hD))
    (s : Γ(L h₀ h₁ hA hdet D hD,⊤)) :
    WitnessNativePoleCentreCondition (originalSection h₀ h₁ hA hdet D hD hJ s) := by
  intro k p hp
  exact witnessRelaxedFiveOriginalCentreEvaluation_zero h₀ h₁ hA hdet D hD hForm hJ k
    (ambientPivotAffineOpen finiteEChart.1 finiteEChart.2) p hp witnessNativePoleCentreCoordinate s

def witnessRelaxedFiveGlobalAnalyticPole (hJ : Cartier (J h₀ h₁ hA hdet D hD))
    (s : Γ(L h₀ h₁ hA hdet D hD,⊤)) : WitnessGlobalDoublePoleForms :=
  witnessNativeConstrainedPole (originalSection h₀ h₁ hA hdet D hD hJ s)
    (witnessRelaxedFiveNativePoleCentreCondition h₀ h₁ hA hdet D hD hForm hJ s)

theorem witnessRelaxedFiveGlobalAnalyticPole_val (hJ : Cartier (J h₀ h₁ hA hdet D hD))
    (s : Γ(L h₀ h₁ hA hdet D hD,⊤)) :
    (witnessRelaxedFiveGlobalAnalyticPole h₀ h₁ hA hdet D hD hForm hJ s).val =
      witnessOriginalNativeGlobalHolomorphic (originalSection h₀ h₁ hA hdet D hD hJ s) :=
  witnessNativeConstrainedPole_val (originalSection h₀ h₁ hA hdet D hD hJ s)
    (witnessRelaxedFiveNativePoleCentreCondition h₀ h₁ hA hdet D hD hForm hJ s)

theorem witnessRelaxedFiveGlobalAnalyticPole_class (hJ : Cartier (J h₀ h₁ hA hdet D hD))
    (s : Γ(L h₀ h₁ hA hdet D hD,⊤)) :
    witnessGlobalDoublePoleClass (witnessRelaxedFiveGlobalAnalyticPole h₀ h₁ hA hdet D hD hForm hJ s) =
      witnessHolomorphicTopRelativeClass
        (witnessOriginalNativeGlobalHolomorphic (originalSection h₀ h₁ hA hdet D hD hJ s)) :=
  (witnessGlobalDoublePoleClass_eq_holomorphicTopRelativeClass
    (witnessRelaxedFiveGlobalAnalyticPole h₀ h₁ hA hdet D hD hForm hJ s)).trans
    (congrArg witnessHolomorphicTopRelativeClass
      (witnessRelaxedFiveGlobalAnalyticPole_val h₀ h₁ hA hdet D hD hForm hJ s))

#print axioms witnessRelaxedFiveGlobalAnalyticPole_class

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
