import MumfordUpstream.CubicWitnessRelaxedDerivedBetti
import MumfordUpstream.CubicWitnessOrdinaryToAnalyticCommonOpen

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open CategoryTheory AlgebraicGeometry Opposite
open CubicAlgebraicAmbient CubicAlgebraicFormsModel
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration

noncomputable section
set_option maxHeartbeats 4600000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)

private abbrev domain {A B : Type*} (_ : A → B) := A

theorem witnessRelaxedLastTermTopDegreeRead_eq_analytic
    (s : domain (witnessRelaxedLastTermTopDegreeRead h₀ h₁ hA hdet D hD)) :
    witnessRelaxedLastTermTopDegreeRead h₀ h₁ hA hdet D hD s =
      (witnessAnalyticTopDegreeRead h₀ h₁ hA hdet D hD).hom.app (op ⊤) s := rfl

#print axioms witnessRelaxedLastTermTopDegreeRead_eq_analytic

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
