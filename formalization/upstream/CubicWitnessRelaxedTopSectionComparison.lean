import MumfordUpstream.CubicWitnessRelaxedTopCompatibility
import MumfordUpstream.CubicWitnessRelaxedNativeAlgebraicCoefficient
import MumfordUpstream.CubicWitnessRelaxedNativeExteriorSection
import MumfordUpstream.CubicWitnessOpenAnalyticSectionValue

/-! Degree-five section maps on the common complement. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open CubicAlgebraicAmbient CubicAlgebraicFormsModel
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open OAI.AlgebraicGeometry.Comparison.Betti

noncomputable section
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5100000
set_option maxRecDepth 10000

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)
  (hForm : WitnessResidueNormalEquations h₀ h₁ hA hdet D)

private abbrev U := witnessModificationComplementOver h₀ h₁ hA hdet D hD
private abbrev M := witnessRelaxedDoublePoleModule h₀ h₁ hA hdet D hD
private abbrev hJ := witnessStrictCartier_of_normalEquations h₀ h₁ hA hdet D hD hForm
private abbrev s₀ (u : Γ(M h₀ h₁ hA hdet D hD, ⊤)) :=
  witnessRelaxedNativeExteriorSection h₀ h₁ hA hdet D hD hForm u

/-- Evaluation of the relaxed comparison through the exterior coefficient on the common open. -/
abbrev WitnessRelaxedTopCoefficientSection := ∀ u : Γ(M h₀ h₁ hA hdet D hD, ⊤),
      (witnessRelaxedLastTermCoefficient h₀ h₁ hA hdet D hD hForm
        (witnessRelaxedAnalyticCochain h₀ h₁ hA hdet D hD hForm)).hom.app (op ⊤) u =
      (witnessOpenAnalyticTopToCompact h₀ h₁ hA hdet D hD).hom.app (op ⊤)
        ((witnessOpenAnalyticExteriorMap h₀ h₁ hA hdet D hD 5).hom.app (op ⊤)
          (s₀ h₀ h₁ hA hdet D hD hForm u))
/-- The original constrained pole reads back as its native holomorphic representative. -/
abbrev WitnessRelaxedTopNativePoleSection := ∀ u : Γ(M h₀ h₁ hA hdet D hD, ⊤),
      (AnalytifiedForm.exteriorToHolomorphicModuleSheafMap (U h₀ h₁ hA hdet D hD) 5).app ⊤
        (witnessRelaxedNativeExteriorSection h₀ h₁ hA hdet D hD hForm u) =
      (witnessNativePoleCocycleOnCommonOpen h₀ h₁ hA hdet D hD (hJ h₀ h₁ hA hdet D hD hForm) u).val

private abbrev HCoeff := WitnessRelaxedTopCoefficientSection h₀ h₁ hA hdet D hD hForm
private abbrev HPole := WitnessRelaxedTopNativePoleSection h₀ h₁ hA hdet D hD hForm

set_option linter.defProp false in
def witnessTopCoefficientRead_first (hCoeff : HCoeff h₀ h₁ hA hdet D hD hForm)
    (u : Γ(M h₀ h₁ hA hdet D hD,⊤)) :=
  congrArg ((witnessAnalyticTopDegreeRead h₀ h₁ hA hdet D hD).hom.app (op ⊤)) (hCoeff u)

set_option linter.defProp false in
def witnessTopCoefficientRead_second (u : Γ(M h₀ h₁ hA hdet D hD,⊤)) :=
  witnessOpenAnalyticTopToCompact_top h₀ h₁ hA hdet D hD
    ((witnessOpenAnalyticExteriorMap h₀ h₁ hA hdet D hD 5).hom.app (op ⊤)
      (s₀ h₀ h₁ hA hdet D hD hForm u))

set_option linter.defProp false in
def witnessTopCoefficientRead_third (u : Γ(M h₀ h₁ hA hdet D hD,⊤)) :=
  witnessOpenAnalyticExteriorMap_top_value h₀ h₁ hA hdet D hD 5 (s₀ h₀ h₁ hA hdet D hD hForm u)

set_option linter.defProp false in
def witnessTopCoefficientRead_fourth (hPole : HPole h₀ h₁ hA hdet D hD hForm)
    (u : Γ(M h₀ h₁ hA hdet D hD,⊤)) :=
  congrArg (witnessCommonAnalyticSectionValue h₀ h₁ hA hdet D hD 5) (hPole u)

#print axioms witnessTopCoefficientRead_first
#print axioms witnessTopCoefficientRead_second
#print axioms witnessTopCoefficientRead_third
#print axioms witnessTopCoefficientRead_fourth

set_option linter.defProp false in
def witnessTopCoefficientRead_firstPair (hCoeff : HCoeff h₀ h₁ hA hdet D hD hForm)
    (u : Γ(M h₀ h₁ hA hdet D hD,⊤)) :=
  (witnessTopCoefficientRead_first h₀ h₁ hA hdet D hD hForm hCoeff u).trans
    (witnessTopCoefficientRead_second h₀ h₁ hA hdet D hD hForm u)

set_option linter.defProp false in
def witnessTopCoefficientRead_secondPair (hPole : HPole h₀ h₁ hA hdet D hD hForm)
    (u : Γ(M h₀ h₁ hA hdet D hD,⊤)) :=
  (witnessTopCoefficientRead_third h₀ h₁ hA hdet D hD hForm u).trans
    (witnessTopCoefficientRead_fourth h₀ h₁ hA hdet D hD hForm hPole u)

#print axioms witnessTopCoefficientRead_firstPair
#print axioms witnessTopCoefficientRead_secondPair

set_option linter.defProp false in
def witnessTopCoefficientRead_comparison (hCoeff : HCoeff h₀ h₁ hA hdet D hD hForm)
    (hPole : HPole h₀ h₁ hA hdet D hD hForm) (u : Γ(M h₀ h₁ hA hdet D hD,⊤)) :=
  (witnessTopCoefficientRead_firstPair h₀ h₁ hA hdet D hD hForm hCoeff u).trans
    (witnessTopCoefficientRead_secondPair h₀ h₁ hA hdet D hD hForm hPole u)

#print axioms witnessTopCoefficientRead_comparison

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
