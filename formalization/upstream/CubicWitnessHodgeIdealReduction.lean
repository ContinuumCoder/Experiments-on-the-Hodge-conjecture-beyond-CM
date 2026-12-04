import MumfordUpstream.CubicHodgeIdealPoleComparison
import MumfordUpstream.CubicClassicalHodgeComparison

/-! The fixed witness Hodge calculation through the local Hodge ideals.
The remaining inputs are the cohomological Hodge comparisons. -/

namespace MumfordUpstream.CubicIntrinsicOddComplement

open CategoryTheory
open MumfordUpstream.CubicProjectiveTopology MumfordUpstream.CubicAmbientTopology
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open OAI.LinearAlgebra.Foundations.HodgeStructureOf.HodgeStructure

noncomputable section

set_option backward.isDefEq.respectTransparency false

private abbrev δ := relativeCohomologyConnecting (ModuleCat.of ℂ ℂ) ambientTop
  (ambientComplement : Set ambientTop) 5

/-- Analytic Hodge-ideal terms and the strict Hodge comparison of the
localization sequence imply the fixed period's vanishing. -/
theorem witnessOddF3_zero_of_localHodgeIdeals
    (A : WitnessHodgeIdealTerms)
    (F : ℤ → Submodule ℂ ComplexWitnessIH4)
    (Fcompl : Submodule ℂ WitnessComplementBetti5) (Frel : Submodule ℂ WitnessRelativeBetti6)
    (hFcompl : Fcompl ≤ A.filteredBettiMap.hom.range)
    (hSupportTate : (F 3 ⊓ compactWitnessOddIH4).map compactIntrinsicComplexIH4ToRelative ≤ Frel)
    (hStrict : Fcompl.map δ.hom = Frel ⊓ δ.hom.range) :
    F 3 ⊓ compactWitnessOddIH4 = ⊥ :=
  compactIntrinsicOddFiltration_eq_bot_of_strict_pole_inclusion F Fcompl Frel hSupportTate hStrict
    (hFcompl.trans A.filteredBettiRange_le_native)

/-- The same comparison gives middle Hodge type for every actual odd
rational class on the compact witness. -/
theorem witnessOdd_type22_of_localHodgeIdeals
    (A : WitnessHodgeIdealTerms)
    (H : Pure compactWitnessIH4 4) (F : ℤ → Submodule ℂ ComplexWitnessIH4)
    (Fcompl : Submodule ℂ WitnessComplementBetti5) (Frel : Submodule ℂ WitnessRelativeBetti6)
    (hFcompl : Fcompl ≤ A.filteredBettiMap.hom.range)
    (hSupportTate : (F 3 ⊓ compactWitnessOddIH4).map compactIntrinsicComplexIH4ToRelative ≤ Frel)
    (hStrict : Fcompl.map δ.hom = Frel ⊓ δ.hom.range)
    (hLevel : ∀ p q : ℕ, 3 ≤ p → H.piece p q ≤ F 3)
    (hDeck : ∀ (p q : ℕ) {x}, x ∈ H.piece p q → compactWitnessSignComplexIH4 x ∈ H.piece p q)
    (x : compactWitnessIH4) (hx : compactWitnessSignIH4 x = -x) : x ∈ H.hodgeClasses 2 :=
  compactWitnessOdd_rational_hodge_of_filtered_zero H F hLevel hDeck
    (witnessOddF3_zero_of_localHodgeIdeals A F Fcompl Frel hFcompl hSupportTate hStrict) x hx

#print axioms witnessOdd_type22_of_localHodgeIdeals

end
end MumfordUpstream.CubicIntrinsicOddComplement

