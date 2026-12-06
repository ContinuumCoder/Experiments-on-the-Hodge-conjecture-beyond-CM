import MumfordUpstream.CubicWitnessResidueHypercohomology
import MumfordUpstream.CartierResidueCochainComponents

/-! The compact residue cochain agrees in degrees four and five with
the original Cartier residue coefficient maps. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace HomologicalComplex
open CubicAlgebraicFormsModel AlgebraicExteriorModuleSheaf
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000
set_option maxRecDepth 13000

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)
  (hForm : WitnessResidueNormalEquations h₀ h₁ hA hdet D)

private abbrev Y : Over complexBase := Over.mk (witnessModificationStructure h₀ h₁ hA hdet D hD)
private abbrev i := witnessGlobalAlgebraicStrictInclusion h₀ h₁ hA hdet D hD
private abbrev E := compactCubicExceptionalIdeal h₀ h₁ hA hdet D hD
private abbrev J := witnessStrictCartier_of_normalEquations h₀ h₁ hA hdet D hD hForm

local instance witnessResidueCoeffClosed : IsClosedImmersion (i h₀ h₁ hA hdet D hD) :=
  inferInstanceAs (IsClosedImmersion (witnessGlobalStrictParameter h₀ h₁ hA hdet D hD).imageι)

private theorem excBasis : Opens.IsBasis (Set.range (fun U : AffineLogDifferentialChart
    (Y h₀ h₁ hA hdet D hD) (E h₀ h₁ hA hdet D hD) => U.U.1)) := by
  let : Smooth (Y h₀ h₁ hA hdet D hD).hom := witnessModificationStructure_smooth h₀ h₁ hA hdet D hD
  exact affineLogDifferentialChart_isBasis _ _ (witnessCompactExceptionalIdeal_locallyRegularPrincipal h₀ h₁ hA hdet D hD)

set_option linter.defProp false in
def witnessCompactResidueTwoTermSequence_g_four :=
  cartierResidueTwoTermSequence_g_previous (Y := Y h₀ h₁ hA hdet D hD) (i := i h₀ h₁ hA hdet D hD)
    (E := E h₀ h₁ hA hdet D hD)
    (witnessCompactCrossingIdeal_isInvertible h₀ h₁ hA hdet D hD (J h₀ h₁ hA hdet D hD hForm))
    (witnessStrictBoundaryIdeal_isInvertible h₀ h₁ hA hdet D hD) 3
    (witnessResidueBasis h₀ h₁ hA hdet D hD hForm)
    (witnessCompactExceptionalIdeal_isInvertible h₀ h₁ hA hdet D hD)
    (witnessAdditionalBasis h₀ h₁ hA hdet D hD (J h₀ h₁ hA hdet D hD hForm))
    (excBasis h₀ h₁ hA hdet D hD) (witnessCompactCrossingLogBasis h₀ h₁ hA hdet D hD hForm)
    (witnessStrictExceptionalLogBasis h₀ h₁ hA hdet D hD hForm) 5

set_option linter.defProp false in
def witnessCompactResidueTwoTermSequence_g_five :=
  cartierResidueTwoTermSequence_g_last (Y := Y h₀ h₁ hA hdet D hD) (i := i h₀ h₁ hA hdet D hD)
    (E := E h₀ h₁ hA hdet D hD)
    (witnessCompactCrossingIdeal_isInvertible h₀ h₁ hA hdet D hD (J h₀ h₁ hA hdet D hD hForm))
    (witnessStrictBoundaryIdeal_isInvertible h₀ h₁ hA hdet D hD) 3
    (witnessResidueBasis h₀ h₁ hA hdet D hD hForm)
    (witnessCompactExceptionalIdeal_isInvertible h₀ h₁ hA hdet D hD)
    (witnessAdditionalBasis h₀ h₁ hA hdet D hD (J h₀ h₁ hA hdet D hD hForm))
    (excBasis h₀ h₁ hA hdet D hD) (witnessCompactCrossingLogBasis h₀ h₁ hA hdet D hD hForm)
    (witnessStrictExceptionalLogBasis h₀ h₁ hA hdet D hD hForm) 5

#print axioms witnessCompactResidueTwoTermSequence_g_four
#print axioms witnessCompactResidueTwoTermSequence_g_five

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient

