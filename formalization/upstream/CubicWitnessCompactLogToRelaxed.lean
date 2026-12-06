import MumfordUpstream.CubicWitnessResidueHypercohomology
import MumfordUpstream.CartierStrictToRelaxedComparison

/-! Global representatives for the relaxed logarithmic complex of the
compact modification. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace MvPolynomial Opposite
open CubicAlgebraicAmbient CubicAlgebraicFormsModel AlgebraicExteriorModuleSheaf
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration Mumford.TwoTermHypercohomology
open MumfordUpstream.TwoTermResidueSequence MumfordUpstream.ShiftedDerivedSingleCohomology
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.SheafCohomology

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4700000
set_option maxRecDepth 10000

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)
  (hForm : WitnessResidueNormalEquations h₀ h₁ hA hdet D)

private abbrev model := witnessCompactModification h₀ h₁ hA hdet D hD
private abbrev Y : Over complexBase := Over.mk (witnessModificationStructure h₀ h₁ hA hdet D hD)
private abbrev p := (model h₀ h₁ hA hdet D hD).toBase
private abbrev i := witnessGlobalAlgebraicStrictInclusion h₀ h₁ hA hdet D hD
private abbrev E := compactCubicExceptionalIdeal h₀ h₁ hA hdet D hD
private abbrev T := witnessCompactCrossingIdeal h₀ h₁ hA hdet D hD
private abbrev hE := witnessCompactExceptionalIdeal_isInvertible h₀ h₁ hA hdet D hD
private abbrev hI := witnessStrictCartier_of_normalEquations h₀ h₁ hA hdet D hD hForm
private abbrev hT := witnessCompactCrossingIdeal_isInvertible h₀ h₁ hA hdet D hD
  (hI h₀ h₁ hA hdet D hD hForm)

local instance witnessCompactRelaxedStrictClosed : IsClosedImmersion (i h₀ h₁ hA hdet D hD) :=
  inferInstanceAs (IsClosedImmersion (witnessGlobalStrictParameter h₀ h₁ hA hdet D hD).imageι)

private abbrev F := SheafOfModules.toSheaf (Y h₀ h₁ hA hdet D hD).left.ringCatSheaf

include hForm in
private theorem basisRelaxed :
    Opens.IsBasis (Set.range (fun U : CartierRelaxedSectionChart
      (Y h₀ h₁ hA hdet D hD) (i h₀ h₁ hA hdet D hD) (E h₀ h₁ hA hdet D hD) => U.U.1)) :=
  CartierResidueChart.relaxed_isBasis (Y := Y h₀ h₁ hA hdet D hD) (i := i h₀ h₁ hA hdet D hD)
    (E := E h₀ h₁ hA hdet D hD) (witnessResidueBasis h₀ h₁ hA hdet D hD hForm)

def witnessRelaxedDifferential :=
  cartierRelaxedDifferential (Z := Y h₀ h₁ hA hdet D hD) (E := E h₀ h₁ hA hdet D hD)
    (G := (i h₀ h₁ hA hdet D hD).ker) (hE h₀ h₁ hA hdet D hD) 4
    (CartierRelaxedSectionChart.additional_isBasis (Y := Y h₀ h₁ hA hdet D hD) (i := i h₀ h₁ hA hdet D hD)
      (E := E h₀ h₁ hA hdet D hD) (basisRelaxed h₀ h₁ hA hdet D hD hForm))

def witnessCompactResidueToRelaxed :
    (witnessCompactResidueTwoTermSequence h₀ h₁ hA hdet D hD hForm).X₂ ⟶
      twoTerm (witnessRelaxedDifferential h₀ h₁ hA hdet D hD hForm) 5 := by
  let hB := basisRelaxed h₀ h₁ hA hdet D hD hForm
  let hG := hT h₀ h₁ hA hdet D hD hForm
  let hB₀ := hE h₀ h₁ hA hdet D hD
  exact eqToHom (witnessCompactResidueTwoTermSequence_X₂ h₀ h₁ hA hdet D hD hForm) ≫
    twoTermHom ((F h₀ h₁ hA hdet D hD).map (strictLogToRelaxedFour (Y := Y h₀ h₁ hA hdet D hD) (i := i h₀ h₁ hA hdet D hD) (E := E h₀ h₁ hA hdet D hD) hB₀ hG hB))
      ((F h₀ h₁ hA hdet D hD).map (strictLogToRelaxedFive (Y := Y h₀ h₁ hA hdet D hD) (i := i h₀ h₁ hA hdet D hD) (E := E h₀ h₁ hA hdet D hD) hB₀ hG hB))
      (strictLogToRelaxed_comm (Y := Y h₀ h₁ hA hdet D hD) (i := i h₀ h₁ hA hdet D hD) (E := E h₀ h₁ hA hdet D hD) hB₀ hG hB) 5

#print axioms witnessCompactResidueToRelaxed

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
