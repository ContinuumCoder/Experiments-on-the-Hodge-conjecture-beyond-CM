import MumfordUpstream.CubicWitnessRelaxedFourDirectImage
import MumfordUpstream.CubicAmbientSimplePoleVanishing
import MumfordUpstream.CubicWitnessCompactLogToRelaxed
import OAI.AlgebraicGeometry.SheafCohomology.Cech.DerivedGlobalSections

/-! Global representatives for the relaxed logarithmic complex of the
compact modification. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace MvPolynomial Opposite
open CubicAlgebraicAmbient CubicAlgebraicFormsModel AlgebraicExteriorModuleSheaf
open CubicAlgebraicAnalyticEquations (witnessCoefficients)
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


private abbrev Ab := AddCommGrpCat.{0}
private abbrev Z := (Y h₀ h₁ hA hdet D hD).left
private abbrev J := Opens.grothendieckTopology (Z h₀ h₁ hA hdet D hD)
private abbrev Sh := Sheaf (J h₀ h₁ hA hdet D hD) Ab
private abbrev Γ₀ : Sh h₀ h₁ hA hdet D hD ⥤ Ab := Sheaf.Γ (J h₀ h₁ hA hdet D hD) Ab
private abbrev F := SheafOfModules.toSheaf (Z h₀ h₁ hA hdet D hD).ringCatSheaf

local instance relaxedGlobalRepresentativesAdditiveDerived : HasDerivedCategory.{1} Ab := HasDerivedCategory.standard _
local instance relaxedGlobalRepresentativesSheafDerived : HasDerivedCategory.{1} (Sh h₀ h₁ hA hdet D hD) := HasDerivedCategory.standard _
local instance relaxedGlobalRepresentativesSectionsAdditive : (Γ₀ h₀ h₁ hA hdet D hD).Additive :=
  (constantSheafΓAdj (J h₀ h₁ hA hdet D hD) Ab).right_adjoint_additive

include hForm in
private theorem witnessRelaxedFour_H1_zero :
    IsZero ((Sheaf.functorH (J h₀ h₁ hA hdet D hD) 1).obj
      ((F h₀ h₁ hA hdet D hD).obj (witnessRelaxedSimpleFour h₀ h₁ hA hdet D hD))) := by
  let L := witnessRelaxedSimpleFour h₀ h₁ hA hdet D hD
  let f := p h₀ h₁ hA hdet D hD
  let cmp := witnessRelaxedFourPushforwardToOriginal h₀ h₁ hA hdet D hD (hI h₀ h₁ hA hdet D hD hForm)
  let : IsIso cmp := witnessRelaxedFourPushforwardToOriginal_isIso h₀ h₁ hA hdet D hD hForm
  let H := (SheafOfModules.toSheaf cubicAmbientScheme.ringCatSheaf) ⋙
    Sheaf.functorH (Opens.grothendieckTopology cubicAmbientScheme) 1
  have hOriginal : IsZero (H.obj witnessOriginalSimplePoleModule) := by
    apply AddCommGrpCat.isZero_iff_subsingleton.mpr
    exact CubicAmbientSimplePoleVanishing.algebraicSimplePoleFourForms_acyclic witnessCoefficients 1
  exact ZariskiLowDegreeLeray.isZero_schemeCohomology_of_pushforward f L 1
    (fun k hk hle => (show k = 1 by omega) ▸ witnessRelaxedSimpleFour_R1_zero h₀ h₁ hA hdet D hD hForm)
    (hOriginal.of_iso (H.mapIso (asIso cmp)))

theorem witnessRelaxedGlobalRepresentatives_epi :
    Epi (lastTermGlobalSectionsMap (Γ₀ h₀ h₁ hA hdet D hD)
      (witnessRelaxedDifferential h₀ h₁ hA hdet D hD hForm) 5) := by
  let X := Z h₀ h₁ hA hdet D hD
  let G := Γ₀ h₀ h₁ hA hdet D hD
  let L := (F h₀ h₁ hA hdet D hD).obj (witnessRelaxedSimpleFour h₀ h₁ hA hdet D hD)
  have h := witnessRelaxedFour_H1_zero h₀ h₁ hA hdet D hD hForm
  have h' := h.of_iso (Cech.Compat.TopCat.Sheaf.H.addEquivRightDerivedGlobalSections
    (X := X.toTopCat) L 1).symm.toAddCommGrpIso
  exact lastTermGlobalSectionsMap_epi G (witnessRelaxedDifferential h₀ h₁ hA hdet D hD hForm) 5
    (h'.of_iso (shiftedSingleDerivedCohomologyIso G L 5 1))

#print axioms witnessRelaxedGlobalRepresentatives_epi

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
