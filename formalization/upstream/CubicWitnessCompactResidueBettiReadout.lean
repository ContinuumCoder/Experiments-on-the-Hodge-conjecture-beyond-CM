import MumfordUpstream.CubicWitnessStrictLogRegularClass
import MumfordUpstream.CubicWitnessFilteredResidueLift

/-! Reading the compact residue after removing its actual signed
pushforward recovers the class of the original strict truncation. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory TopologicalSpace
open CubicAlgebraicFormsModel
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open MumfordUpstream.ProjectiveBettiPure
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.FiltrationExtension
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3850000
set_option maxRecDepth 13500

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)
  (hForm : WitnessResidueNormalEquations h₀ h₁ hA hdet D)

private abbrev hS := witnessStrictSmooth_of_normalEquations h₀ h₁ hA hdet D hD hForm
private abbrev V := witnessStrictProjectiveVariety h₀ h₁ hA hdet D hD (hS h₀ h₁ hA hdet D hD hForm)
private abbrev X := (V h₀ h₁ hA hdet D hD hForm).toOver
private abbrev A := (witnessCompactModification h₀ h₁ hA hdet D hD).globalModel.toTopCat
private abbrev R := witnessCompactResidueTwoTermSequence h₀ h₁ hA hdet D hD hForm
private abbrev B := AddCommGrpCat.{0}
private abbrev Sh (Z : TopCat.{0}) := Z.Sheaf B
private abbrev Γ (Z : TopCat.{0}) := Sheaf.Γ (Opens.grothendieckTopology Z) B
local instance residueReadoutAdditive : HasDerivedCategory.{1} B := HasDerivedCategory.standard _
local instance residueReadoutTopSheaf (Z : TopCat.{0}) : HasDerivedCategory.{1} (Sh Z) :=
  HasDerivedCategory.standard _
local instance residueReadoutSectionsAdditive (Z : TopCat.{0}) : (Γ Z).Additive :=
  (constantSheafΓAdj (Opens.grothendieckTopology Z) B).right_adjoint_additive
private abbrev H (Z : TopCat.{0}) (n : ℤ) :=
  DerivedCategory.Plus.Q ⋙ (Γ Z).rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor B n

def witnessCompactStrictResidueRegularBetti :=
  (witnessCompactStrictResiduePlacementIso h₀ h₁ hA hdet D hD hForm).inv ≫
    witnessStrictResidueRegularBetti h₀ h₁ hA hdet D hD hForm

theorem witnessCompactStrictResidueRegularBetti_algebraicTruncation
    (a : algebraicTruncatedCohomology (X h₀ h₁ hA hdet D hD hForm) 4 3)
    (w : (H (A h₀ h₁ hA hdet D hD) 5).obj (R h₀ h₁ hA hdet D hD hForm).X₂)
    (hw : (H (A h₀ h₁ hA hdet D hD) 5).map (R h₀ h₁ hA hdet D hD hForm).g w =
      witnessStrictLogF3ResidueTarget h₀ h₁ hA hdet D hD hForm
        (witnessStrictAlgebraicF3LogClass h₀ h₁ hA hdet D hD hForm a)) :
    witnessCompactStrictResidueRegularBetti h₀ h₁ hA hdet D hD hForm
      ((H (A h₀ h₁ hA hdet D hD) 5).map (R h₀ h₁ hA hdet D hD hForm).g w) =
    schemeBettiMap (ModuleCat.of ℂ ℂ) 4 (witnessOriginalRegularInStrict h₀ h₁ hA hdet D hD)
      (projectiveTruncationBettiClass (V h₀ h₁ hA hdet D hD hForm) 4 3 a) := by
  rw [hw]
  let r := witnessStrictResidueRegularBetti h₀ h₁ hA hdet D hD hForm
  let z := witnessStrictAlgebraicF3LogClass h₀ h₁ hA hdet D hD hForm a
  have he := ConcreteCategory.congr_hom (witnessStrictLogF3ResidueTarget_cancel h₀ h₁ hA hdet D hD hForm) z
  exact (congrArg r he).trans (witnessStrictResidueRegularBetti_algebraicTruncation h₀ h₁ hA hdet D hD hForm a)

#print axioms witnessCompactStrictResidueRegularBetti_algebraicTruncation

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
