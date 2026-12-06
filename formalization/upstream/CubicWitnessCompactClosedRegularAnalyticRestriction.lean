import MumfordUpstream.CubicWitnessRegularClosedAnalyticPushforward
import MumfordUpstream.CubicWitnessClosedShiftedResidueReadout
import MumfordUpstream.ClosedAnalyticResidueRestriction

/-! The restriction of the compact closed residue class through the
actual regular analytic ambient and its actual closed divisor. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open CubicAlgebraicFormsModel CubicAmbientTopology CubicAmbientSeparation CubicProjectiveTopology
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open MumfordUpstream.LastTermHypercohomologyPushforward
open MumfordUpstream.HypercohomologyCochainShift
open MumfordUpstream.ClosedZariskiHypercohomology
open MumfordUpstream.AdditiveHolomorphicBettiReadout
open MumfordUpstream.NativeAnalyticBettiCohomology
open MumfordUpstream.ZariskiLowDegreeLeray
open MumfordUpstream.PositiveCochainDerivedDirectImage
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicTopology.Cohomology.Singular.ChartLocalContractible
open scoped Manifold ContDiff

noncomputable section
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3800000
set_option maxRecDepth 13000

private abbrev B := AddCommGrpCat.{0}
private abbrev Sh (Z : TopCat.{0}) := Z.Sheaf B
private abbrev Γ (Z : TopCat.{0}) := Sheaf.Γ (Opens.grothendieckTopology Z) B
private abbrev P {X Y : TopCat.{0}} (f : X ⟶ Y) := TopCat.Sheaf.pushforward B f
local instance closedRAnalyticAdditive : HasDerivedCategory.{1} B := HasDerivedCategory.standard _
local instance closedRAnalyticSheafDerived (Z : TopCat.{0}) : HasDerivedCategory.{1} (Sh Z) :=
  HasDerivedCategory.standard _
local instance closedRAnalyticSectionsAdditive (Z : TopCat.{0}) : (Γ Z).Additive :=
  (constantSheafΓAdj (Opens.grothendieckTopology Z) B).right_adjoint_additive
local instance closedRAnalyticPushAdditive {X Y : TopCat.{0}} (f : X ⟶ Y) : (P f).Additive := ⟨by intros; rfl⟩
local instance closedRAnalyticPushZero {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (P f).PreservesZeroMorphisms := ⟨by intros; rfl⟩
local instance closedRAnalyticPushInj {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (P f).PreservesInjectiveObjects := sheafPushforward_preservesInjectiveObjects f

private abbrev Y := witnessOriginalRegularOver
private abbrev T := schemePointSpace Y
private abbrev W := TopCat.of (schemeComplexPoints witnessRegularAmbientOver)
private abbrev E := RegularSmoothness.NativeModel Y
private abbrev i := schemeComplexPointsFunctor.map witnessRegularDivisorInclusion
local instance closedRAnalyticAmbientDerived : HasDerivedCategory.{1} (Sh W) := HasDerivedCategory.standard _
local instance closedRAnalyticAmbientΓ : (Γ W).Additive :=
  (constantSheafΓAdj (Opens.grothendieckTopology W) B).right_adjoint_additive
local instance closedRAnalyticChart : ChartedSpace E T :=
  inferInstanceAs (ChartedSpace E (schemeComplexPoints Y))
local instance closedRAnalyticManifold : IsManifold 𝓘(ℂ,E) ∞ T :=
  inferInstanceAs (IsManifold 𝓘(ℂ,E) ∞ (schemeComplexPoints Y))
local instance closedRAnalyticFiniteR : FiniteDimensional ℝ E := inferInstanceAs (FiniteDimensional ℝ (Fin _ → ℂ))
local instance closedRAnalyticFiniteC : FiniteDimensional ℂ E := inferInstanceAs (FiniteDimensional ℂ (Fin _ → ℂ))
local instance closedRAnalyticContractible : StronglyLocallyContractibleSpace T :=
  stronglyLocallyContractibleSpace_of_chartedSpace E T
local instance closedRAnalyticMetric : MetrizableSpace T := by
  let : MetrizableSpace CompactAmbient := compactAmbient_metrizableSpace
  let : MetrizableSpace CompactWitness := witnessInclusion_isClosedEmbedding.isEmbedding.metrizableSpace
  exact witnessOriginalRegularPointHomeomorph.symm.isEmbedding.metrizableSpace

private abbrev K := positiveComplex witnessRegularAnalyticClosedCochains
private abbrev L := additiveHolomorphicPlus T E

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)
  (hForm : WitnessResidueNormalEquations h₀ h₁ hA hdet D)

private abbrev A := (witnessCompactModification h₀ h₁ hA hdet D hD).globalModel.toTopCat
private abbrev k := witnessRegularAnalytificationToCompactZariski h₀ h₁ hA hdet D hD
private abbrev R := witnessCompactResidueTwoTermSequence h₀ h₁ hA hdet D hD hForm

def witnessCompactClosedRegularAnalyticRestriction :=
  closedAnalyticResidueRestriction i (k h₀ h₁ hA hdet D hD)
    (witnessRegularClosedAnalyticPath h₀ h₁ hA hdet D hD) witnessRegularClosedHolomorphicPlusIso
    (witnessCompactClosedResidueRestriction h₀ h₁ hA hdet D hD hForm)

set_option linter.defProp false in
def witnessCompactClosedRegularAnalyticRestriction_Betti :=
  let s := (hypercohomologyCochainShiftIso (Γ T) (-1) 5 4 (by decide)).hom.app L
  let b := (additiveHolomorphicBettiIso T E 4).hom
  let h := closedAnalyticResidueRestriction_readout i (k h₀ h₁ hA hdet D hD)
    (witnessRegularClosedAnalyticPath h₀ h₁ hA hdet D hD) witnessRegularClosedHolomorphicPlusIso
    (witnessCompactClosedResidueRestriction h₀ h₁ hA hdet D hD hForm)
  (congrArg (· ≫ s ≫ b) h).trans
    (witnessCompactClosedResidueRestriction_Betti h₀ h₁ hA hdet D hD hForm)

#print axioms witnessCompactClosedRegularAnalyticRestriction_Betti

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
