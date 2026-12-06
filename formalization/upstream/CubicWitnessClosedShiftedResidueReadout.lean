import MumfordUpstream.CubicWitnessCompactResidueBettiReadout
import MumfordUpstream.ClosedResidueShiftReadout

/-! Read the actual signed residue target on the regular cubic divisor
before or after passing to the closed direct image. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open CubicAlgebraicFormsModel CubicAmbientTopology CubicAmbientSeparation CubicProjectiveTopology
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration Mumford.TwoTermHypercohomology
open MumfordUpstream.LastTermHypercohomologyPushforward
open MumfordUpstream.HypercohomologyCochainShift
open MumfordUpstream.ClosedZariskiHypercohomology
open MumfordUpstream.AdditiveHolomorphicBettiReadout
open MumfordUpstream.NativeAnalyticBettiCohomology
open MumfordUpstream.ZariskiLowDegreeLeray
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
set_option maxHeartbeats 3500000
set_option maxRecDepth 12500

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)
  (hForm : WitnessResidueNormalEquations h₀ h₁ hA hdet D)

private abbrev B := AddCommGrpCat.{0}
private abbrev Sh (Z : TopCat.{0}) := Z.Sheaf B
private abbrev Γ (Z : TopCat.{0}) := Sheaf.Γ (Opens.grothendieckTopology Z) B
private abbrev P {X Y : TopCat.{0}} (f : X ⟶ Y) := TopCat.Sheaf.pushforward B f
local instance closedRShiftAdditive : HasDerivedCategory.{1} B := HasDerivedCategory.standard _
local instance closedRShiftSheafDerived (Z : TopCat.{0}) : HasDerivedCategory.{1} (Sh Z) :=
  HasDerivedCategory.standard _
local instance closedRShiftSectionsAdditive (Z : TopCat.{0}) : (Γ Z).Additive :=
  (constantSheafΓAdj (Opens.grothendieckTopology Z) B).right_adjoint_additive
local instance closedRShiftPushAdditive {X Y : TopCat.{0}} (f : X ⟶ Y) : (P f).Additive :=
  ⟨by intros; rfl⟩
local instance closedRShiftPushInj {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (P f).PreservesInjectiveObjects := sheafPushforward_preservesInjectiveObjects f

private abbrev A := (witnessCompactModification h₀ h₁ hA hdet D hD).globalModel.toTopCat
private abbrev R := witnessCompactResidueTwoTermSequence h₀ h₁ hA hdet D hD hForm
private abbrev Y := witnessOriginalRegularOver
private abbrev Z := schemePointSpace Y
private abbrev E := RegularSmoothness.NativeModel Y
private abbrev a := Analytification.Base.analytificationMap Y
private abbrev f := (witnessOriginalRegularInStrict h₀ h₁ hA hdet D hD).left.base
private abbrev i := (witnessGlobalAlgebraicStrictInclusion h₀ h₁ hA hdet D hD).base
private abbrev g := a ≫ f h₀ h₁ hA hdet D hD
private abbrev p := g h₀ h₁ hA hdet D hD ≫ i h₀ h₁ hA hdet D hD

local instance closedRShiftChart : ChartedSpace E Z :=
  inferInstanceAs (ChartedSpace E (schemeComplexPoints Y))
local instance closedRShiftManifold : IsManifold 𝓘(ℂ,E) ∞ Z :=
  inferInstanceAs (IsManifold 𝓘(ℂ,E) ∞ (schemeComplexPoints Y))
local instance closedRShiftFiniteR : FiniteDimensional ℝ E := inferInstanceAs (FiniteDimensional ℝ (Fin _ → ℂ))
local instance closedRShiftFiniteC : FiniteDimensional ℂ E := inferInstanceAs (FiniteDimensional ℂ (Fin _ → ℂ))
local instance closedRShiftContractible : StronglyLocallyContractibleSpace Z :=
  stronglyLocallyContractibleSpace_of_chartedSpace E Z
local instance closedRShiftMetric : MetrizableSpace Z := by
  let : MetrizableSpace CompactAmbient := compactAmbient_metrizableSpace
  let : MetrizableSpace CompactWitness := witnessInclusion_isClosedEmbedding.isEmbedding.metrizableSpace
  exact witnessOriginalRegularPointHomeomorph.symm.isEmbedding.metrizableSpace

private abbrev C := additiveHolomorphicPlus Z E

def witnessCompactClosedResidueRestriction :
    (R h₀ h₁ hA hdet D hD hForm).X₃ ⟶
      (P (p h₀ h₁ hA hdet D hD)).mapCochainComplexPlus.obj (C⟦(-1 : ℤ)⟧) :=
  closedShiftedResidueRestriction (i h₀ h₁ hA hdet D hD) (g h₀ h₁ hA hdet D hD) rfl
    (witnessCompactStrictResidueCochainPlacementIso h₀ h₁ hA hdet D hD hForm)
    (witnessStrictResidueToRegularHolomorphic h₀ h₁ hA hdet D hD hForm)

theorem witnessCompactClosedResidueRestriction_Betti :
    hypercohomologyAlongPushforward (P (p h₀ h₁ hA hdet D hD)) (Γ (A h₀ h₁ hA hdet D hD)) (Γ Z)
      (sheafPushforwardGlobalSectionsIso (p h₀ h₁ hA hdet D hD)) 5
      (witnessCompactClosedResidueRestriction h₀ h₁ hA hdet D hD hForm) ≫
      (hypercohomologyCochainShiftIso (Γ Z) (-1) 5 4 (by decide)).hom.app C ≫
      (additiveHolomorphicBettiIso Z E 4).hom =
    witnessCompactStrictResidueRegularBetti h₀ h₁ hA hdet D hD hForm := by
  let I := i h₀ h₁ hA hdet D hD
  let J := g h₀ h₁ hA hdet D hD
  let P₀ := p h₀ h₁ hA hdet D hD
  let r := witnessStrictResidueToRegularHolomorphic h₀ h₁ hA hdet D hD hForm
  let t := witnessCompactStrictResidueCochainPlacementIso h₀ h₁ hA hdet D hD hForm
  let V := A h₀ h₁ hA hdet D hD
  let e := (additiveHolomorphicBettiIso Z E 4).hom
  let hI : Topology.IsClosedEmbedding I := by
    let k := witnessGlobalAlgebraicStrictInclusion h₀ h₁ hA hdet D hD
    let : IsClosedImmersion k :=
      inferInstanceAs (IsClosedImmersion (witnessGlobalStrictParameter h₀ h₁ hA hdet D hD).imageι)
    exact k.isClosedEmbedding
  have h := closedShiftedResidueRestriction_readout I J (p := P₀) rfl t r hI
  rw [← Category.assoc]
  refine (congrArg (· ≫ e) h).trans ?_
  rw [witnessCompactStrictResidueRegularBetti,witnessCompactStrictResiduePlacementIso_inv,
    hypercohomologyCochainShiftIso_hom_app]
  simp only [Iso.trans_hom,Functor.mapIso_hom,Category.assoc] <;> rfl

#print axioms witnessCompactClosedResidueRestriction_Betti

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
