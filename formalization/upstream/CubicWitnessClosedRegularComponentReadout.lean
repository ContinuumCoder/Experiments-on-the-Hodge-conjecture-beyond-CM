import MumfordUpstream.CubicWitnessCompactClosedRegularAnalyticRestriction
import MumfordUpstream.ClosedAnalyticResidueComponents

/-! Read the closed part of the compact lift after analytic
restriction and the signed degree placement. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace HomologicalComplex
open CubicAlgebraicAmbient CubicAlgebraicFormsModel
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open MumfordUpstream.ClosedZariskiHypercohomology MumfordUpstream.PositiveCochainDerivedDirectImage
open MumfordUpstream.NativeHolomorphicSheafPullback MumfordUpstream.AdditiveHolomorphicBettiReadout
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open scoped Manifold ContDiff

noncomputable section
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000
set_option maxRecDepth 14000

private abbrev B := AddCommGrpCat.{0}
private abbrev D₀ := witnessOriginalRegularOver
private abbrev T := schemeComplexPointsFunctor.obj D₀
private abbrev E := RegularSmoothness.NativeModel D₀
private abbrev i := schemeComplexPointsFunctor.map witnessRegularDivisorInclusion
private abbrev P {X Y : TopCat.{0}} (f : X ⟶ Y) := TopCat.Sheaf.pushforward B f
local instance closedRegularComponentPAdd {X Y : TopCat.{0}} (f : X ⟶ Y) : (P f).Additive :=
  ⟨by intros; rfl⟩
local instance closedRegularComponentChart : ChartedSpace E T :=
  inferInstanceAs (ChartedSpace E (schemeComplexPoints D₀))
local instance closedRegularComponentSmooth : IsManifold 𝓘(ℂ,E) ∞ T :=
  inferInstanceAs (IsManifold 𝓘(ℂ,E) ∞ (schemeComplexPoints D₀))

private abbrev F := witnessRegularAnalyticClosedCochains
private abbrev L := additiveHolomorphicPlus T E
private abbrev K := positiveComplex F
private abbrev I := ComplexShape.embeddingUpIntGE 0
private abbrev e := witnessRegularClosedHolomorphicPlusIso
private abbrev r (q : ℕ) := additiveHolomorphicDegreeRead (M := (T : Type)) (E := E) q
private abbrev σ (q : ℕ) := SignedResidueCochainSequence.positiveShiftedResidueSourceRead F q

private theorem cancelRead {C : Type*} [Category C] {A B F : C}
    (s : A ≅ B) {u : A ⟶ F} {v : F ⟶ B} (h : s.inv ≫ u ≫ v = 𝟙 B) :
    u ≫ v = s.hom := by
  apply (cancel_epi s.inv).mp
  rw [h,s.inv_hom_id]

set_option linter.defProp false in
private def closedRegularIso_three :=
  cancelRead (σ 3) (witnessRegularClosedHolomorphicPlusIso_read 3)

set_option linter.defProp false in
private def closedRegularIso_four :=
  cancelRead (σ 4) (witnessRegularClosedHolomorphicPlusIso_read 4)

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)
  (hForm : WitnessResidueNormalEquations h₀ h₁ hA hdet D)

set_option linter.defProp false in
def witnessCompactClosedRegularAnalyticRestriction_four :=
  closedAnalyticResidueRestriction_component_read i
    (witnessRegularAnalytificationToCompactZariski h₀ h₁ hA hdet D hD)
    (witnessRegularClosedAnalyticPath h₀ h₁ hA hdet D hD) e
    (witnessCompactClosedResidueRestriction h₀ h₁ hA hdet D hD hForm)
    4 (r 3).hom (σ 3).hom closedRegularIso_three

set_option linter.defProp false in
def witnessCompactClosedRegularAnalyticRestriction_five :=
  closedAnalyticResidueRestriction_component_read i
    (witnessRegularAnalytificationToCompactZariski h₀ h₁ hA hdet D hD)
    (witnessRegularClosedAnalyticPath h₀ h₁ hA hdet D hD) e
    (witnessCompactClosedResidueRestriction h₀ h₁ hA hdet D hD hForm)
    5 (r 4).hom (σ 4).hom closedRegularIso_four

#print axioms witnessCompactClosedRegularAnalyticRestriction_four
#print axioms witnessCompactClosedRegularAnalyticRestriction_five

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
