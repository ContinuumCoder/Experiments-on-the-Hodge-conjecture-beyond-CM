import MumfordUpstream.CubicWitnessStrictResidueAnalyticCoefficients
import MumfordUpstream.CubicWitnessClosedRegularComponentReadout
import MumfordUpstream.CubicWitnessStrictResiduePlacementComponents
import MumfordUpstream.ClosedShiftedResidueOrdinaryComponents

/-! The closed restriction of the compact signed residue has the
ordinary coefficients of the original regular divisor. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace HomologicalComplex
open CubicAlgebraicFormsModel CubicAmbientTopology CubicAmbientSeparation CubicProjectiveTopology
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open MumfordUpstream.ClosedZariskiHypercohomology
open MumfordUpstream.PositiveCochainDerivedDirectImage MumfordUpstream.TwoTermResidueSequence
open MumfordUpstream.AdditiveHolomorphicBettiReadout MumfordUpstream.NativeHolomorphicSheafPullback
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open scoped Manifold ContDiff

noncomputable section
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000
set_option maxRecDepth 15500

private abbrev B := AddCommGrpCat.{0}
private abbrev Y := witnessOriginalRegularOver
private abbrev T := schemeComplexPointsFunctor.obj Y
private abbrev E := RegularSmoothness.NativeModel Y
private abbrev P {X Y : TopCat.{0}} (f : X ⟶ Y) := TopCat.Sheaf.pushforward B f
local instance closedOrdinaryComponentPushAdd {X Y : TopCat.{0}} (f : X ⟶ Y) : (P f).Additive :=
  ⟨by intros; rfl⟩
local instance closedOrdinaryComponentChart : ChartedSpace E T :=
  inferInstanceAs (ChartedSpace E (schemeComplexPoints Y))
local instance closedOrdinaryComponentSmooth : IsManifold 𝓘(ℂ,E) ∞ T :=
  inferInstanceAs (IsManifold 𝓘(ℂ,E) ∞ (schemeComplexPoints Y))

private abbrev r (q : ℕ) := additiveHolomorphicDegreeRead (M := (T : Type)) (E := E) q

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)
  (hForm : WitnessResidueNormalEquations h₀ h₁ hA hdet D)

private abbrev j := (witnessOriginalRegularInStrict h₀ h₁ hA hdet D hD).left.base
private abbrev i := (witnessGlobalAlgebraicStrictInclusion h₀ h₁ hA hdet D hD).base
private abbrev g := Analytification.Base.analytificationMap Y ≫ j h₀ h₁ hA hdet D hD
private abbrev hs := witnessStrictSmooth_of_normalEquations h₀ h₁ hA hdet D hD hForm
private abbrev V := witnessStrictProjectiveVariety h₀ h₁ hA hdet D hD (hs h₀ h₁ hA hdet D hD hForm)
private abbrev X : Over complexBase := Over.mk (witnessStrictStructure h₀ h₁ hA hdet D hD)

private abbrev τ := witnessStrictResidueToRegularHolomorphic h₀ h₁ hA hdet D hD hForm
private abbrev d := witnessStrictResidueDifferential h₀ h₁ hA hdet D hD hForm
private abbrev t := witnessCompactStrictResidueCochainPlacementIso h₀ h₁ hA hdet D hD hForm

private theorem joinClosedDegreeRead {C : Type*} [Category C] {A D B U V W : C}
    (z : A ⟶ U) (s : U ⟶ V) (v : V ⟶ W) {f : A ⟶ D} {r : D ⟶ B} {q : W ⟶ B}
    {t : A ⟶ W} (h₁ : f ≫ r = z ≫ s ≫ v ≫ q) (h₂ : z ≫ s ≫ v = t) : f ≫ r = t ≫ q := by
  rw [h₁,← Category.assoc s v,← Category.assoc z,h₂]

private abbrev g' := g h₀ h₁ hA hdet D hD ≫ i h₀ h₁ hA hdet D hD
private abbrev C' := additiveHolomorphicPlus T E
private abbrev σ (k : ℤ) := (P (g' h₀ h₁ hA hdet D hD)).map
  (plusCochainShiftComponentIso C' (-1) k).hom

set_option linter.defProp false in
def witnessCompactClosedOrdinaryCoefficient_four :=
  letI : IsIntegral (X h₀ h₁ hA hdet D hD).left :=
    (V h₀ h₁ hA hdet D hD hForm).property
  letI : Smooth (X h₀ h₁ hA hdet D hD).hom := hs h₀ h₁ hA hdet D hD hForm
  letI : MetrizableSpace (schemeComplexPoints (X h₀ h₁ hA hdet D hD)) :=
    Projective.IntegrationDerivedClass.projectivePointIntegrationMetrizable
      (V h₀ h₁ hA hdet D hD hForm)
  closedShiftedResidueRestriction_component_ordinary (g h₀ h₁ hA hdet D hD)
    (i h₀ h₁ hA hdet D hD) rfl (t h₀ h₁ hA hdet D hD hForm)
    (τ h₀ h₁ hA hdet D hD hForm) 4 (r 3).hom
    (twoTermPreviousTermIso (d h₀ h₁ hA hdet D hD hForm) 4)
    (witnessStrictRegularLogAnalyticCoefficient h₀ h₁ hA hdet D hD 3) _
    (witnessStrictResidueRegularHolomorphic_three_read h₀ h₁ hA hdet D hD hForm)
    (witnessCompactStrictResiduePlacement_inv_f_four h₀ h₁ hA hdet D hD hForm)

set_option linter.defProp false in
def witnessCompactClosedOrdinaryCoefficient_five :=
  letI : IsIntegral (X h₀ h₁ hA hdet D hD).left :=
    (V h₀ h₁ hA hdet D hD hForm).property
  letI : Smooth (X h₀ h₁ hA hdet D hD).hom := hs h₀ h₁ hA hdet D hD hForm
  letI : MetrizableSpace (schemeComplexPoints (X h₀ h₁ hA hdet D hD)) :=
    Projective.IntegrationDerivedClass.projectivePointIntegrationMetrizable
      (V h₀ h₁ hA hdet D hD hForm)
  closedShiftedResidueRestriction_component_ordinary (g h₀ h₁ hA hdet D hD)
    (i h₀ h₁ hA hdet D hD) rfl (t h₀ h₁ hA hdet D hD hForm)
    (τ h₀ h₁ hA hdet D hD hForm) 5 (r 4).hom
    (twoTermLastTermIso (d h₀ h₁ hA hdet D hD hForm) 4)
    (witnessStrictRegularLogAnalyticCoefficient h₀ h₁ hA hdet D hD 4) _
    (witnessStrictResidueRegularHolomorphic_four_read h₀ h₁ hA hdet D hD hForm)
    (witnessCompactStrictResiduePlacement_inv_f_five h₀ h₁ hA hdet D hD hForm)

#print axioms witnessCompactClosedOrdinaryCoefficient_four
#print axioms witnessCompactClosedOrdinaryCoefficient_five

set_option linter.defProp false in
def witnessCompactClosedRegularOrdinaryCoefficient_four :=
  joinClosedDegreeRead ((witnessCompactClosedResidueRestriction h₀ h₁ hA hdet D hD hForm).hom.f 4)
    (σ h₀ h₁ hA hdet D hD 4) ((P (g' h₀ h₁ hA hdet D hD)).map (r 3).hom)
    (witnessCompactClosedRegularAnalyticRestriction_four h₀ h₁ hA hdet D hD hForm)
    (witnessCompactClosedOrdinaryCoefficient_four h₀ h₁ hA hdet D hD hForm)

set_option linter.defProp false in
def witnessCompactClosedRegularOrdinaryCoefficient_five :=
  joinClosedDegreeRead ((witnessCompactClosedResidueRestriction h₀ h₁ hA hdet D hD hForm).hom.f 5)
    (σ h₀ h₁ hA hdet D hD 5) ((P (g' h₀ h₁ hA hdet D hD)).map (r 4).hom)
    (witnessCompactClosedRegularAnalyticRestriction_five h₀ h₁ hA hdet D hD hForm)
    (witnessCompactClosedOrdinaryCoefficient_five h₀ h₁ hA hdet D hD hForm)

#print axioms witnessCompactClosedRegularOrdinaryCoefficient_four
#print axioms witnessCompactClosedRegularOrdinaryCoefficient_five

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient

