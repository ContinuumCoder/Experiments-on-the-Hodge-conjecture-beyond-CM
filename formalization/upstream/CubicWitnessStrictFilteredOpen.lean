import MumfordUpstream.CubicWitnessStrictProjectivity
import MumfordUpstream.CubicWitnessStrictIntegral
import MumfordUpstream.AlgebraicFilteredBettiOpen
import OAI.AlgebraicGeometry.Resolution.Blowups.SupportedBlowupSmoothGluing

/-! The algebraic third truncation on the compact strict divisor
restricts to the actual open over the regular locus of the cubic. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open CubicAlgebraicDivisorGlobal
open CubicAlgebraicAnalyticEquations (witnessCoefficients)
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Algebraic
open OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.FiltrationExtension
open OAI.AlgebraicGeometry.Foundations.Scheme.IntegralProjective
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.Analysis.DifferentialForms.Manifold.ManifoldDeRham
open MumfordUpstream.AlgebraicFilteredBettiOpen

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)

private abbrev X := witnessGlobalAlgebraicStrictTransform h₀ h₁ hA hdet D hD
private abbrev s := witnessStrictStructure h₀ h₁ hA hdet D hD

/-- The actual strict divisor, with its projective embedding and
its original structure morphism over the complex numbers. -/
def witnessStrictProjectiveVariety
    (hS : Smooth (s h₀ h₁ hA hdet D hD)) :
    IntegralProjectiveVariety :=
  ⟨witnessStrictSmoothProjective h₀ h₁ hA hdet D hD
    (Classical.choice CubicAmbientScroll.cubicAmbient_projectivePresentation) hS,
      witnessStrict_isIntegral h₀ h₁ hA hdet D hD⟩

def witnessStrictRegularOpen : (X h₀ h₁ hA hdet D hD).Opens :=
  (witnessGlobalAlgebraicStrictInclusion h₀ h₁ hA hdet D hD ≫
    (witnessCompactModification h₀ h₁ hA hdet D hD).toBase) ⁻¹ᵁ witnessModelOutside

/-- The regular open used for the truncated representatives is the
actual open of the original cubic, over the original ambient scheme. -/
theorem exists_witnessStrictRegularOpenIso :
    let d := cubicDivisorToAmbient witnessCoefficients
    let m := witnessCompactModification h₀ h₁ hA hdet D hD
    let J := witnessGlobalAlgebraicStrictInclusion h₀ h₁ hA hdet D hD
    let U := witnessStrictRegularOpen h₀ h₁ hA hdet D hD
    ∃ e : pullback witnessModelOutside.ι d ≅ U.toScheme,
      e.hom ≫ U.ι ≫ J ≫ m.toBase = pullback.snd witnessModelOutside.ι d ≫ d := by
  intro d m J U
  obtain ⟨f,H⟩ := witnessStrictOutside_isPullback h₀ h₁ hA hdet D hD
  let : IsOpenImmersion f := MorphismProperty.of_isPullback H.flip inferInstance
  have hr : f.opensRange = U := by
    rw [OAI.AlgebraicGeometry.Resolution.Blowups.SupportedBlowupSmoothGluing.Construction.opensRange_of_open_pullback
      _ _ _ _ H, ← m.outsideInclusion_preimage, ← Scheme.Hom.comp_preimage, m.outside.opensRange_ι]
    rfl
  let e := IsOpenImmersion.isoOfRangeEq f U.ι (by
    rw [← Scheme.Hom.coe_opensRange, hr, ← Scheme.Hom.coe_opensRange, U.opensRange_ι])
  have he : e.hom ≫ U.ι = f := IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  refine ⟨e,?_⟩
  change e.hom ≫ U.ι ≫ J ≫ m.toBase = pullback.snd m.outside.ι d ≫ d
  rw [← Category.assoc e.hom, he, ← Category.assoc f, H.w,
    Category.assoc, m.modelInclusion_toBase true]
  exact pullback.condition

variable [hS : Smooth (s h₀ h₁ hA hdet D hD)]

private abbrev V := witnessStrictProjectiveVariety h₀ h₁ hA hdet D hD hS
private abbrev U := witnessStrictRegularOpen h₀ h₁ hA hdet D hD
private abbrev W := Over.mk ((U h₀ h₁ hA hdet D hD).ι ≫ s h₀ h₁ hA hdet D hD)

def witnessStrictRegularInclusion :
    W h₀ h₁ hA hdet D hD ⟶ (V h₀ h₁ hA hdet D hD).toOver :=
  Over.homMk (U h₀ h₁ hA hdet D hD).ι rfl

private abbrev j := witnessStrictRegularInclusion h₀ h₁ hA hdet D hD

local instance : IsOpenImmersion (j h₀ h₁ hA hdet D hD).left :=
  inferInstanceAs (IsOpenImmersion (U h₀ h₁ hA hdet D hD).ι)

local instance : Smooth (W h₀ h₁ hA hdet D hD).hom :=
  inferInstanceAs (Smooth ((U h₀ h₁ hA hdet D hD).ι ≫ s h₀ h₁ hA hdet D hD))

local instance : MetrizableSpace (schemeComplexPoints (W h₀ h₁ hA hdet D hD)) := by
  let V₀ := V h₀ h₁ hA hdet D hD
  let : MetrizableSpace (schemeComplexPoints V₀.toOver) :=
    Projective.IntegrationDerivedClass.projectivePointIntegrationMetrizable V₀
  exact (schemeComplexPoints.isOpenEmbedding_map_of_isOpenImmersion (j h₀ h₁ hA hdet D hD)).isEmbedding.metrizableSpace

local instance : IsIntegral (W h₀ h₁ hA hdet D hD).left := by
  change IsIntegral (U h₀ h₁ hA hdet D hD).toScheme
  let : IsIntegral (X h₀ h₁ hA hdet D hD) := witnessStrict_isIntegral h₀ h₁ hA hdet D hD
  let : Nonempty (U h₀ h₁ hA hdet D hD).toScheme :=
    nonempty_witnessStrictInverseOutside h₀ h₁ hA hdet D hD
  exact isIntegral_of_isOpenImmersion (U h₀ h₁ hA hdet D hD).ι

local instance : IsIntegral (V h₀ h₁ hA hdet D hD).toOver.left := (V h₀ h₁ hA hdet D hD).property
local instance : Smooth (V h₀ h₁ hA hdet D hD).toOver.hom := hS
local instance : MetrizableSpace (schemeComplexPoints (V h₀ h₁ hA hdet D hD).toOver) :=
  Projective.IntegrationDerivedClass.projectivePointIntegrationMetrizable (V h₀ h₁ hA hdet D hD)

open OAI.NumberTheory.PadicHodge.GeometricComparison.FilteredComplexAdapter.FormsAdapter

/-- The third filtration on the actual degree-four compact Betti group,
defined via the algebraic de Rham comparison. -/
def witnessStrictBettiF3 : Submodule ℂ (Sheaves.betti (V h₀ h₁ hA hdet D hD).toOver 4) :=
  let Y₀ := V h₀ h₁ hA hdet D hD
  (filtration66 Y₀.toOver 4 3).map (Map.algebraicDeRhamBettiMap Y₀.toOver 4).hom

theorem witnessStrictBettiF3_iff_closedFilteredForm
    (a : Sheaves.betti (V h₀ h₁ hA hdet D hD).toOver 4) :
    a ∈ witnessStrictBettiF3 h₀ h₁ hA hdet D hD ↔
      let Y₀ := V h₀ h₁ hA hdet D hD
      ∃ α : manifoldClosedForms Y₀.analyticModel Y₀.analyticSpace 4,
        α.val ∈ ManifoldFormFiltration.Hodge.manifoldFormFiltration Y₀.analyticModel Y₀.analyticSpace 4 3 ∧
          (Y₀.deRhamBettiIso 4).hom (Y₀.deRhamClass 4 α) =
            Smooth.ReferenceCongruence.bettiDownEquiv Y₀.toOver 4 a := by
  let Y₀ := V h₀ h₁ hA hdet D hD
  let e := Smooth.ReferenceCongruence.bettiDownEquiv Y₀.toOver 4
  rw [← Projective.FilteredImage.Integration.projective_algebraicFiltration_image_iff Y₀ 4 3 (e a)]
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact ⟨u,hu,rfl⟩
  · rintro ⟨u,hu,he⟩
    exact ⟨u,hu,e.injective he⟩

/-- A compact Betti class in the third filtration has a truncated algebraic
representative after restriction to the exact regular open. -/
theorem witnessStrictBettiF3_restricts
    (a : Sheaves.betti (V h₀ h₁ hA hdet D hD).toOver 4)
    (ha : a ∈ witnessStrictBettiF3 h₀ h₁ hA hdet D hD) :
    let U₀ := W h₀ h₁ hA hdet D hD
    ∃ u : algebraicTruncatedCohomology U₀ 4 3,
      Map.algebraicDeRhamBettiMap U₀ 4 (algebraicTruncationClass U₀ 4 3 u) =
        Sheaves.bettiPullback (j h₀ h₁ hA hdet D hD) 4 a := by
  let Y₀ := V h₀ h₁ hA hdet D hD
  let j₀ := j h₀ h₁ hA hdet D hD
  obtain ⟨u,hu,heu⟩ := ha
  obtain ⟨z,hz⟩ := (filtration66_mem_iff_truncatedClass Y₀.toOver 4 3 u).mp hu
  refine ⟨restrictedTruncation j₀ 4 3 z,?_⟩
  rw [← bettiPullback_truncationClass j₀ 4 3 z,hz]
  exact congrArg (Sheaves.bettiPullback j₀ 4) heu

/-- The actual fourth de Rham class of a closed form in the third
Hodge filtration restricts to an algebraic truncated representative
over the complement of the two centres. -/
theorem witnessStrictFilteredRestriction
    (α : let V₀ := V h₀ h₁ hA hdet D hD
      manifoldClosedForms V₀.analyticModel V₀.analyticSpace 4)
    (hα : let V₀ := V h₀ h₁ hA hdet D hD
      α.val ∈ ManifoldFormFiltration.Hodge.manifoldFormFiltration V₀.analyticModel V₀.analyticSpace 4 3) :
    let V₀ := V h₀ h₁ hA hdet D hD
    let j₀ := j h₀ h₁ hA hdet D hD
    let U₀ := W h₀ h₁ hA hdet D hD
    ∃ u : algebraicTruncatedCohomology U₀ 4 3,
      Map.algebraicDeRhamBettiMap U₀ 4 (algebraicTruncationClass U₀ 4 3 u) =
        Sheaves.bettiPullback j₀ 4 ((Smooth.ReferenceCongruence.bettiDownEquiv V₀.toOver 4).symm
          ((V₀.deRhamBettiIso 4).hom (V₀.deRhamClass 4 α))) := by
  exact exists_algebraicOpenTruncation_of_projectiveFilteredForm _ (j h₀ h₁ hA hdet D hD) 4 3 α hα

#print axioms witnessStrictProjectiveVariety
#print axioms exists_witnessStrictRegularOpenIso
#print axioms witnessStrictFilteredRestriction
#print axioms witnessStrictBettiF3_iff_closedFilteredForm
#print axioms witnessStrictBettiF3_restricts

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
