import MumfordUpstream.CubicWitnessInteriorLift
import MumfordUpstream.CubicWitnessStrictFilteredOpen

/-! The algebraic filtered restriction on the compact strict divisor, written
on the original regular cubic and its actual singular Betti cohomology. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory TopologicalSpace
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open CubicProjectiveTopology CubicAmbientTopology CubicAmbientSeparation
open CubicAlgebraicAnalyticEquations (witnessCoefficients)
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Algebraic
open OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.FiltrationExtension
open OAI.AlgebraicGeometry.Foundations.Scheme.IntegralProjective
open OAI.AlgebraicTopology.Cohomology.Singular
open MumfordUpstream.AlgebraicFilteredBettiOpen
open OAI.NumberTheory.PadicHodge.GeometricComparison.FilteredComplexAdapter.FormsAdapter

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)
  (hS : Smooth (witnessStrictStructure h₀ h₁ hA hdet D hD))

private abbrev V := witnessStrictProjectiveVariety h₀ h₁ hA hdet D hD hS
private abbrev A := ModuleCat.of ℂ ℂ
private abbrev U := witnessOriginalRegularOver

private abbrev inclusion : U ⟶ (V h₀ h₁ hA hdet D hD hS).toOver :=
  witnessOriginalRegularIntoStrict h₀ h₁ hA hdet D hD

local instance : MetrizableSpace (schemeComplexPoints U) := by
  let : MetrizableSpace CompactAmbient := compactAmbient_metrizableSpace
  let : MetrizableSpace CompactWitness := witnessInclusion_isClosedEmbedding.isEmbedding.metrizableSpace
  exact witnessOriginalRegularPointHomeomorph.symm.isEmbedding.metrizableSpace

local instance : IsIntegral (V h₀ h₁ hA hdet D hD hS).toOver.left :=
  (V h₀ h₁ hA hdet D hD hS).property
local instance : Smooth (V h₀ h₁ hA hdet D hD hS).toOver.hom := hS
local instance : MetrizableSpace (schemeComplexPoints (V h₀ h₁ hA hdet D hD hS).toOver) :=
  Projective.IntegrationDerivedClass.projectivePointIntegrationMetrizable (V h₀ h₁ hA hdet D hD hS)

private abbrev e : TopCat.of compactWitnessRegularOpen ≅ TopCat.of (schemeComplexPoints U) :=
  TopCat.isoOfHomeo witnessOriginalRegularPointHomeomorph

/-- Restriction to the original regular cubic reads the truncated algebraic
class through the same open immersion as the middle intersection-cohomology
lift. The two sides are elements of the same raw singular cohomology group. -/
theorem witnessStrictF3_restricts_to_actual_regularBetti
    (a : Sheaves.betti (V h₀ h₁ hA hdet D hD hS).toOver 4)
    (ha : a ∈ witnessStrictBettiF3 h₀ h₁ hA hdet D hD (hS := hS)) :
    ∃ u : algebraicTruncatedCohomology U 4 3,
      Functor.singularCohomologyPullback A (witnessStrictRegularBettiInclusion h₀ h₁ hA hdet D hD) 4
        (Smooth.ReferenceCongruence.bettiDownEquiv _ 4 a) =
      Functor.singularCohomologyPullback A e.hom 4
        (Smooth.ReferenceCongruence.bettiDownEquiv U 4
          (Map.algebraicDeRhamBettiMap U 4 (algebraicTruncationClass U 4 3 u))) := by
  let j := inclusion h₀ h₁ hA hdet D hD hS
  let Y := V h₀ h₁ hA hdet D hD hS
  let g : TopCat.of (schemeComplexPoints U) ⟶ TopCat.of (schemeComplexPoints Y.toOver) :=
    TopCat.ofHom ⟨schemeComplexPoints.map j,schemeComplexPoints.continuous_map j⟩
  have hg : e.hom ≫ g = witnessStrictRegularBettiInclusion h₀ h₁ hA hdet D hD := by
    apply TopCat.ext
    intro x
    rfl
  obtain ⟨d,hd,hda⟩ := ha
  obtain ⟨u,hu⟩ := (filtration66_mem_iff_truncatedClass Y.toOver 4 3 d).mp hd
  refine ⟨restrictedTruncation j 4 3 u,?_⟩
  rw [← hg, Functor.singularCohomologyPullback_comp, ConcreteCategory.comp_apply,
    ← bettiPullback_truncationClass j 4 3 u, hu, hda]
  rfl

#print axioms witnessStrictF3_restricts_to_actual_regularBetti

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
