import MumfordUpstream.CubicCompactAffineComplexPoints
import MumfordUpstream.GaussianCompactMarkedFibre
import OAI.AlgebraicGeometry.ComplexPoints.Analytic.OpenImmersion

/-! Ordinary complex points of the marked native Gaussian fiber
in the compact analytic cubic used for comparison. -/

namespace MumfordUpstream.GaussianCompactCubicChart

open AlgebraicGeometry CategoryTheory Limits Topology
open CubicCompactAffineChart CubicRelativePurity CubicAmbientTopology
open Mumford.Cubic Mumford.CubicPlaneConfiguration Mumford.GaussianCubicInfinityChart
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section

set_option maxHeartbeats 425000

variable (p : IncidenceIndex → ℂ)
    (hp : Function.Injective p)
    (h₀ : (branchPlaneRows p).entries 0 2 ≠ 0)
    (h₁ : (branchPlaneRows p).entries 1 2 ≠ 0)
    (hdet : determinantRatio (branchPlaneRows p) ≠ 0)
    (r : RootParameterCharacter)

private abbrev F := originalGaussianFibre p r
private abbrev B := CompactAffineRing (cubicCoefficientsAt p (rootCubicParameter r))
private abbrev M := markedCompactAffineChart p (rootCubicParameter r)

private abbrev Fover := Over.mk (pullback.snd _ _ : F p r ⟶ Spec (.of ℂ))
private abbrev Mover := Over.mk
  (pullback.snd _ _ ≫ fixedCubicAffineStructure p (rootCubicParameter r) : M p r ⟶ Spec (.of ℂ))

private def comparisonOver : Fover p r ≅ Mover p r :=
  Over.isoMk (originalGaussianFibreCompactIso p hp h₀ h₁ hdet r)
    (originalGaussianFibreCompactIso_structure p hp h₀ h₁ hdet r)

private def chartInclusionOver : Mover p r ⟶ affineSchemeOver ℂ (B p r) :=
  Over.homMk (pullback.snd _ _) rfl

private theorem chartInclusionOver_open : IsOpenImmersion (chartInclusionOver p r).left := by
  change IsOpenImmersion (pullback.snd (markedAlgebraicCubicChartOpen p).left
    (cubicChartSpecializationMap p (rootCubicParameter r)))
  exact MorphismProperty.pullback_snd _ _ (markedAlgebraicCubicChartOpen_isOpenImmersion p)

private abbrev gaussToPatch := (comparisonOver p hp h₀ h₁ hdet r).hom ≫ chartInclusionOver p r

private theorem gaussToPatch_open : IsOpenImmersion (gaussToPatch p hp h₀ h₁ hdet r).left := by
  change IsOpenImmersion ((comparisonOver p hp h₀ h₁ hdet r).hom.left ≫ (chartInclusionOver p r).left)
  have h : IsIso (comparisonOver p hp h₀ h₁ hdet r).hom.left :=
    inferInstanceAs (IsIso ((Over.forget (Spec (.of ℂ))).map (comparisonOver p hp h₀ h₁ hdet r).hom))
  exact MorphismProperty.IsStableUnderComposition.comp_mem (P := @IsOpenImmersion) _ _
    (inferInstanceAs (IsOpenImmersion (comparisonOver p hp h₀ h₁ hdet r).hom.left)) (chartInclusionOver_open p r)

/-- The actual branch-free Gaussian complex points map to the indicated
patch of the compact analytic cubic at (lambda=r^4). -/
def originalGaussianAnalyticPatch :
    schemeComplexPoints (Fover p r) →
      {w : Set.range (projectivePatchMap true (0 : Fin 5)) //
        w.val ∈ cubicAnalyticLocus (cubicCoefficientsAt p (rootCubicParameter r))} :=
  (compactCubicAffineAnalyticPatch (cubicCoefficientsAt p (rootCubicParameter r))) ∘
    schemeComplexPoints.map (gaussToPatch p hp h₀ h₁ hdet r)

theorem originalGaussianAnalyticPatch_isOpenEmbedding :
    IsOpenEmbedding (originalGaussianAnalyticPatch p hp h₀ h₁ hdet r) := by
  have : IsOpenImmersion (gaussToPatch p hp h₀ h₁ hdet r).left :=
    gaussToPatch_open p hp h₀ h₁ hdet r
  unfold originalGaussianAnalyticPatch
  exact (compactCubicAffineAnalyticPatch (cubicCoefficientsAt p (rootCubicParameter r))).isOpenEmbedding.comp
    (schemeComplexPoints.isOpenEmbedding_map_of_isOpenImmersion (gaussToPatch p hp h₀ h₁ hdet r))

#print axioms originalGaussianAnalyticPatch_isOpenEmbedding

end

end MumfordUpstream.GaussianCompactCubicChart
