import MumfordUpstream.CubicWitnessStrictIntegral
import MumfordUpstream.CubicWitnessGlobalStrictLift
import OAI.AlgebraicTopology.Cohomology.Singular.Functor
import OAI.AlgebraicGeometry.Comparison.Betti.Smooth.ReferenceCongruence

/-! Identification of the strict divisor's two specified structure maps
identifies the exact complex point spaces used by the topological lift and
the algebraic filtration. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory
open CubicAlgebraicFormsModel CubicAmbientTopology
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicTopology.Cohomology.Singular.Basic
open OAI.AlgebraicTopology.Cohomology.Singular.Functor

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)

private abbrev X := witnessGlobalStrictTransformOver h₀ h₁ hA hdet D hD
private abbrev σ := witnessStrictStructure h₀ h₁ hA hdet D hD

theorem witnessStrictOver_eq : X h₀ h₁ hA hdet D hD = Over.mk (σ h₀ h₁ hA hdet D hD) := by
  change Over.mk (witnessGlobalAlgebraicStrictInclusion h₀ h₁ hA hdet D hD ≫
    (witnessCompactModification h₀ h₁ hA hdet D hD).toBase ≫
    (CubicAlgebraicBaseProjection.cubicAmbientProjection ≫ OAI.PiExponent.ProjectiveLine.structureMap ℂ)) = _
  rw [← cubicAmbient_structure_eq]

def witnessStrictCohomologyHodgeModelIsoWithCoefficients (K : Type) [Field K] (n : ℕ) :
    singularCohomology (ModuleCat.of K K) (TopCat.of (schemeComplexPoints (X h₀ h₁ hA hdet D hD))) n ≅
      singularCohomology (ModuleCat.of K K)
        (TopCat.of (schemeComplexPoints (Over.mk (σ h₀ h₁ hA hdet D hD)))) n :=
  let e := TopCat.isoOfHomeo (schemeComplexPoints.isoHomeomorph
    (eqToIso (witnessStrictOver_eq h₀ h₁ hA hdet D hD)))
  (singularCohomologyFunctor (ModuleCat.of K K) n).mapIso e.op.symm

abbrev witnessStrictCohomologyHodgeModelIso (n : ℕ) :=
  witnessStrictCohomologyHodgeModelIsoWithCoefficients h₀ h₁ hA hdet D hD ℚ n

/-- The ordinary complex Betti group used by the Thom map is identified
with the exact comparison target of filtered algebraic de Rham cohomology. -/
def witnessStrictComplexHodgeBettiEquiv (n : ℕ) :
    singularCohomology (ModuleCat.of ℂ ℂ) (TopCat.of (schemeComplexPoints (X h₀ h₁ hA hdet D hD))) n ≃ₗ[ℂ]
      OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.Sheaves.betti (Over.mk (σ h₀ h₁ hA hdet D hD)) n :=
  (witnessStrictCohomologyHodgeModelIsoWithCoefficients h₀ h₁ hA hdet D hD ℂ n).toLinearEquiv.trans
    (OAI.AlgebraicGeometry.Comparison.Betti.Smooth.ReferenceCongruence.bettiDownEquiv
      (Over.mk (σ h₀ h₁ hA hdet D hD)) n).symm

#print axioms witnessStrictCohomologyHodgeModelIso
#print axioms witnessStrictComplexHodgeBettiEquiv

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
