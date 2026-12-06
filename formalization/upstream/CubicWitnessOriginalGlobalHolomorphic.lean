import MumfordUpstream.OrdinaryDoublePoleGlobalRealization
import MumfordUpstream.CubicWitnessComplementHolomorphic
import MumfordUpstream.CubicWitnessRelaxedFiveToOriginal

/-! Holomorphic realization of the actual compact relaxed top section
on the original analytic cubic complement. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory TopologicalSpace MonoidalCategory
open CubicAlgebraicAmbient CubicAmbientTopology CubicAlgebraicFormsModel
open CubicAlgebraicDivisorGlobal
open CubicAlgebraicAnalyticEquations (witnessCoefficients)
open Mumford.Cubic Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open AlgebraicExteriorModuleSheaf
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Divisors.LineBundles
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.SheafCohomology.Projective
open scoped Manifold ContDiff

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000

local instance originalPoleMonoidal (X : Scheme.{0}) : MonoidalCategory X.Modules :=
  Monoidal.Scheme.Modules.monoidalCategory X

private abbrev P := Dual.Scheme.Modules.dualObj
  (SchemeIdealModule.BundleCycles.schemeIdealModule (cubicDivisorToAmbient witnessCoefficients))
private abbrev X := compactAmbientSchemeOver
private abbrev U := witnessOriginalComplementOver
private abbrev O := witnessOriginalAlgebraicComplement

theorem originalPoleModules_eq : witnessOriginalDoublePoleModule =
    exteriorModuleSheaf X 5 ⊗ (P ⊗ P) := by
  change exteriorModuleSheaf (Over.mk cubicAmbientToComplex) 5 ⊗ (P ⊗ P) = _
  rw [cubicAmbient_structure_eq]

private abbrev Y := ↥((⊤ : Opens CompactAmbient) ⊓ ambientComplement)
private abbrev T := Open.AffineIsoEvaluation.analyticOpen U ⊤

def witnessOriginalComplementComparisonOnTop (x : Y) : T :=
  ⟨witnessOriginalComplementHomeomorph ⟨x.val,x.property.2⟩,trivial⟩

theorem witnessOriginalComplementComparisonOnTop_holomorphic :
    ContMDiff 𝓘(ℂ,AmbientModel) 𝓘(ℂ,RegularSmoothness.NativeModel U) ∞ witnessOriginalComplementComparisonOnTop := by
  rw [← ContMDiff.subtypeVal_comp_iff]
  let r : Y → ambientComplement := fun x => ⟨x.val,x.property.2⟩
  have hr : ContMDiff 𝓘(ℂ,AmbientModel) 𝓘(ℂ,AmbientModel) ∞ r := by
    rw [← ContMDiff.subtypeVal_comp_iff]
    exact contMDiff_subtype_val
  exact (witnessOriginalComplementHomeomorph_contMDiff.of_le le_top).comp hr

def witnessOriginalNativeGlobalHolomorphic (t : Γ(exteriorModuleSheaf X 5 ⊗ (P ⊗ P),⊤)) :
    HolomorphicFormsOnAmbientComplementOpen ⊤ 5 := by
  have hC := cartierIdealModule_isInvertible (cubicDivisorToAmbient witnessCoefficients)
    (CubicAmbientSimplePoleVanishing.globalCubicCartier witnessCoefficients)
  let : IsIntegral (Over.mk (O.ι ≫ X.hom)).left := witnessOriginalComplementOver_integral
  let : Smooth (Over.mk (O.ι ≫ X.hom)).hom := witnessOriginalComplementOver_smooth
  let v := ordinaryDoublePoleGlobalHolomorphic X (cubicDivisorToAmbient witnessCoefficients) O
    witnessOriginalAlgebraicComplement_disjoint hC 5 t
  exact Holomorphic.HolomorphicPullback.pullback witnessOriginalComplementComparisonOnTop
    witnessOriginalComplementComparisonOnTop_holomorphic 5 v

/-- The global ordinary double pole defines a literal holomorphic
degree-five form on the original witness complement. -/
def witnessOriginalGlobalHolomorphic (s : Γ(witnessOriginalDoublePoleModule,⊤)) :
    HolomorphicFormsOnAmbientComplementOpen ⊤ 5 :=
  witnessOriginalNativeGlobalHolomorphic (originalPoleModules_eq ▸ s)

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)

private abbrev J := witnessGlobalAlgebraicStrictInclusion h₀ h₁ hA hdet D hD
private abbrev Cartier {V W : Scheme.{0}} (g : W ⟶ V) := Cartier.IdealBundle.Cycles.HasRegularPrincipalImageIdeals g

/-- The same realization applied to the genuine relaxed compact coefficient. -/
def witnessRelaxedFiveGlobalHolomorphic (hJ : Cartier (J h₀ h₁ hA hdet D hD))
    (s : Γ(witnessRelaxedDoublePoleModule h₀ h₁ hA hdet D hD,⊤)) :
    HolomorphicFormsOnAmbientComplementOpen ⊤ 5 :=
  witnessOriginalGlobalHolomorphic (witnessRelaxedFiveGlobalToOriginal h₀ h₁ hA hdet D hD hJ s)

#print axioms witnessOriginalGlobalHolomorphic
#print axioms witnessRelaxedFiveGlobalHolomorphic

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
