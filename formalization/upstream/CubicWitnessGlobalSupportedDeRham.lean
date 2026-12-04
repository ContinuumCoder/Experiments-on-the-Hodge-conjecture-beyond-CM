import MumfordUpstream.CubicWitnessModifiedAmbientVariety
import MumfordUpstream.ManifoldRelativeDeRhamBetti
import MumfordUpstream.NativeSupportedSingularSheafComparison

/-! The supported de Rham comparison on the actual compact
modified ambient, with support on the actual strict divisor. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open CubicAlgebraicFormsModel CubicAlgebraicAmbient
open MumfordUpstream.RelativeOpenDeRhamCone
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open scoped ContDiff Manifold

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1450000

attribute [local instance]
  OAI.Analysis.DifferentialForms.Manifold.ComplexCharts.complexManifold_isRealSmooth

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)

private abbrev V := witnessModifiedAmbientVariety h₀ h₁ hA hdet D hD
private abbrev Coeff := ModuleCat.{0} ℂ
private abbrev M := (V h₀ h₁ hA hdet D hD).analyticSpace
private abbrev E := (V h₀ h₁ hA hdet D hD).analyticModel
private abbrev Sh := (TopCat.of (M h₀ h₁ hA hdet D hD)).Sheaf Coeff

private abbrev strictInc := witnessGlobalAlgebraicStrictInclusion h₀ h₁ hA hdet D hD

private def strictInSmoothProjectiveAmbient :
    Over.mk (strictInc h₀ h₁ hA hdet D hD ≫ (V h₀ h₁ hA hdet D hD).toOver.hom) ⟶
      (V h₀ h₁ hA hdet D hD).toOver :=
  Over.homMk (strictInc h₀ h₁ hA hdet D hD) rfl

private instance strictInSmoothProjectiveAmbient_isClosed :
    IsClosedImmersion (strictInSmoothProjectiveAmbient h₀ h₁ hA hdet D hD).left :=
  inferInstanceAs (IsClosedImmersion (witnessGlobalStrictParameter h₀ h₁ hA hdet D hD).imageι)

/-- The actual strict-divisor complement in the smooth projective
model's canonical analytic manifold. -/
def witnessModifiedAmbientStrictComplement : Opens (M h₀ h₁ hA hdet D hD) where
  carrier := (Set.range (schemeComplexPoints.map (strictInSmoothProjectiveAmbient h₀ h₁ hA hdet D hD)))ᶜ
  is_open' := (schemeComplexPoints.isClosedEmbedding_map_of_isClosedImmersion _).isClosed_range.isOpen_compl

/-- The whole compact modified ambient has the native supported
Betti comparison used by the strict divisor. -/
def witnessModifiedAmbientSupportedDeRhamBettiIso :
    letI : HasDerivedCategory.{1} (Sh h₀ h₁ hA hdet D hD) := HasDerivedCategory.standard _
    let O := witnessModifiedAmbientStrictComplement h₀ h₁ hA hdet D hD
    (DerivedCategory.Q (C := Sh h₀ h₁ hA hdet D hD)).obj
      (sheafModel (manifoldDeRhamConePresheaf (E h₀ h₁ hA hdet D hD) (M h₀ h₁ hA hdet D hD) O)) ≅
      (DerivedCategory.Q (C := Sh h₀ h₁ hA hdet D hD)).obj (nativeSupportedShiftedComplex O) := by
  letI : HasDerivedCategory.{1} (Sh h₀ h₁ hA hdet D hD) := HasDerivedCategory.standard _
  exact manifoldSupportedDeRhamNativeBettiIso (E h₀ h₁ hA hdet D hD) (M h₀ h₁ hA hdet D hD)
    (witnessModifiedAmbientStrictComplement h₀ h₁ hA hdet D hD)

#print axioms witnessModifiedAmbientSupportedDeRhamBettiIso

/-- The global supported classes of the compact modification compare
to the corresponding ordinary relative Betti group of the genuine pair. -/
def witnessModifiedAmbientRelativeDeRhamBettiIso (n : ℕ) :
    let O := witnessModifiedAmbientStrictComplement h₀ h₁ hA hdet D hD
    ((manifoldDeRhamConePresheaf (E h₀ h₁ hA hdet D hD) (M h₀ h₁ hA hdet D hD) O).obj
      (op ⊤)).homology ((n : ℤ)-1) ≅
      relativeSingularCohomology (ModuleCat.of ℂ ℂ) (TopCat.of (M h₀ h₁ hA hdet D hD))
        (O : Set (M h₀ h₁ hA hdet D hD)) n :=
  manifoldGlobalRelativeDeRhamBettiIso (E h₀ h₁ hA hdet D hD) (M h₀ h₁ hA hdet D hD)
    (witnessModifiedAmbientStrictComplement h₀ h₁ hA hdet D hD) n

#print axioms witnessModifiedAmbientRelativeDeRhamBettiIso

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
