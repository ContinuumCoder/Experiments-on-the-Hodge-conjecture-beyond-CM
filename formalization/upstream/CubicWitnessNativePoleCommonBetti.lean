import MumfordUpstream.CubicWitnessNativePoleBettiReadout
import MumfordUpstream.CubicWitnessRelaxedGlobalAnalyticPole

/-! The native pullback of the global pole cocycle gives the same
ordinary Betti class on the actual common topological complement. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory TopologicalSpace HomologicalComplex
open CubicAlgebraicAmbient CubicAlgebraicFormsModel CubicAlgebraicDivisorGlobal CubicAmbientTopology
open Mumford.Cubic Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open MumfordUpstream.NativeHolomorphicExteriorPullback
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.CycleClass.Geometric.LocalHomology.Cycles
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.Analysis.DifferentialForms.Manifold
open scoped Manifold ContDiff

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3800000
set_option maxRecDepth 10000

attribute [local instance] ComplexCharts.complexManifold_isRealSmooth

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)

private abbrev J := witnessGlobalAlgebraicStrictInclusion h₀ h₁ hA hdet D hD
private abbrev Cartier {X Z : Scheme.{0}} (i : Z ⟶ X) :=
  OAI.AlgebraicGeometry.Divisors.LineBundles.Cartier.IdealBundle.Cycles.HasRegularPrincipalImageIdeals i
private abbrev L := witnessRelaxedDoublePoleModule h₀ h₁ hA hdet D hD
private abbrev X := witnessModificationComplementOver h₀ h₁ hA hdet D hD
private abbrev U := Open.AffineIsoEvaluation.analyticOpen witnessOriginalComplementOver ⊤
private abbrev W := Open.AffineIsoEvaluation.analyticOpen (X h₀ h₁ hA hdet D hD) ⊤
private abbrev E := RegularSmoothness.NativeModel witnessOriginalComplementOver
private abbrev F := RegularSmoothness.NativeModel (X h₀ h₁ hA hdet D hD)
private abbrev K := Holomorphic.DeRhamComplex.complex E (↥U)
private abbrev C := ModuleCat.of ℂ ℂ
private abbrev r := witnessCompactModificationAnalyticProjection h₀ h₁ hA hdet D hD
private abbrev p := witnessModificationComplementProjection h₀ h₁ hA hdet D hD
private abbrev O := (ambientComplement : Set ambientTop)
private abbrev g := analyticOpenRestriction (p h₀ h₁ hA hdet D hD) U
private abbrev hg := analyticOpenRestriction_contMDiff (p h₀ h₁ hA hdet D hD) U

def witnessNativePoleCocycleOnCommonOpen (hJ : Cartier (J h₀ h₁ hA hdet D hD))
    (u : Γ(L h₀ h₁ hA hdet D hD,⊤)) :
    Representatives.cochainCocycles (Holomorphic.DeRhamComplex.complex (F h₀ h₁ hA hdet D hD) (↥(W h₀ h₁ hA hdet D hD))) 5 :=
  RepresentativesNaturality.cochainCocycleMap
    (Holomorphic.HolomorphicPullback.pullbackCochainMap (g h₀ h₁ hA hdet D hD) (hg h₀ h₁ hA hdet D hD)) 5
    (witnessOriginalNativePoleTopCocycle (witnessRelaxedFiveOriginalNativeSection h₀ h₁ hA hdet D hD hJ u))

def witnessCommonOpenTopReadoutHom :
    TopCat.of (r h₀ h₁ hA hdet D hD ⁻¹' O) ⟶ TopCat.of (↥(W h₀ h₁ hA hdet D hD)) :=
  TopCat.ofHom ⟨witnessModificationComplementTopPoint h₀ h₁ hA hdet D hD,
    witnessModificationComplementTopPoint_continuous h₀ h₁ hA hdet D hD⟩

private abbrev k := subspaceMap (r h₀ h₁ hA hdet D hD) (A := r h₀ h₁ hA hdet D hD ⁻¹' O) (B := O)
  (fun _ hx => hx)

private theorem nativeCocycle_integration_of_commonReadout (z : Representatives.cochainCocycles K 5) :
    let W₀ := ↥(W h₀ h₁ hA hdet D hD)
    let F₀ := F h₀ h₁ hA hdet D hD
    let β := HolomorphicBettiIntegration.holomorphicCohomologyToBetti F₀ W₀ 5
    let z₀ := RepresentativesNaturality.cochainCocycleMap
      (Holomorphic.HolomorphicPullback.pullbackCochainMap (g h₀ h₁ hA hdet D hD) (hg h₀ h₁ hA hdet D hD)) 5 z
    Functor.singularCohomologyPullback C (witnessCommonOpenTopReadoutHom h₀ h₁ hA hdet D hD) 5
      (β (Representatives.cochainClass (Holomorphic.DeRhamComplex.complex F₀ W₀) 5 z₀)) =
    Functor.singularCohomologyPullback C (k h₀ h₁ hA hdet D hD) 5
      (Functor.singularCohomologyPullback C
        (TopCat.ofHom ⟨witnessOriginalComplementTopPoint,witnessOriginalComplementTopPoint_holomorphic.continuous⟩) 5
        (HolomorphicBettiIntegration.holomorphicCohomologyToBetti E (↥U) 5 (Representatives.cochainClass K 5 z))) := by
  let m := witnessCommonOpenTopReadoutHom h₀ h₁ hA hdet D hD
  let q := TopCat.ofHom ⟨g h₀ h₁ hA hdet D hD,(hg h₀ h₁ hA hdet D hD).continuous⟩
  let j := TopCat.ofHom ⟨witnessOriginalComplementTopPoint,witnessOriginalComplementTopPoint_holomorphic.continuous⟩
  have h : m ≫ q = k h₀ h₁ hA hdet D hD ≫ j := by
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro x
    exact witnessModificationComplementTopPoint_projection h₀ h₁ hA hdet D hD x
  dsimp only
  let a := HolomorphicBettiIntegration.holomorphicCohomologyToBetti E (↥U) 5 (Representatives.cochainClass K 5 z)
  have hz := HolomorphicBettiIntegration.holomorphicCocycleToBetti_pullback
    (g h₀ h₁ hA hdet D hD) (hg h₀ h₁ hA hdet D hD) 5 z
  refine (congrArg (Functor.singularCohomologyPullback C m 5) hz).trans ?_
  change ((Functor.singularCohomologyPullback C q 5) ≫ (Functor.singularCohomologyPullback C m 5)) a =
    ((Functor.singularCohomologyPullback C j 5) ≫ (Functor.singularCohomologyPullback C (k h₀ h₁ hA hdet D hD) 5)) a
  rw [← Functor.singularCohomologyPullback_comp,← Functor.singularCohomologyPullback_comp,h]

variable (hForm : ∀ j, ∃ κ δ : ℂ, ∃ f : NewtonAxis → Polynomial ℂ, ∃ G : MvPolynomial NewtonVariable ℂ,
  κ ≠ 0 ∧ QuarticFaceTests δ f ∧ (∀ p ∈ G.support, p .z = 0 ∧ 5 ≤ ∑ i, p i) ∧
  witnessCorrectedNewtonEquation h₀ h₁ hA hdet D j = normalizedLocalPolynomial κ δ f + G)

theorem witnessRelaxedNativePoleCommonBetti (hJ : Cartier (J h₀ h₁ hA hdet D hD))
    (u : Γ(L h₀ h₁ hA hdet D hD,⊤)) :
    let F₀ := F h₀ h₁ hA hdet D hD
    let W₀ := ↥(W h₀ h₁ hA hdet D hD)
    let z := witnessNativePoleCocycleOnCommonOpen h₀ h₁ hA hdet D hD hJ u
    let a := witnessRelaxedFiveGlobalAnalyticPole h₀ h₁ hA hdet D hD hForm hJ u
    Functor.singularCohomologyPullback C (witnessCommonOpenTopReadoutHom h₀ h₁ hA hdet D hD) 5
      (HolomorphicBettiIntegration.holomorphicCohomologyToBetti F₀ W₀ 5
        (Representatives.cochainClass (Holomorphic.DeRhamComplex.complex F₀ W₀) 5 z)) =
    Functor.singularCohomologyPullback C (k h₀ h₁ hA hdet D hD) 5
      (ambientPoleToComplementBetti (witnessPoleHypercohomologyForm.symm a)) := by
  dsimp only
  rw [ambientPoleToComplementBetti_of_globalForm,witnessRelaxedFiveGlobalAnalyticPole_val,
    witnessOriginalNativeGlobalHolomorphic_Betti]
  exact nativeCocycle_integration_of_commonReadout h₀ h₁ hA hdet D hD _

#print axioms witnessRelaxedNativePoleCommonBetti

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
