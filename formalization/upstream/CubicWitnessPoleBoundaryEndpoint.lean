import MumfordUpstream.CubicWitnessNativeFilteredTate
import MumfordUpstream.CubicIntrinsicCochainRelative
import MumfordUpstream.CubicNativeOddTateBranchLine

/-! The fixed cubic needs only the ordinary regular boundary of the
constrained pole obtained from the same strict-filtered class. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open CategoryTheory AlgebraicGeometry TopologicalSpace
open CubicAmbientTopology CubicRegularAmbient CubicProjectiveTopology
open CubicIntrinsicOddComplement CubicAnalyticJets
open CubicAlgebraicAmbient
open CubicAlgebraicAnalyticEquations (witnessCoefficients)
open Mumford.CubicPlaneConfiguration Mumford.Cubic.Toric
open Mumford.MumfordSquare
open ProjectiveBettiPure
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.FiltrationExtension
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.CycleClass.Geometric.LocalHomology.Cycles
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000

private abbrev C := ModuleCat.of ℂ ℂ
private abbrev U := ambientRegularOpen.inclusion' ⁻¹' (ambientComplement : Set ambientTop)
private abbrev k := subspaceMap ambientRegularOpen.inclusion' (A := U) (B := (ambientComplement : Set ambientTop))
  (fun _ hx => hx)
private abbrev R := relativeSingularCohomologyMap C ambientRegularOpen.inclusion'
  (A := U) (B := (ambientComplement : Set ambientTop)) (fun _ hx => hx) 6

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)
  (hForm : WitnessResidueNormalEquations h₀ h₁ hA hdet D)

private abbrev V := witnessStrictProjectiveVariety h₀ h₁ hA hdet D hD
  (witnessStrictSmooth_of_normalEquations h₀ h₁ hA hdet D hD hForm)

/-- The boundary comparison is expressed on the actual smooth part of the
original ambient pair and the actual strict projective filtration. -/
def WitnessFilteredRegularPoleBoundary : Prop :=
  ∀ (x : compactWitnessOddIH4)
    (a : algebraicTruncatedCohomology (V h₀ h₁ hA hdet D hD hForm).toOver 4 3),
    schemeBettiMap C 4 (witnessOriginalRegularInStrict h₀ h₁ hA hdet D hD)
      (projectiveTruncationBettiClass (V h₀ h₁ hA hdet D hD hForm) 4 3 a) =
    Functor.singularCohomologyPullback C (TopCat.isoOfHomeo witnessOriginalRegularPointHomeomorph).inv 4
      (compactWitnessComplexIH4ToRegularBetti x.val) →
    ∃ (v : WitnessPoleHypercohomology5) (c : ℂ), c ≠ 0 ∧
      relativeCohomologyConnecting C ambientRegularTop U 5
        (Functor.singularCohomologyPullback C k 5 (ambientPoleToComplementBetti v)) =
        c • R (compactIntrinsicRelativeCochainChange x.val)

theorem witnessProjectiveFilteredPoleComparison_of_regularBoundary
    (h : WitnessFilteredRegularPoleBoundary h₀ h₁ hA hdet D hD hForm) :
    WitnessProjectiveFilteredPoleComparison h₀ h₁ hA hdet D hD hForm := by
  intro x a ha
  obtain ⟨v,c,hc,he⟩ := h x a ha
  have hx := witnessIntrinsicOdd_eq_zero_of_regular_cochain_boundary x v c hc he
  rw [hx]
  exact ⟨0,by simp only [map_zero]; rfl⟩

/-- A regular boundary computation for the certified reference geometry
supplies the cofinite condition used by the Gaussian support construction. -/
theorem cofiniteNativeCubicTate_of_certifiedRegularBoundary
    (h : ∀ (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
      (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
      (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
      (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)
      (hForm : WitnessResidueNormalEquations h₀ h₁ hA hdet D),
      WitnessFilteredRegularPoleBoundary h₀ h₁ hA hdet D hD hForm) :
    ∃ r : PeriodBranchRestriction, CofiniteNativeCubicTate r := by
  obtain ⟨h₀,h₁,hA,hdet,D,hD,hForm⟩ := exists_witnessCertifiedNewtonEquations
  exact exists_cofiniteNativeCubicTate_of_witness
    (witnessNativeOddTate_of_projectiveFilteredPoleComparison h₀ h₁ hA hdet D hD hForm
      (witnessProjectiveFilteredPoleComparison_of_regularBoundary h₀ h₁ hA hdet D hD hForm
        (h h₀ h₁ hA hdet D hD hForm)))

#print axioms witnessProjectiveFilteredPoleComparison_of_regularBoundary
#print axioms cofiniteNativeCubicTate_of_certifiedRegularBoundary

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
