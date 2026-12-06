import MumfordUpstream.NativeAnalyticBettiCohomology
import MumfordUpstream.ProjectiveAlgebraicFilteredClasses

/-! The actual projective truncated class restricts to its native smooth
analytic class on the given regular open. -/

namespace MumfordUpstream.ProjectiveTruncationRegularAnalytic

open AlgebraicGeometry CategoryTheory TopologicalSpace
open MumfordUpstream.NativeAnalyticBettiCohomology
open MumfordUpstream.AlgebraicTruncationAnalyticClass MumfordUpstream.AlgebraicFilteredBettiOpen
open MumfordUpstream.ComplexDerivedGlobalRestriction MumfordUpstream.ProjectiveBettiPure
open OAI.AlgebraicGeometry.Betti.Scheme OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.FiltrationExtension
open OAI.AlgebraicGeometry.Comparison.Betti.Analytic.De
open OAI.AlgebraicGeometry.Foundations.Scheme.IntegralProjective
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3100000

variable (V : IntegralProjectiveVariety)
local instance : IsIntegral V.toOver.left := V.property
local instance : Smooth V.toOver.hom := V.presentation.smooth
local instance : MetrizableSpace (schemeComplexPoints V.toOver) :=
  Projective.IntegrationDerivedClass.projectivePointIntegrationMetrizable V

variable {U : Over complexBase} (i : U ⟶ V.toOver)
  [IsOpenImmersion i.left] [IsIntegral U.left] [Smooth U.hom]
  [MetrizableSpace (schemeComplexPoints U)] [StronglyLocallyContractibleSpace (schemePointSpace U)]

private abbrev Γ := sections (schemePointSpace U)
local instance : HasDerivedCategory.{1} (ModuleCat.{0} ℂ) := HasDerivedCategory.standard _
local instance : (Γ (U := U)).Additive :=
  (constantSheafΓAdj (Opens.grothendieckTopology (schemePointSpace U)) (ModuleCat.{0} ℂ)).right_adjoint_additive

/-- The compact filtered Betti restriction equals ordinary analytic
evaluation of the actual algebraic restricted truncation. -/
theorem projectiveTruncation_regular_analytic (n r : ℕ)
    (a : algebraicTruncatedCohomology V.toOver n r) :
    let a₀ := restrictedTruncation i n r a
    let b := nativeAnalyticClassFromTruncation U n r a₀
    (nativeAnalyticBettiIso U n).hom
      ((derivedConstantSectionClass (Γ (U := U)) (analyticSmoothPlus U) (n : ℤ)
        (b ≫ (analyticDeRhamResolutionIso U).hom⟦(n : ℤ)⟧'))
        (constantGlobalUnit (schemePointSpace U) (1 : ℂ))) =
      schemeBettiMap (ModuleCat.of ℂ ℂ) n i (projectiveTruncationBettiClass V n r a) := by
  dsimp only
  rw [nativeAnalyticBettiIso_algebraicTruncation]
  have h := bettiPullback_truncationClass i n r a
  apply_fun Smooth.ReferenceCongruence.bettiDownEquiv U n at h
  exact h.symm

#print axioms projectiveTruncation_regular_analytic

end
end MumfordUpstream.ProjectiveTruncationRegularAnalytic
