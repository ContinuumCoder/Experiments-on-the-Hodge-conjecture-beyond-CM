import MumfordUpstream.ProjectiveBettiPure
import MumfordUpstream.AlgebraicFilteredBettiOpen
import MumfordUpstream.HodgeFiltrationVariation

/-! Ordinary projective algebraic truncation classes realize the
Hodge filtrations obtained from the projective Hodge pieces. -/

namespace MumfordUpstream.ProjectiveBettiPure

open AlgebraicGeometry CategoryTheory TopologicalSpace
open MumfordUpstream.HodgeFiltrationVariation
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.FiltrationExtension
open OAI.AlgebraicGeometry.Foundations.Scheme.IntegralProjective
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.Analysis.HodgeTheory.Decomposition.Core.Constructions
open OAI.Analysis.DifferentialForms.Manifold.CovectorAction
open OAI.AlgebraicGeometry.Albanese.HodgeComparisonIs.CM.Construction
open OAI.AlgebraicGeometry.ComplexMultiplication.CohomologyBaseChange.CM
open OAI.AlgebraicGeometry.ComplexMultiplication.ProjectiveRationalFilteredClasses
open OAI.AlgebraicGeometry.HodgeConjecture.CMVariety.Decomposition.CM.Abelian
open OAI.NumberTheory.PadicHodge.GeometricComparison.FilteredComplexAdapter.FormsAdapter
open scoped TensorProduct

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000

variable (V : IntegralProjectiveVariety)

local instance truncationBettiIntegral : IsIntegral V.toOver.left := V.property
local instance truncationBettiSmooth : Smooth V.toOver.hom := V.presentation.smooth
local instance truncationBettiMetrizable : MetrizableSpace (schemeComplexPoints V.toOver) :=
  Projective.IntegrationDerivedClass.projectivePointIntegrationMetrizable V

def projectiveTruncationBettiClass (n : ℕ) (r : ℤ) :
    algebraicTruncatedCohomology V.toOver n r →ₗ[ℂ] V.complexCohomology n :=
  (Smooth.ReferenceCongruence.bettiDownEquiv V.toOver n).toLinearMap.comp
    ((Algebraic.Map.algebraicDeRhamBettiMap V.toOver n).hom.comp (algebraicTruncationClass V.toOver n r))

private theorem hodgePiece_mem_truncationRange (p q : ℕ) (r : ℤ) (hr : r ≤ (p : ℤ))
    (x : V.complexCohomology (p+q))
    (hx : x ∈ hodgePiece V.presentation (p+q) ⟨(p,q),rfl⟩) :
    x ∈ (projectiveTruncationBettiClass V (p+q) r).range := by
  have hx' := (hodgePiece_mem_iff_native V (p+q) ⟨(p,q),rfl⟩ x).mp hx
  obtain ⟨ω,hω,hx₀⟩ := (V.mem_pureBettiSubspace_iff p q x).mp hx'
  have hω' : ω.val ∈ ManifoldFormFiltration.Hodge.manifoldFormFiltration V.analyticModel V.analyticSpace (p+q) r := by
    apply Submodule.mem_iSup_of_mem ⟨(p,q),rfl⟩
    apply Submodule.mem_iSup_of_mem hr
    exact (hasManifoldBidegree_iff_tangentBidegree ω.val.val).mpr hω
  obtain ⟨b,hb,hb'⟩ := (Projective.FilteredImage.Integration.projective_algebraicFiltration_image_iff V (p+q) r x).mpr
    ⟨ω,hω',hx₀⟩
  obtain ⟨a,ha⟩ := (filtration66_mem_iff_truncatedClass V.toOver (p+q) r b).mp hb
  exact ⟨a,(congrArg (fun t => Smooth.ReferenceCongruence.bettiDownEquiv V.toOver (p+q)
    (Algebraic.Map.algebraicDeRhamBettiMap V.toOver (p+q) t)) ha).trans hb'⟩

theorem projectiveFiltration_le_algebraicTruncationRange (n : ℕ) (hn : 0 < n) (r : ℤ) :
    (pureFiltration (projectiveBettiPure V n hn) r).map (bettiComplexificationEquiv V n).toLinearMap ≤
      (projectiveTruncationBettiClass V n r).range := by
  unfold pureFiltration
  simp only [Submodule.map_iSup]
  refine iSup_le (fun p => iSup_le (fun q => iSup_le (fun hr => ?_)))
  rintro _ ⟨x,hx,rfl⟩
  by_cases hpq : p+q = n
  · subst n
    exact hodgePiece_mem_truncationRange V p q r hr _ ((projectiveBettiPure_piece hn rfl x).mp hx)
  · rw [(projectiveBettiPure V n hn).piece_eq_bot_of_add_ne p q hpq] at hx
    have hz : x = 0 := (Submodule.mem_bot ℂ).mp hx
    rw [hz,map_zero]
    exact Submodule.zero_mem _

#print axioms projectiveFiltration_le_algebraicTruncationRange

end
end MumfordUpstream.ProjectiveBettiPure
