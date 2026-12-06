import MumfordUpstream.GaussianRestrictedSchemePoints
import MumfordUpstream.CyclicPeriodDeckBranchDisk

/-! Scheme membership in the principal open tests the original scalar. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open AlgebraicGeometry
open MumfordUpstream.CyclicPeriodCompactCurve
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open scoped Polynomial

theorem gaussianPrincipalFinitePoint_underlying_mem (d : ℂ[X]) (c : ℂ) (hc : d.eval c ≠ 0) :
    schemeComplexPoints.underlying (finiteParameterPoint c) ∈ (gaussianPrincipalParameterOpen d).opensRange := by
  have h : finiteParameterPoint c ∈ gaussianPrincipalAnalyticParameter d := by
    change finiteParameterPoint c ∈ Set.range (schemeComplexPoints.map (gaussianPrincipalParameterOpenOver d))
    rw [gaussianPrincipalParameterOpenOver_pointRange]
    exact ⟨c,hc,rfl⟩
  rw [gaussianPrincipalAnalyticParameter_eq_schemeAnalyticOpen] at h
  exact h

theorem gaussianEval_ne_zero_of_finitePoint_mem (d : ℂ[X]) (c : ℂ)
    (h : schemeComplexPoints.underlying (finiteParameterPoint c) ∈
      (gaussianPrincipalParameterOpen d).opensRange) : d.eval c ≠ 0 := by
  have ht : finiteParameterPoint c ∈ gaussianPrincipalAnalyticParameter d := by
    rw [gaussianPrincipalAnalyticParameter_eq_schemeAnalyticOpen]
    exact h
  change finiteParameterPoint c ∈ Set.range (schemeComplexPoints.map (gaussianPrincipalParameterOpenOver d)) at ht
  rw [gaussianPrincipalParameterOpenOver_pointRange] at ht
  obtain ⟨b,hb,he⟩ := ht
  rwa [← finiteParameterPoint_injective he]

#print axioms gaussianPrincipalFinitePoint_underlying_mem
#print axioms gaussianEval_ne_zero_of_finitePoint_mem

end MumfordUpstream.GaussianWeierstrassGraphComparison
