import Mumford.CubicFramedSectionSpecialization
import Mumford.CubicIncidenceInterpolation

/-! # The configuration chart obtained from eight ordered branch points -/

namespace Mumford.CubicPlaneConfiguration

open Polynomial Mumford.Cubic

noncomputable section

variable {K : Type*} [Field K]

/-- The first four incidence sections give interpolation coordinates.
The four remaining sections are the rows obtained by evaluating the
Lagrange basis at the remaining branch points. -/
def branchPlaneRows (p : IncidenceIndex → K) : PlaneRows K :=
  ⟨fun j i => (Lagrange.basis Finset.univ (p ∘ Sum.inl) i).eval (p (.inr j))⟩

theorem branchPlaneRows_interpolation (p : IncidenceIndex → K) (v : Fin 4 → K) (j : Fin 4) :
    (Lagrange.interpolate Finset.univ (p ∘ Sum.inl) v).eval (p (.inr j)) =
      ∑ i, (branchPlaneRows p).entries j i * v i := by
  simp [Lagrange.interpolate_apply, branchPlaneRows, eval_finsetSum, mul_comm]

theorem branchInterpolation_at_first_points (p : IncidenceIndex → K) (hp : Function.Injective p)
    (v : Fin 4 → K) (j : Fin 4) :
    (Lagrange.interpolate Finset.univ (p ∘ Sum.inl) v).eval (p (.inl j)) = v j :=
  Lagrange.eval_interpolate_at_node v (hp.comp Sum.inl_injective).injOn (Finset.mem_univ j)

theorem branchPlaneRows_witness [CharZero K] :
    branchPlaneRows (witnessPoint K) = witnessRows K := by
  apply congrArg (fun e => (⟨e⟩ : PlaneRows K))
  funext j i
  let v : Fin 4 → K := Pi.single i 1
  have h := witnessInterpolation_eval v (.inr j)
  change (Lagrange.interpolate Finset.univ (witnessPoint K ∘ Sum.inl) v).eval (witnessPoint K (.inr j)) =
    witnessIncidence (.inr j) v at h
  rw [branchPlaneRows_interpolation] at h
  have h' : (branchPlaneRows (witnessPoint K)).entries j i = (incidenceRow (.inr j) i : K) := by
    simpa [v, Pi.single_apply, witnessIncidence, mul_ite] using h
  change (branchPlaneRows (witnessPoint K)).entries j i = (witnessRows K).entries j i
  rw [h']
  fin_cases j <;> fin_cases i <;> norm_num [incidenceRow, witnessRows]

/-- The ordered points 0 through 7 give an actual branch configuration
in the Newton open, with all the localizations defined at those points. -/
theorem exists_branchConfiguration_in_NewtonOpen :
    ∃ (p : IncidenceIndex → ℚ) (_hp : Function.Injective p) (gamma : ℚ)
      (h₀ : (branchPlaneRows p).entries 0 2 ≠ 0) (h₁ : (branchPlaneRows p).entries 1 2 ≠ 0)
      (hA : (coefficients (branchPlaneRows p) gamma).a5Base ≠ 0)
      (hdet : sectionChartEvaluation (branchPlaneRows p) gamma h₀ h₁ hA sectionFrameDeterminant ≠ 0),
      NewtonFaceFamily.fieldPoint (framedConfigurationPoint (branchPlaneRows p) gamma h₀ h₁ hA hdet) ∈
        configurationNewtonFaces.principalOpen := by
  refine ⟨witnessPoint ℚ, witnessPoint_injective, 8, ?_⟩
  simp only [branchPlaneRows_witness]
  have h₀ : (witnessRows ℚ).entries 0 2 ≠ 0 := by norm_num [witnessRows]
  have h₁ : (witnessRows ℚ).entries 1 2 ≠ 0 := by norm_num [witnessRows]
  have hA : (coefficients (witnessRows ℚ) 8).a5Base ≠ 0 := by
    norm_num [coefficients, witnessRows, uCoefficients]
  exact ⟨h₀, h₁, hA, witnessSectionEvaluation_det_ne_zero, witness_mem_configurationNewtonOpen⟩

#print axioms branchPlaneRows_witness
#print axioms exists_branchConfiguration_in_NewtonOpen

end

end Mumford.CubicPlaneConfiguration
