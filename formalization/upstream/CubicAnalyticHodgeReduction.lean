import MumfordUpstream.CubicAnalyticCharts
import MumfordUpstream.CubicHodgeReduction

/-! # Reduction of the compact witness calculation to analytic point jets -/

namespace MumfordUpstream.CubicProjectiveTopology

open MumfordUpstream.CubicAnalyticJets

noncomputable section

/-- An injective realization of the filtered odd intersection cohomology
by global double-pole numerators has zero source if its analytic pole jets
vanish in the two actual singular charts. The Hodge comparison producing
this realization and the vanishing in the point quotients are inputs. -/
theorem compactWitness_odd_filtration_zero_of_analytic_point_jets
    (F : ℤ → Submodule ℂ ComplexWitnessIH4)
    (poles : (F 3 ⊓ compactWitnessOddIH4 : Submodule ℂ ComplexWitnessIH4) →ₗ[ℂ] (Fin 10 → ℂ))
    (hinj : Function.Injective poles)
    (h₀ : ∀ a, ∃ m : analyticNumerator (oddNumeratorFromCoordinates (poles a)) 0 0 0 0 ∈ originIdeal 5,
      doublePoleJet chartEquation0_ne_zero (numeratorToDoublePole chartEquation0_ne_zero ⟨_, m⟩) = 0)
    (h₁ : ∀ a, ∃ m : analyticNumerator (oddNumeratorFromCoordinates (poles a)) (-5) 1 0 (-1) ∈ originIdeal 5,
      doublePoleJet chartEquation1_ne_zero (numeratorToDoublePole chartEquation1_ne_zero ⟨_, m⟩) = 0) :
    F 3 ⊓ compactWitnessOddIH4 = ⊥ := by
  apply compactWitness_odd_filtration_zero_of_pole_comparison F poles hinj
  · intro a
    obtain ⟨m, hm⟩ := h₀ a
    exact (analyticNumerator_mem_pointIdeal_iff _ _ _ _ _).mp
      ((doublePoleJet_eq_zero_iff chartEquation0_ne_zero ⟨_, m⟩).mp hm)
  · intro a
    obtain ⟨m, hm⟩ := h₁ a
    exact (analyticNumerator_mem_pointIdeal_iff _ _ _ _ _).mp
      ((doublePoleJet_eq_zero_iff chartEquation1_ne_zero ⟨_, m⟩).mp hm)

#print axioms compactWitness_odd_filtration_zero_of_analytic_point_jets

end

end MumfordUpstream.CubicProjectiveTopology
