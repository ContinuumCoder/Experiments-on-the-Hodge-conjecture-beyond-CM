import MumfordUpstream.FourSlotExceptionalCycles
import MumfordUpstream.FixedCoefficientTensor

/-! # Rational weights on the four-slot geometric crossed classes -/

namespace Mumford.MumfordSquare

open Module OAI.AlgebraicGeometry.ComplexMultiplication.CMAbelianVariety.CM
open OAI.AlgebraicGeometry.ComplexMultiplication.ScalarDescent.CM
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open Mumford.Contractions Mumford.ExteriorTensor Mumford.GeometricCorrespondences
open Mumford.ExteriorSquare (HodgeOne CupComparison FactorWord)
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

private def extendContractionCoefficients (K : Type*) [Field K] [Algebra ℚ K] :
    TripleMatrix →ₗ[ℚ] Matrix TripleIndex TripleIndex K where
  toFun := Contractions.extendCoefficients
  map_add' a b := by
    ext x y
    simp only [Contractions.extendCoefficients, Matrix.map_apply, Matrix.add_apply, map_add]
  map_smul' s a := by
    ext x y
    simp only [Contractions.extendCoefficients, Matrix.map_apply, Matrix.smul_apply]
    rw [RingHom.id_apply, smul_eq_mul, Algebra.smul_def, map_mul]

/-- A four-slot cycle in each crossed direction supplies the actual
rational cycle of a Galois-compatible weighted exceptional class. The
input is algebraic-cycle membership, so the scheme diagonal used in
`exists_fourSlot_coefficientCycles` enters directly. -/
theorem rational_weighted_cycle_of_fourSlot
    (K : Type*) [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K] [IsGalois ℚ K]
    (A : AbelianVariety) {H : HodgeOne A} (C : CupComparison A H) {ι : Type*} [LinearOrder ι]
    (b₀ : Basis ι ℚ (A.variety.rationalCohomology 1)) (b : Basis FactorWord K (extendedH1 K A))
    (c : K) (p : (K ≃ₐ[ℚ] K) → Equiv.Perm (Fin 3)) (w : Fin 3 → K)
    (hweight : ∀ τ i, τ (w i) = w (p τ i))
    (hword : ∀ τ i, scalarConjugate ℚ K ((square A).rationalCohomology 4) τ
      (c • squareOperatorComparison K A C b₀ b (Contractions.extendCoefficients (exceptionalProjector i))) =
      c • squareOperatorComparison K A C b₀ b (Contractions.extendCoefficients (exceptionalProjector (p τ i))))
    (hcycle : ∀ m : Profile,
      c • squareOperatorComparison K A C b₀ b (Contractions.extendCoefficients (crossedEndomorphism m)) ∈
        coefficientCycleClasses K (square A) 2) :
    ∃ z : RationalDimensionCycle (square A) 2,
      ∑ i, w i • (c • squareOperatorComparison K A C b₀ b
        (Contractions.extendCoefficients (exceptionalProjector i))) =
          (1 : K) ⊗ₜ[ℚ] (square A).rationalCycleClass 2 z := by
  let L := ((c • squareOperatorComparison K A C b₀ b).restrictScalars ℚ).comp (extendContractionCoefficients K)
  have hY (m : Profile) : ∃ z : K ⊗[ℚ] RationalDimensionCycle (square A) 2,
      ((square A).rationalCycleClass 2).baseChange K z = L (crossedEndomorphism m) := by
    obtain ⟨z, hz⟩ := hcycle m
    refine ⟨z, hz.trans ?_⟩
    simp only [L, LinearMap.comp_apply, LinearMap.restrictScalars_apply, LinearMap.smul_apply]
    rfl
  have hL (m : TripleMatrix) :
      L m = c • squareOperatorComparison K A C b₀ b (Contractions.extendCoefficients m) := by
    simp only [L, LinearMap.comp_apply, LinearMap.restrictScalars_apply, LinearMap.smul_apply]
    rfl
  obtain ⟨a, ha⟩ := Mumford.weighted_coefficient_sum_descends K ((square A).rationalCohomology 4) (Fin 3)
    w (fun i => L (exceptionalProjector i)) p hweight (by simpa only [hL] using hword)
  choose z hz using hY
  obtain ⟨q, hq⟩ := Mumford.ExceptionalCycles.rational_cycle_from_crossed_pairings K (square A) L z hz w a ha
  refine ⟨q, ?_⟩
  simpa only [hL, hq] using ha

#print axioms rational_weighted_cycle_of_fourSlot

end

end Mumford.MumfordSquare
