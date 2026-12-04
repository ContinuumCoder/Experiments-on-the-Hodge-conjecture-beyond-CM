import MumfordUpstream.MumfordSquare
import MumfordUpstream.SquareKunnethProjector

/-! # Exceptional directions modulo all divisor products on the square -/

namespace Mumford.MumfordSquare

open OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.ComplexMultiplication.CMAbelianVariety.CM
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open OAI.AlgebraicGeometry.ComplexMultiplication.ScalarDescent.CM
open Mumford.Contractions Mumford.ExceptionalComparison Mumford.GeometricCorrespondences Mumford.PairingCycleConstruction
open Mumford.ActualDivisorSquare
open scoped TensorProduct

noncomputable section

variable (K : Type*) [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K] [IsGalois ℚ K]

/-- The actual Künneth projection suffices for quotienting by the entire
rational span of divisor products when the crossed classes lie in bidegree `(2,2)`. -/
theorem cubic_weight_cycles_independent_of_kunnethDivisors
    (F : Type*) [Field F] [Algebra ℚ F] [FiniteDimensional ℚ F]
    (hF : Module.finrank ℚ F = 3) (e : Fin 3 ≃ (F →ₐ[ℚ] K))
    (μ : F) (hμ : μ ∉ Set.range (algebraMap ℚ F))
    (A B E : AbelianVariety)
    (D : Profile → ∀ j : Fin 5, Fin 2 → K ⊗[ℚ] RationalDimensionCycle (pairingVariety B E j) 1)
    (Γ : Profile → Correspondence (sourceVariety B E) (square A) 10 2)
    (kernel : ∀ b, K ⊗[ℚ] RationalDimensionCycle (Γ b).product (Γ b).codimension)
    (compare : SplitMatrix K →ₗ[K] K ⊗[ℚ] (square A).rationalCohomology 4)
    (hcompare : Function.Injective (compare.comp (projectorSpan K).subtype))
    (identifies : ∀ b, (Γ b).actionWithCoefficients K (kernel b) (pairingProductClass K B E b (D b)) =
      compare (extendCoefficients (crossedEndomorphism b)))
    (hclass : ∀ g i, scalarConjugate ℚ K ((square A).rationalCohomology 4) g
      (compare (extendCoefficients (exceptionalProjector i))) =
        compare (extendCoefficients (exceptionalProjector (embeddingPermutation e g i))))
    (hfactors : ∀ i, compare (extendCoefficients (exceptionalProjector i)) ∈
      ((nativeSquareExternal22 A).baseChange K).range)
    (divisors : Submodule ℚ ((square A).rationalCohomology 4))
    (hdiv : ∀ a ∈ divisors, (nativeSquareProjector22 A).baseChange K ((1 : K) ⊗ₜ[ℚ] a) ∈
      Submodule.span K {compare (extendCoefficients trivialProjector), compare (extendCoefficients exteriorProjection)}) :
    ∃ z : Fin 2 → RationalDimensionCycle (square A) 2,
      (∀ j, ∑ i, e i (if j = 0 then μ else μ ^ 2) • compare (extendCoefficients (exceptionalProjector i)) =
        (1 : K) ⊗ₜ[ℚ] (square A).rationalCycleClass 2 (z j)) ∧
      LinearIndependent ℚ (fun j => divisors.mkQ ((square A).rationalCycleClass 2 (z j))) := by
  apply cubic_weight_cycles_independent_of_projected_divisors K F hF e μ hμ A B E D Γ kernel compare hcompare
    identifies hclass divisors ((nativeSquareProjector22 A).baseChange K) _ hdiv
  intro i
  obtain ⟨z, hz⟩ := hfactors i
  rw [← hz, nativeSquareProjector22_external_baseChange]

#print axioms cubic_weight_cycles_independent_of_kunnethDivisors

end

end Mumford.MumfordSquare
