import OAI.AlgebraicGeometry.CycleClass.Geometric.Span
import OAI.AlgebraicGeometry.ComplexMultiplication.ScalarDescent

/-! # Descent of the cycle coefficients in Mumford §4

The cycle and Betti cohomology types here come from the OpenAI `math/lean`
sources. Trace acts on the coefficients of the cycle on a fixed complex
variety.
-/

namespace Mumford

open OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.ComplexMultiplication.ScalarDescent.CM
open scoped TensorProduct

/-- A cycle with coefficients in a finite extension of `ℚ` that represents a
rational class can be replaced by a rational cycle via normalized trace. -/
theorem rationalCycle_of_cycleAfterCoefficientExtension
    (K : Type*) [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K]
    (X : Foundations.Scheme.IntegralProjective.IntegralProjectiveVariety) (p : ℕ)
    (a : X.rationalCohomology (p + p))
    (z : K ⊗[ℚ] CycleClass.Geometric.DimensionCycles.RationalDimensionCycle X p)
    (hz : TensorProduct.map (LinearMap.id : K →ₗ[ℚ] K) (X.rationalCycleClass p) z =
      (1 : K) ⊗ₜ[ℚ] a) :
    a ∈ X.rationalAlgebraicClasses p := by
  have trace_cycleClass (w : K ⊗[ℚ] CycleClass.Geometric.DimensionCycles.RationalDimensionCycle X p) :
      X.rationalCycleClass p (scalarTrace ℚ K _ w) = scalarTrace ℚ K _
        (TensorProduct.map (LinearMap.id : K →ₗ[ℚ] K) (X.rationalCycleClass p) w) := by
    induction w using TensorProduct.inductionOn with
    | tmul q x => simp
    | add x y hx hy => simp [hx, hy]
  have trace_one : Algebra.trace ℚ K (1 : K) = (Module.finrank ℚ K : ℚ) := by
    simpa [nsmul_eq_mul] using Algebra.trace_algebraMap (R := ℚ) (S := K) (1 : ℚ)
  have degree_ne_zero : (Module.finrank ℚ K : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  refine (X.mem_rationalAlgebraicClasses_iff p a).mpr
    ⟨(Module.finrank ℚ K : ℚ)⁻¹ • scalarTrace ℚ K _ z, ?_⟩
  rw [map_smul, trace_cycleClass, hz, scalarTrace_tmul, trace_one]
  exact inv_smul_smul₀ degree_ne_zero a

#print axioms rationalCycle_of_cycleAfterCoefficientExtension

end Mumford
