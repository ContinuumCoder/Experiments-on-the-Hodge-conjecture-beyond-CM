import Mumford.Contractions
import MumfordUpstream.CycleTrace

/-! # Assembly and coefficient descent of the cycles in Example 4.1

The input consists of cycle witnesses for the eight independently crossed
pairings on the given variety and the Betti comparison from the split
matrix model. Plücker's identity supplies the coefficients of each of the
three projectors. The weighted sum represents the specified Betti class,
and normalized trace yields a rational cycle on the same variety.
-/

namespace Mumford.ExceptionalCycles

noncomputable section

open OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.Foundations.Scheme.IntegralProjective
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open Mumford.Contractions
open scoped TensorProduct

variable (K : Type*) [Field K] [Algebra ℚ K] (X : IntegralProjectiveVariety)

/-- The particular linear combination of the eight crossed correspondences
that realizes the projector onto `T_i`. -/
def projectorCycle (z : Profile → K ⊗[ℚ] RationalDimensionCycle X 2) (i : Fin 3) :
    K ⊗[ℚ] RationalDimensionCycle X 2 :=
  ∑ b : Profile, (crossedPairingSign i b / 8) • z b

theorem projectorCycle_class
    (comparison : TripleMatrix →ₗ[ℚ] K ⊗[ℚ] X.rationalCohomology 4)
    (z : Profile → K ⊗[ℚ] RationalDimensionCycle X 2)
    (hz : ∀ b, (X.rationalCycleClass 2).baseChange K (z b) = comparison (crossedEndomorphism b))
    (i : Fin 3) :
    (X.rationalCycleClass 2).baseChange K (projectorCycle K X z i) =
      comparison (exceptionalProjector i) := by
  unfold projectorCycle
  rw [exceptional_projector_expansion, map_sum, map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  let a := crossedPairingSign i b / 8
  let f := (X.rationalCycleClass 2).baseChange K
  calc
    f (a • z b) = a • f (z b) := (f.restrictScalars ℚ).map_smul a (z b)
    _ = a • comparison (crossedEndomorphism b) := congrArg (fun v => a • v) (hz b)
    _ = comparison (a • crossedEndomorphism b) := (comparison.map_smul a _).symm

/-- The trace-weighted exceptional class admits a genuine rational cycle
witness once the eight crossed pairings have been geometrically realized and
the indicated class has been identified with its rational Betti form. -/
theorem rational_cycle_from_crossed_pairings [FiniteDimensional ℚ K]
    (comparison : TripleMatrix →ₗ[ℚ] K ⊗[ℚ] X.rationalCohomology 4)
    (z : Profile → K ⊗[ℚ] RationalDimensionCycle X 2)
    (hz : ∀ b, (X.rationalCycleClass 2).baseChange K (z b) = comparison (crossedEndomorphism b))
    (w : Fin 3 → K) (a : X.rationalCohomology 4)
    (hRat : ∑ i, w i • comparison (exceptionalProjector i) = (1 : K) ⊗ₜ[ℚ] a) :
    ∃ q : RationalDimensionCycle X 2, X.rationalCycleClass 2 q = a := by
  let z' := ∑ i, w i • projectorCycle K X z i
  have hz' : (X.rationalCycleClass 2).baseChange K z' = (1 : K) ⊗ₜ[ℚ] a := by
    simpa only [z', map_sum, map_smul, projectorCycle_class K X comparison z hz] using hRat
  exact (X.mem_rationalAlgebraicClasses_iff 2 a).mp
    (Mumford.rationalCycle_of_cycleAfterCoefficientExtension K X 2 a z' hz')

end

#print axioms rational_cycle_from_crossed_pairings

end Mumford.ExceptionalCycles
