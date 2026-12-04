import OAI.AlgebraicGeometry.HodgeConjecture.CMVariety.CycleClasses
import OAI.AlgebraicGeometry.Resolution.Blowups.Strong
import OAI.AlgebraicGeometry.Cycles.Functoriality.Resolution
import OAI.AlgebraicGeometry.CycleClass.Thom.GeometricTrace
import OAI.Analysis.HodgeTheory.Decomposition.Constructions

/-! Native algebraic cycle classes have Hodge type. Only the pinned
resolution, functoriality, and Hodge decomposition results are used. -/

namespace Mumford.GeometricCorrespondences

open OAI OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open OAI.AlgebraicGeometry.Foundations.Scheme.IntegralProjective

/-- The actual rational dimension-cycle map lands in the native rational
Hodge subspace. -/
theorem rationalCycleClass_mem_hodge (X : IntegralProjectiveVariety) (p : ℕ)
    (Z : RationalDimensionCycle X p) : X.rationalCycleClass p Z ∈ X.rationalHodgeClasses p := by
  apply HodgeConjecture.CMVariety.CycleClasses.CM.Abelian.cycleClassesAreHodge_of_geometric_inputs
    Resolution.Blowups.Strong.Construction.resolution_of_singularities
    Cycles.Functoriality.Resolution.Construction.cycleClass_of_resolution
    Analysis.HodgeTheory.Decomposition.Constructions.hodge_decomposition_and_filtration
  rw [CycleClass.Thom.GeometricTrace.Constructions.HigherThom.rationalCycleClassMap_eq_geometric]
  exact ⟨Z, rfl⟩

#print axioms rationalCycleClass_mem_hodge

end Mumford.GeometricCorrespondences
