import MumfordUpstream.GeometricConiveau
import MumfordUpstream.BettiPushforward
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-! Algebraic representatives of fiber Hodge classes supply individual
surface classes spanning the Tate coefficient quotient. -/

namespace Mumford.Betti

open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

/-- A Tate quotient of the odd fourth cohomology has a basis cut out by
individual algebraic surfaces once its basis can be lifted to Hodge classes
and those classes are algebraic. The odd projection may be absorbed into
the map to the quotient. -/
theorem exists_surface_basis_of_tate_quotient (X : Variety)
    {L : Type} [AddCommGroup L] [Module ℚ L] [FiniteDimensional ℚ L]
    (hodge : Submodule ℚ (X.rationalCohomology 4))
    (q : X.rationalCohomology 4 →ₗ[ℚ] L)
    (hLift : hodge.map q = ⊤) (hAlgebraic : hodge ≤ X.rationalAlgebraicClasses 2) :
    ∃ (r : ℕ) (D : Fin r → DimensionCycleSupport X 2),
      LinearIndependent ℚ (fun i => q (D i).rationalCycleClass) ∧
      Submodule.span ℚ (Set.range (fun i => q (D i).rationalCycleClass)) = ⊤ := by
  classical
  let c : DimensionCycleSupport X 2 → L := fun D => q D.rationalCycleClass
  have ht : Submodule.span ℚ (Set.range c) = ⊤ := by
    apply top_unique
    rw [← hLift]
    have hMap := Submodule.map_mono (f := q) hAlgebraic
    rw [X.rationalAlgebraicClasses_eq_span, Submodule.map_span] at hMap
    apply hMap.trans
    apply Submodule.span_mono
    rintro _ ⟨_,⟨D,rfl⟩,rfl⟩
    exact ⟨D,rfl⟩
  obtain ⟨s,hs,hSpan,hInd⟩ := Submodule.exists_fun_fin_finrank_span_eq ℚ (Set.range c)
  choose D hD using hs
  have hf : (fun i => q (D i).rationalCycleClass) = s := funext hD
  refine ⟨_,D, ?_, ?_⟩
  · rwa [hf]
  · rw [hf, hSpan, ht]

#print axioms exists_surface_basis_of_tate_quotient

end
end Mumford.Betti
