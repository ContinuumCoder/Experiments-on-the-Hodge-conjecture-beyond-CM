import MumfordUpstream.HolomorphicDimensionVanishing
import OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic.SheafComplex

/-! Holomorphic form sheaves vanish in degrees above the complex dimension. -/

namespace MumfordUpstream.HolomorphicDimensionVanishing

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open OAI.AlgebraicGeometry.Comparison.Betti
open scoped Manifold ContDiff

noncomputable section

variable (E T : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [FiniteDimensional ℂ E]
  [TopologicalSpace T] [ChartedSpace E T] [IsManifold 𝓘(ℂ, E) ∞ T]

/-- Terms of the analytic holomorphic de Rham complex vanish above the dimension. -/
theorem holomorphicSheafComplex_isZero_of_finrank_lt {n : ℕ} (h : Module.finrank ℂ E < n) :
    IsZero ((Holomorphic.SheafComplex.sheafComplex E T).X n) := by
  change IsZero ((presheafToSheaf (Opens.grothendieckTopology T) (ModuleCat.{0} ℂ)).obj
    ((Holomorphic.Presheaf.presheafComplex E T).X n))
  apply Functor.map_isZero
  rw [Functor.isZero_iff]
  intro U
  change IsZero (ModuleCat.of ℂ (Holomorphic.DeRhamComplex.forms E U.unop n))
  apply ModuleCat.isZero_iff_subsingleton.mpr
  exact ⟨fun a b => (holomorphicForms_eq_zero_of_finrank_lt h a).trans
    (holomorphicForms_eq_zero_of_finrank_lt h b).symm⟩

#print axioms holomorphicSheafComplex_isZero_of_finrank_lt

end
end MumfordUpstream.HolomorphicDimensionVanishing
