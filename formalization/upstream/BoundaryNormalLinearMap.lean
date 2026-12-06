import Mathlib.LinearAlgebra.Dimension.LinearMap
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Pi

/-! Expected codimension gives independence of the normal equations.
A submersion on their common kernel then gives simultaneous normal
and base coordinates. -/

namespace MumfordUpstream.RelativeBoundaryCoordinates

open Function

noncomputable section

variable {K E F J : Type*} [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]
  [AddCommGroup F] [Module K F] [Fintype J]

theorem jointNormals_surjective
    (N : E →ₗ[K] (J → K)) (hDim : Module.finrank K N.ker + Fintype.card J = Module.finrank K E) :
    Surjective N := by
  have h := N.finrank_range_add_finrank_ker
  have hr : Module.finrank K N.range = Module.finrank K (J → K) := by
    rw [Module.finrank_pi]
    omega
  exact LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq hr)

theorem jointBaseNormals_surjective (N : E →ₗ[K] (J → K)) (f : E →ₗ[K] F)
    (hDim : Module.finrank K N.ker + Fintype.card J = Module.finrank K E)
    (hBase : Surjective (f.comp N.ker.subtype)) :
    Surjective (f.prod N) := by
  intro y
  obtain ⟨x,hx⟩ := jointNormals_surjective N hDim y.2
  obtain ⟨w,hw⟩ := hBase (y.1-f x)
  refine ⟨x+w,?_⟩
  apply Prod.ext
  · change f (x+w) = y.1
    rw [map_add, show f w = y.1-f x from hw, add_sub_cancel]
  · change N (x+w) = y.2
    rw [map_add, hx, show N (w : E) = 0 from w.property, add_zero]

#print axioms jointBaseNormals_surjective

end
end MumfordUpstream.RelativeBoundaryCoordinates
