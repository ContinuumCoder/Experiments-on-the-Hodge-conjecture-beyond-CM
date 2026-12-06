import MumfordUpstream.ClosedSNCColumnConstants
import MumfordUpstream.ComplexPointsOfProperImages

/-! Analytification identifies the closed union of the marked boundary
components with the complement of the marked open. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open AlgebraicGeometry CategoryTheory Set TopologicalSpace
open Mumford.Betti
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open MumfordUpstream.SurjectiveComplexPoints

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private abbrev CS := Over OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace.complexBase
private abbrev PT (W : Variety) := schemeComplexPointsFunctor.obj W.toOver

variable {U : CS} {W : Variety} {u : U ⟶ W.toOver} (D : CompactSNCBoundary W u)

abbrev CompactSNCBoundary.closedUnion : Set (PT W) := ⋃ i, D.closedComponent i

theorem CompactSNCBoundary.closedUnion_isClosed : IsClosed D.closedUnion :=
  isClosed_iUnion_of_finite D.closedComponent_isClosed

theorem CompactSNCBoundary.closedUnion_eq_complement [IsOpenImmersion u.left] :
    D.closedUnion = (range (schemeComplexPoints.map u))ᶜ := by
  ext x
  change x ∈ ⋃ i, range (schemeComplexPoints.map (D.inclusion i)) ↔
    x ∉ range (schemeComplexPoints.map u)
  rw [complexPoint_mem_image_iff u]
  change _ ↔ x.underlying ∈ (range u.left)ᶜ
  rw [D.boundary]
  simp only [mem_iUnion]
  apply exists_congr
  intro i
  let : IsClosedImmersion (D.inclusion i).left := D.closedInclusion i
  exact complexPoint_mem_image_iff (D.inclusion i) x

#print axioms CompactSNCBoundary.closedUnion_eq_complement

end
end MumfordUpstream.GaussianWeierstrassGraphComparison
