import MumfordUpstream.CubicCompactInteriorPure

/-! The native interior Hodge type suffices for odd projective restriction. -/

namespace MumfordUpstream.CubicAmbientTopology

open AlgebraicGeometry CategoryTheory Set
open Mumford.Betti Mumford.CubicPlaneConfiguration
open Mumford.Coniveau (ProjectiveBoundaryLocalizationDegreeFive)
open MumfordUpstream.ProjectiveBettiPure MumfordUpstream.PureHodgeTransport
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.LinearAlgebra.Foundations.HodgeStructureOf.HodgeStructure
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000

/-- Tate type of the negative intersection part, tested on one compact
realization of the whole regular open. -/
def CubicNativeOddTate (q : CubicPlaneParameter) : Prop :=
  ∀ (hJ : cubicProjectiveJacobianLocus (coefficients q.rows q.2) =
    range (movingSectionAmbientPoint q.rows q.2)),
    ∃ (W : Variety) (u : movingCubicRegularOver q hJ ⟶ W.toOver)
      (G : Pure (cubicFamilyIntersectionCohomology q 4) 4),
      W.complexDimension = 4 ∧ IsOpenImmersion u.left ∧ CubicInteriorHodgeRealization q hJ W u G ∧
        ∀ x, cubicFamilyIH4Sign q x = -x → x ∈ G.hodgeClasses 2

/-- The Tate type verified on one compact realization holds on each
compact realization of the same integral regular locus. -/
theorem cubicNativeOddTate_of_realization (q : CubicPlaneParameter)
    (hJ : cubicProjectiveJacobianLocus (coefficients q.rows q.2) =
      range (movingSectionAmbientPoint q.rows q.2))
    [IsIntegral (movingCubicRegularOver q hJ).left] [Nonempty (movingCubicRegularOver q hJ).left]
    (loc : ProjectiveBoundaryLocalizationDegreeFive) (hTate : CubicNativeOddTate q)
    (W : Variety) (hW : W.complexDimension = 4) (u : movingCubicRegularOver q hJ ⟶ W.toOver)
    [IsOpenImmersion u.left]
    {G : Pure (cubicFamilyIntersectionCohomology q 4) 4}
    (hG : CubicInteriorHodgeRealization q hJ W u G)
    (x : cubicFamilyIntersectionCohomology q 4) (hx : cubicFamilyIH4Sign q x = -x) :
    x ∈ G.hodgeClasses 2 := by
  obtain ⟨W₀,u₀,G₀,hW₀,hu₀,hG₀,hTate₀⟩ := hTate hJ
  let : IsOpenImmersion u₀.left := hu₀
  have hEq := cubicInteriorHodgeRealization_piece_eq q hJ loc hW₀ hW u₀ u hG₀ hG (2,2)
  change (1 : ℂ) ⊗ₜ[ℚ] x ∈ G.piece 2 2
  rw [← hEq]
  exact hTate₀ x hx


#print axioms cubicNativeOddTate_of_realization

end
end MumfordUpstream.CubicAmbientTopology
