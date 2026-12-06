import MumfordUpstream.CubicNativeOddTate
import MumfordUpstream.CubicCompactInteriorSign
import MumfordUpstream.CubicFamilyHodgeType
import MumfordUpstream.HodgeFiltrationVariation

/-! Vanishing of the third filtration implies Tate type on the native
negative intersection group. -/

namespace MumfordUpstream.CubicAmbientTopology

open AlgebraicGeometry CategoryTheory Set
open Mumford.Betti Mumford.CubicPlaneConfiguration
open MumfordUpstream.HodgeFiltrationVariation
open OAI.LinearAlgebra.Foundations.HodgeStructureOf.HodgeStructure

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2100000

/-- Testing the third filtration on one equivariant compact realization
is enough to verify the native Tate type of its whole negative group. -/
theorem cubicNativeOddTate_of_oddF3_zero (q : CubicPlaneParameter)
    (hJ : cubicProjectiveJacobianLocus (coefficients q.rows q.2) =
      range (movingSectionAmbientPoint q.rows q.2))
    (W : Variety) (hW : W.complexDimension = 4) (u : movingCubicRegularOver q hJ ⟶ W.toOver)
    [IsOpenImmersion u.left] (d : W.toOver ⟶ W.toOver)
    (hd : u ≫ d = movingCubicRegularAlgebraicSign q hJ ≫ u)
    {G : Pure (cubicFamilyIntersectionCohomology q 4) 4}
    (hG : CubicInteriorHodgeRealization q hJ W u G)
    (hZero : pureFiltration G 3 ⊓ cubicFamilyOddIH4 q = ⊥) : CubicNativeOddTate q := by
  intro hJ'
  refine ⟨W,u,G,hW,inferInstance,hG,?_⟩
  apply cubicFamilyOdd_rational_hodge_of_filtered_zero q G (pureFiltration G)
  · intro p k hp
    exact piece_le_pureFiltration G p k (by exact_mod_cast hp)
  · intro p k x hx
    exact cubicInteriorHodgeRealization_signPreservesHodge q hJ W u d hd hG (p,k) hx
  · exact hZero

#print axioms cubicNativeOddTate_of_oddF3_zero

end
end MumfordUpstream.CubicAmbientTopology
