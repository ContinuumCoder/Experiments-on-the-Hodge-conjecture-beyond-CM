import MumfordUpstream.CubicFamilyDeligne
import MumfordUpstream.CubicOddHodgeType
import MumfordUpstream.CubicSingleChartJacobian

/-! The moving cubic's two-point singular stratum and the final
purity argument on its actual rational intersection cohomology. -/

namespace MumfordUpstream.CubicAmbientTopology

open Set
open Mumford.Cubic Mumford.CubicPlaneConfiguration
open MumfordUpstream.CubicProjectiveTopology
open OAI.LinearAlgebra.Foundations.HodgeStructureOf.HodgeStructure
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false

theorem movingSectionAmbientPoints_ne (q : CubicPlaneParameter) :
    movingSectionAmbientPoint q.rows q.2 0 ≠ movingSectionAmbientPoint q.rows q.2 1 := by
  intro h
  have he := (ambientChartParametrization_isOpenEmbedding finiteEChart).injective h
  have ha : actualFramedCenter q.rows q.2 0 = actualFramedCenter q.rows q.2 1 := by
    apply witnessAffineToAmbientModel.injective
    simpa only [movingSectionChart, add_zero] using he
  have h01 : (0 : ℂ) = 1 := congrFun ha 3
  exact zero_ne_one h01

/-- The Jacobian locus on a neighborhood of the actual witness consists
of the two distinct moving projective points. -/
theorem witness_has_certified_exact_twoSection_neighborhood :
    ∃ U : Set CertifiedCubicPlaneParameter, IsOpen U ∧
      ⟨cubicWitnessPlaneParameter, cubicWitnessPlaneParameter_mem_certified⟩ ∈ U ∧
      ∀ q ∈ U, cubicProjectiveJacobianLocus (coefficients q.val.rows q.val.2) =
        range (movingSectionAmbientPoint q.val.rows q.val.2) ∧
        movingSectionAmbientPoint q.val.rows q.val.2 0 ≠ movingSectionAmbientPoint q.val.rows q.val.2 1 := by
  obtain ⟨U,hU,hW,hJ⟩ := witness_has_certified_twoSection_neighborhood cubicWitnessPlaneParameter_mem_certified
  refine ⟨U,hU,hW,fun q hq => ⟨le_antisymm (hJ q hq) ?_, movingSectionAmbientPoints_ne q.val⟩⟩
  obtain ⟨h₀,_,hA,_,_⟩ := q.property
  rintro _ ⟨j,rfl⟩
  exact movingSectionAmbientPoint_mem_projectiveJacobian q.val.rows q.val.2 h₀ hA j

abbrev ComplexCubicFamilyIH4 (q : CubicPlaneParameter) := ℂ ⊗[ℚ] cubicFamilyIntersectionCohomology q 4

abbrev cubicFamilyIH4ComplexSign (q : CubicPlaneParameter) : Module.End ℂ (ComplexCubicFamilyIH4 q) :=
  (cubicFamilyIH4Sign q).toLinearMap.baseChange ℂ

def cubicFamilyOddIH4 (q : CubicPlaneParameter) : Submodule ℂ (ComplexCubicFamilyIH4 q) :=
  (cubicFamilyIH4ComplexSign q + LinearMap.id).ker

/-- Once the odd part of the third filtration vanishes, the actual rational
odd intersection classes of the moving fibre have middle Hodge type. -/
theorem cubicFamilyOdd_rational_hodge_of_filtered_zero (q : CubicPlaneParameter)
    (H : Pure (cubicFamilyIntersectionCohomology q 4) 4) (F : ℤ → Submodule ℂ (ComplexCubicFamilyIH4 q))
    (hF : ∀ p r : ℕ, 3 ≤ p → H.piece p r ≤ F 3)
    (hDeck : ∀ (p r : ℕ) {x}, x ∈ H.piece p r → cubicFamilyIH4ComplexSign q x ∈ H.piece p r)
    (hzero : F 3 ⊓ cubicFamilyOddIH4 q = ⊥) (v : cubicFamilyIntersectionCohomology q 4)
    (hv : cubicFamilyIH4Sign q v = -v) : v ∈ H.hodgeClasses 2 :=
  pureWeightFour_odd_rational_hodge_of_filtered_zero (cubicFamilyIH4Sign q).toLinearMap
    (cubicFamilyIH4Sign_involutive q) H F hF hDeck hzero v hv

#print axioms witness_has_certified_exact_twoSection_neighborhood
#print axioms cubicFamilyOdd_rational_hodge_of_filtered_zero

end

end MumfordUpstream.CubicAmbientTopology
