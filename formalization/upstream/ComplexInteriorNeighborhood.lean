import MumfordUpstream.CompactInteriorOrthogonality
import MumfordUpstream.CubicWitnessComplexInterior

/-! Complex Betti classes vanishing on an open neighborhood of the
boundary lie in the scalar extension of the actual rational compact-support
extension image. The ordinary cohomology of that neighborhood can be
infinite-dimensional. -/

namespace MumfordUpstream.ComplexInteriorNeighborhood

open CategoryTheory TopologicalSpace
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open OAI.AlgebraicGeometry.ComplexMultiplication.CohomologyBaseChange.CM
open MumfordUpstream.CompactInteriorOrthogonality
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev C := ModuleCat.of ℂ ℂ

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]

/-- A vanishing restriction after complexification is enough to lift a
class from the scalar extension of the rational compact-support group. -/
theorem mem_baseChange_interiorExtension_of_neighborhood_zero (U N : Opens M)
    (hN : (U : Set M)ᶜ ⊆ N) (n : ℕ)
    (x : ℂ ⊗[ℚ] Basic.singularCohomology Q (TopCat.of M) n)
    (hx : subspaceCohomologyRestriction C (TopCat.of M) (N : Set M) n
      (singularCohomologyComplexification (TopCat.of M) n x) = 0) :
    x ∈ ((interiorExtension U n).hom.baseChange ℂ).range := by
  let Y := TopCat.of M
  let r := (subspaceCohomologyRestriction Q Y (N : Set M) n).hom
  let e := (interiorExtension U n).hom
  let i := Opens.inclusion' (X := Y) N
  have hz : r.baseChange ℂ x = 0 := by
    let c := singularCohomologyComplexification (TopCat.of N) n
    apply singularCohomologyComplexification_injective_of_dualEvaluation (TopCat.of N) n
    have h := singularCohomologyComplexification_naturality i n x
    change subspaceCohomologyRestriction C Y (N : Set M) n
      (singularCohomologyComplexification Y n x) = c (r.baseChange ℂ x) at h
    exact h.symm.trans (hx.trans c.map_zero.symm)
  have hk : x ∈ (r.ker.subtype.baseChange ℂ).range := by
    have hflat : (r.baseChange ℂ).ker = (r.ker.subtype.baseChange ℂ).range :=
      Module.Flat.ker_lTensor_eq ℂ ℂ r
    exact hflat ▸ LinearMap.mem_ker.mpr hz
  clear hx hz
  obtain ⟨z,rfl⟩ := hk
  change r.ker.subtype.baseChange ℂ z ∈ (e.baseChange ℂ).range
  refine TensorProduct.inductionOn (motive := fun w =>
    r.ker.subtype.baseChange ℂ w ∈ (e.baseChange ℂ).range) z (fun a y => ?_) (fun a b ha hb => ?_)
  · have hy : (r y.val) = 0 := LinearMap.mem_ker.mp y.property
    obtain ⟨t,ht⟩ := (mem_interiorExtension_range_iff_exists_neighborhood_zero U n y.val).2
      ⟨N,hN,hy⟩
    refine ⟨a ⊗ₜ[ℚ] t,?_⟩
    rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul]
    exact congrArg (fun u => a ⊗ₜ[ℚ] u) ht
  · rw [map_add]
    exact (e.baseChange ℂ).range.add_mem ha hb

#print axioms mem_baseChange_interiorExtension_of_neighborhood_zero

end
end MumfordUpstream.ComplexInteriorNeighborhood
