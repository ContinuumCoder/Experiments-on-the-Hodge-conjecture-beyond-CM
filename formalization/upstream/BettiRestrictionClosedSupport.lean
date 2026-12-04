import MumfordUpstream.GeometricConiveau

/-! Vanishing on an actual open immersion puts a Betti class in support
on its closed complement. -/

namespace Mumford.Coniveau

open CategoryTheory Set Topology
open OAI.AlgebraicGeometry.CycleClass.Geometric.LocalHomology.Cycles
open OAI.AlgebraicTopology.Cohomology.Singular

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

theorem mem_supportedCohomology_compl_range_of_Betti_restrict_zero
    (X : Variety) {U : TopCat.{0}} (j : U ⟶ TopCat.of X.analyticSpace)
    (hj : IsOpenEmbedding j) (n : ℕ) (a : X.rationalCohomology n)
    (ha : Functor.singularCohomologyPullback (ModuleCat.of ℚ ℚ) j n a = 0) :
    a ∈ supportedCohomology X (range j)ᶜ n := by
  let Q := ModuleCat.of ℚ ℚ
  let X₀ := TopCat.of X.analyticSpace
  let V := TopCat.of (range j)
  let e : U ≅ V := TopCat.isoOfHomeo hj.isEmbedding.toHomeomorph
  let i : V ⟶ X₀ := subspaceInclusion X₀ (range j)
  have hEq : e.hom ≫ i = j := by ext x; rfl
  let h := Functor.singularCohomologyPullback Q e.hom n
  let k := Functor.singularCohomologyPullback Q i n
  let : IsIso h := inferInstanceAs (IsIso ((Functor.singularCohomologyFunctor Q n).map e.hom.op))
  have hz : h (k a) = 0 := by
    have he := Functor.singularCohomologyPullback_comp Q e.hom i n
    rw [hEq] at he
    exact (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom he) a).symm.trans ha
  have hk : k a = 0 := by
    apply (ModuleCat.mono_iff_injective h).mp inferInstance
    rw [hz,map_zero]
  rw [supportedCohomology_eq_ker,compl_compl,LinearMap.mem_ker]
  exact hk

#print axioms mem_supportedCohomology_compl_range_of_Betti_restrict_zero

end
end Mumford.Coniveau
