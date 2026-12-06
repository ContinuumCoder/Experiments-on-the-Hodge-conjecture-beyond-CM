import OAI.AlgebraicTopology.Cohomology.Singular.ChartLocalContractible

/-! Cofinal chart neighborhoods contract to the specified point. -/

namespace Mumford.Betti

open TopologicalSpace
open OAI.AlgebraicTopology.Cohomology.Singular.ChartLocalContractible

theorem exists_contractible_chart_neighborhood
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : Type} [TopologicalSpace T] [ChartedSpace E T]
    (t : T) (W : Opens T) (ht : t ∈ W) :
    ∃ (V : Opens T) (htV : t ∈ V), V ≤ W ∧
      Nonempty (ContinuousMap.Homotopy (.const V ⟨t,htV⟩) (.id V)) := by
  obtain ⟨V, ⟨htV,hV⟩, hVW⟩ :=
    (openContractible_basis_of_chartedSpace E T t).mem_iff.mp (W.isOpen.mem_nhds ht)
  let : ContractibleSpace V := hV
  obtain ⟨c,⟨H⟩⟩ := id_nullhomotopic V
  let q := PathConnectedSpace.somePath (⟨t,htV⟩ : V) c
  let Q : ContinuousMap.Homotopy (.const V ⟨t,htV⟩) (.const V c) :=
    ⟨⟨fun u => q u.1,q.continuous.comp continuous_fst⟩,fun _ => q.source,fun _ => q.target⟩
  exact ⟨V,htV,hVW,⟨Q.trans H.symm⟩⟩

#print axioms exists_contractible_chart_neighborhood

end Mumford.Betti
