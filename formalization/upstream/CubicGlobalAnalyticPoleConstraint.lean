import MumfordUpstream.CubicConstrainedAnalyticPoleFrame

/-! The marked point condition is local on the ambient pole sheaf. -/

namespace MumfordUpstream.CubicAmbientTopology

open CategoryTheory TopologicalSpace Set
open OAI.AlgebraicGeometry.Comparison.Betti

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000

variable {W U : Opens CompactAmbient} (hU : U ≤ W) (p k : ℕ) (S : Set CompactAmbient)

/-- A global pole with a constrained expression on one open containing
the marked set satisfies the same constraint globally. -/
def globalConstrainedPoleOfRestriction (hS : IsClosed S) (hSU : S ⊆ (U : Set CompactAmbient))
    (z : ambientPoleFormsOnOpen p k ∅ W)
    (h : holomorphicOpenRestriction (inf_le_inf_right ambientComplement hU) p z.val ∈
      ambientPoleFormsOnOpen p k S U) :
    ambientPoleFormsOnOpen p k S W := by
  refine ⟨z.val,?_⟩
  intro a x hx
  by_cases hxU : x ∈ chartPreimageOpen a U
  · obtain ⟨r⟩ := h a x hxU
    have hu : chartPreimageOpen a U ≤ chartPreimageOpen a W := fun _ hy => hU hy
    let hr := r.le_preimage.trans hu
    refine ⟨⟨r.domain,r.point_mem,hr,r.numerator,?_⟩⟩
    let u := ambientPoleChartPullback a p W r.domain hr z.val
    have H := ambientPoleChartPullback_restrict a p hU le_rfl hr r.le_preimage z.val
    have hId : holomorphicOpenRestriction (inf_le_inf_right (affineComplement a) (le_rfl : r.domain ≤ r.domain)) p u = u :=
      Holomorphic.HolomorphicPullback.pullback_id p _
    exact (H.trans hId).symm.trans r.pullback_eq
  · obtain ⟨r⟩ := z.property a x hx
    let V : Opens AmbientModel :=
      ⟨(ambientChartParametrization a) ⁻¹' Sᶜ,
        hS.isOpen_compl.preimage (ambientChartParametrization_isOpenEmbedding a).continuous⟩
    have hxV : x ∈ V := fun h => hxU (hSU h)
    let s := r.refine (r.domain ⊓ V) inf_le_left ⟨r.point_mem,hxV⟩
    refine ⟨⟨s.domain,s.point_mem,s.le_preimage,⟨s.numerator.val,?_⟩,s.pullback_eq⟩⟩
    intro y hy
    exact (y.property.2 hy).elim

#print axioms globalConstrainedPoleOfRestriction

end
end MumfordUpstream.CubicAmbientTopology
