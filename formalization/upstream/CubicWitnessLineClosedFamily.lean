import MumfordUpstream.CubicWitnessLineWhitneyData

/-! The total family is closed inside the product of the parameter
open and the compact projective bundle. -/

namespace MumfordUpstream.CubicAmbientTopology

open Set Topology
open Mumford.CubicPlaneConfiguration MumfordUpstream.CubicAmbientSeparation

noncomputable section

set_option backward.isDefEq.respectTransparency false

private theorem closed_of_proper_fst {S M : Type} [TopologicalSpace S] [TopologicalSpace M]
    [T2Space M] (Z : Set (S × M)) (h : IsProperMap (fun z : Z => z.val.1)) : IsClosed Z := by
  let g (z : Z) := z.val.2
  have hg : Continuous g := continuous_snd.comp continuous_subtype_val
  let k (z : Z) := (z,g z)
  have hk : Continuous k := continuous_id.prodMk hg
  have he : IsEmbedding k := IsEmbedding.of_comp hk continuous_fst (by
    change IsEmbedding (id : Z → Z)
    exact IsEmbedding.id)
  have hr : range k = g.graph := by
    ext ⟨x,y⟩
    constructor
    · rintro ⟨z,hz⟩
      have hx : z = x := congrArg Prod.fst hz
      have hy : g z = y := congrArg Prod.snd hz
      exact (congrArg g hx).symm.trans hy
    · intro hxy
      exact ⟨x,Prod.ext rfl hxy⟩
  have hClosed : IsClosedEmbedding k := ⟨he,hr.symm ▸ hg.isClosed_graph⟩
  have hId : IsProperMap (id : M → M) := isProperMap_id
  have hZ : IsProperMap (Subtype.val : Z → S × M) := (h.prodMap hId).comp hClosed.isProperMap
  simpa only [Subtype.range_val] using hZ.isClosedMap.isClosed_range

theorem cubicWitnessLineTotal_isClosed {S : Set ℂ} (q : CubicBranchParameter)
    (hGood : ∀ s ∈ S, Function.Injective (branchLineFromWitness q s).points ∧
      (branchLineFromWitness q s).toPlaneParameter ∈ certifiedCubicPlaneParameters) :
    IsClosed (cubicWitnessLineTotal q S) := by
  let _ : T2Space CompactAmbient := compactAmbient_t2Space
  exact closed_of_proper_fst _ (branchLine_totalCubic_isProperMap q hGood)

#print axioms cubicWitnessLineTotal_isClosed

end
end MumfordUpstream.CubicAmbientTopology
