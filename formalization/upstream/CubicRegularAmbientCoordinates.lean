import MumfordUpstream.CubicWitnessAmbientSet
import MumfordUpstream.CubicAmbientCoordinateChanges
import MumfordUpstream.AnalyticPartialChartShrink

/-! The cubic near an unmarked point is a relative coordinate
hyperplane in an actual real affine chart of the ambient space. -/

namespace MumfordUpstream.CubicAmbientTopology

open Set Function
open Mumford.Cubic Mumford.CubicPlaneConfiguration
open MumfordUpstream.CubicRelativePurity MumfordUpstream.CubicAmbientSeparation
open MumfordUpstream.MarkedWhitneyHypersurfaceFamily
open scoped Manifold

noncomputable section

private abbrev A := (𝓘(ℝ,ℂ)).prod 𝓘(ℝ,AmbientModel)

set_option maxHeartbeats 3000000 in
theorem exists_cubicRegularAmbientCoordinates
    {S : Set ℂ} (hS : IsOpen S) (q : CubicBranchParameter)
    (hGood : ∀ s ∈ S, let u := branchLineFromWitness q s
      Function.Injective u.points ∧ u.toPlaneParameter ∈ certifiedCubicPlaneParameters ∧
        cubicProjectiveJacobianLocus (coefficients u.rows u.gamma) =
          range (movingSectionAmbientPoint u.rows u.gamma))
    (y : cubicWitnessAmbientSet q S) (hReg : cubicWitnessMark q y = none) :
    ∃ (ι : Type) (_ : Fintype ι) (i : ι)
      (c : OpenPartialHomeomorph (ℂ × (ι → ℂ)) (ℂ × CompactAmbient)),
      y.val ∈ c.target ∧
      ContMDiffOn 𝓘(ℝ,ℂ × (ι → ℂ)) A 2 c c.source ∧
      ContMDiffOn A 𝓘(ℝ,ℂ × (ι → ℂ)) 2 c.symm c.target ∧
      ∀ z ∈ c.source, (c z).1 = z.1 ∧ (c z ∈ cubicWitnessAmbientSet q S ↔ z.2 i = 0) := by
  let s := cubicWitnessAmbientBase y
  have hGood' (t : ℂ) (ht : t ∈ S) : Function.Injective (branchLineFromWitness q t).points ∧
      (branchLineFromWitness q t).toPlaneParameter ∈ certifiedCubicPlaneParameters :=
    ⟨(hGood t ht).1,(hGood t ht).2.1⟩
  have hJ : y.val.2 ∉ cubicProjectiveJacobianLocus
      (coefficients (branchLineFromWitness q s.val).rows (branchLineFromWitness q s.val).gamma) := by
    rw [(hGood s.val s.property).2.2]
    exact (cubicWitnessMark_eq_none y).mp hReg
  obtain ⟨u,p,x,i,U,hx,hxU,hLU,hIU,hYe⟩ :=
    branchLine_regular_has_relativeChart_analytic q hGood' s y.val.2 y.property.2 hJ
  obtain ⟨D,hD,hxD,hD₁,hD₂⟩ := exists_smooth_restriction_of_analytic_chart U hxU hLU hIU
  let V := U.restrOpen D hD
  let V' := V.restrOpen (Prod.fst ⁻¹' S) (hS.preimage continuous_fst)
  have hV₀ : (s.val,x) ∈ V'.source := ⟨hxD,s.property⟩
  let L := (modelToPatch p).symm
  let c := V'.symm.trans (relativeAmbientRealChart (u,p) L)
  have hzC (z : ℂ × (ProjectivePatchIndex p → ℂ)) :
      z ∈ c.source ↔ z ∈ V'.target := by
    rw [OpenPartialHomeomorph.trans_source]
    simp [relativeAmbientRealChart_source]
  have hc₀ : V' (s.val,x) ∈ c.source := (hzC _).mpr (V'.map_source hV₀)
  have heC : c (V' (s.val,x)) = y.val := by
    change relativeAmbientRealChart (u,p) L (V'.symm (V' (s.val,x))) = y.val
    rw [V'.left_inv hV₀,relativeAmbientRealChart_apply]
    refine Prod.ext rfl ?_
    change ambientChartParametrization (u,p) ((modelToPatch p).symm x) = y.val.2
    rwa [ambientChartParametrization,ContinuousLinearEquiv.apply_symm_apply]
  have hSrc : V'.source ⊆ V.source := fun z hz => hz.1
  have hTgt : V'.target ⊆ V.target := by
    intro z hz
    have hSource := V'.map_target hz
    have h := V.map_source (hSrc hSource)
    change V' (V'.symm z) ∈ V.target at h
    rwa [V'.right_inv hz] at h
  refine ⟨_,inferInstance,i,c,heC ▸ c.map_source hc₀,
    relativeAmbientRealChart_change_contMDiffOn (u,p) L V'.symm 2 (hD₂.mono hTgt),
    relativeAmbientRealChart_change_symm_contMDiffOn (u,p) L V'.symm 2 (hD₁.mono hSrc),?_⟩
  intro z hz
  have hzV := (hzC z).mp hz
  let w := V'.symm z
  have hw := V'.map_target hzV
  have hwS : w.1 ∈ S := hw.2
  have he : U w = z := V'.right_inv hzV
  have hYw := hYe ⟨w.1,hwS⟩ w.2
  have hb : z.1 = w.1 := by rw [← he]; exact hYw.1
  change (relativeAmbientRealChart (u,p) L w).1 = z.1 ∧
    (relativeAmbientRealChart (u,p) L w ∈ cubicWitnessAmbientSet q S ↔ z.2 i = 0)
  rw [relativeAmbientRealChart_apply]
  refine ⟨hb.symm,?_⟩
  have hPar : ambientChartParametrization (u,p) (L w.2) = projectivePatchMap u p w.2 := by
    change projectivePatchMap u p (modelToPatch p ((modelToPatch p).symm w.2)) = _
    rw [ContinuousLinearEquiv.apply_symm_apply]
  rw [hPar]
  change (w.1 ∈ S ∧ projectivePatchMap u p w.2 ∈ _) ↔ z.2 i = 0
  rw [← he]
  exact ⟨fun hy => hYw.2.mpr hy.2,fun hn => ⟨hwS,hYw.2.mp hn⟩⟩

#print axioms exists_cubicRegularAmbientCoordinates

end
end MumfordUpstream.CubicAmbientTopology
