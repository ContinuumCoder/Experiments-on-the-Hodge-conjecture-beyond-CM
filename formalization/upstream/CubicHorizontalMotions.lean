import MumfordUpstream.CubicHorizontalField
import MumfordUpstream.RegularMarkedChartFlow
import MumfordUpstream.NewtonMarkedChartMotion

/-! The horizontal field gives a local motion at every point of the
central fibre, including the marked sections. -/

namespace MumfordUpstream.CubicAmbientTopology

open Function Set Filter Metric
open Mumford.Cubic Mumford.CubicPlaneConfiguration
open MumfordUpstream.CubicAnalyticJets MumfordUpstream.MarkedWhitneyHypersurfaceFamily
open MumfordUpstream.CubicAmbientSeparation
open scoped Manifold ContDiff Topology

noncomputable section

private abbrev M := ℂ × CompactAmbient
private abbrev A := cubicRealModel

set_option maxHeartbeats 4200000 in
theorem exists_cubicHorizontalMotion_at_regular
    {S : Set ℂ} (hS : IsOpen S) (q : CubicBranchParameter) (s : S)
    (hGood : ∀ t ∈ S, let b := branchLineFromWitness q t
      Function.Injective b.points ∧ b.toPlaneParameter ∈ certifiedCubicPlaneParameters ∧
        cubicProjectiveJacobianLocus (coefficients b.rows b.gamma) = range (movingSectionAmbientPoint b.rows b.gamma))
    (D : CubicMarkedCompactTube q S s) (θ : ℂ)
    (hCont : ∀ j, Continuous (fun t : S => sectionPoint q t j))
    (v : (x : M) → TangentSpace A x) (x : cubicWitnessAmbientSet q S) (hx : x.val.1 = s.val)
    (hReg : cubicWitnessMark q x = none)
    (hV : ContMDiffAt A A.tangent 1 (fun y => (⟨y,v y⟩ : TangentBundle A M)) x.val)
    (hTan : ∀ y : cubicWitnessAmbientSet q S, y.val.1 ∈ closedBall s.val D.radius →
      cubicWitnessMark q y = none →
      v y.val ∈ tangentOfVanishingIdeal (I := A) (cubicWitnessAmbientSet q S) y.val ∧
        mfderiv A 𝓘(ℝ,ℂ) Prod.fst y.val (v y.val) = θ) :
    ∃ P : MarkedLocalMotion (Prod.fst ∘ Subtype.val) (cubicWitnessMark q) Subtype.val v θ,
      x ∈ P.source := by
  classical
  letI : T2Space CompactAmbient := compactAmbient_t2Space
  let F := ⋃ j, cubicMarkedTraceDisk q s D.radius j
  have hF : IsClosed F := isClosed_iUnion_of_finite fun j =>
    (cubicMarkedTraceDisk_compact q s D.radius j D.disk_base (hCont j)).isClosed
  have hxB : x.val.1 ∈ ball s.val D.radius := by rw [hx]; exact mem_ball_self D.radius_pos
  have hxF : x.val ∉ F := (cubicWitnessMark_eq_none_iff_outside_traces q s D.radius x
    (ball_subset_closedBall hxB)).mp hReg
  obtain ⟨ι,hι,i,c,hc,hcs,hci,hEq⟩ := exists_cubicRegularAmbientCoordinates hS q hGood x hReg
  let O : Set M := Prod.fst ⁻¹' ball s.val D.radius ∩ Fᶜ
  have hO : IsOpen O := (isOpen_ball.preimage continuous_fst).inter hF.isOpen_compl
  let U := c.source ∩ c ⁻¹' O
  have hU : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    have hs := c.open_source.mem_nhds hz.1
    exact inter_mem hs (((c.continuousOn _ hz.1).continuousAt hs).preimage_mem_nhds (hO.mem_nhds hz.2))
  have hxU : c.symm x.val ∈ U := ⟨c.map_target hc,by rw [mem_preimage,c.right_inv hc]; exact ⟨hxB,hxF⟩⟩
  have hUreg (z : ℂ × (ι → ℂ)) (hz : z ∈ U) (hy : c z ∈ cubicWitnessAmbientSet q S) :
      cubicWitnessMark q ⟨c z,hy⟩ = none :=
    (cubicWitnessMark_eq_none_iff_outside_traces q s D.radius ⟨c z,hy⟩
      (ball_subset_closedBall hz.2.1)).mpr hz.2.2
  refine exists_regularMarkedChartMotion c (cubicWitnessAmbientSet q S) Prod.fst
    (cubicWitnessMark q) v θ x hU hc hxU (fun _ hz => hz.1) (hcs.of_le (by decide)) hci
    contMDiff_fst hV (cubicNormalCoordinate i) (cubicNormalAxis i)
    (cubicNormalCoordinate_axis i) (ContinuousLinearMap.fst ℝ ℂ (ι → ℂ))
    (fun z hz => (hEq z hz).1) (fun z hz => (hEq z hz).2) hUreg ?_
  exact fun z hz hy => hTan ⟨c z,hy⟩ (ball_subset_closedBall hz.2.1) (hUreg z hz hy)

set_option maxHeartbeats 4600000 in
theorem exists_cubicHorizontalMotion_at_marked
    {S : Set ℂ} (hS : IsOpen S) (q : CubicBranchParameter) (s : S)
    (D : CubicMarkedCompactTube q S s) (θ : ℂ)
    (v : (x : M) → TangentSpace A x) (x : cubicWitnessAmbientSet q S) (hx : x.val.1 = s.val)
    (j : Fin 2) (hMark : cubicWitnessMark q x = some j)
    (hAgree : ∀ j (y : M), y ∈ (D.patch j).inner → y ∈ cubicAmbientDisk q s D.radius →
      v y = (D.patch j).horizontalField θ y) :
    ∃ P : MarkedLocalMotion (Prod.fst ∘ Subtype.val) (cubicWitnessMark q) Subtype.val v θ,
      x ∈ P.source := by
  let P := D.patch j
  let U := ball (s.val,(0 : NewtonVariable → ℂ)) (P.radius / 2) ∩ Prod.fst ⁻¹' ball s.val D.radius
  have hU : IsOpen U := isOpen_ball.inter (isOpen_ball.preimage continuous_fst)
  have hU₀ : (s.val,0) ∈ U := by
    refine ⟨mem_ball_self (by linarith [P.radius_pos]), ?_⟩
    change s.val ∈ ball s.val D.radius
    exact mem_ball_self D.radius_pos
  have hUB : U ⊆ ball (s.val,0) P.radius :=
    fun z hz => ball_subset_ball (by linarith [P.radius_pos]) hz.1
  have hUC : U ⊆ P.chart.source := hUB.trans (ball_subset_closedBall.trans P.closedBall_source)
  have hUS : U ⊆ Prod.fst ⁻¹' S :=
    fun z hz => D.disk_base (ball_subset_closedBall hz.2)
  have hLocal (z : ℂ × (NewtonVariable → ℂ)) (hz : z ∈ U)
      (hy : P.chart z ∈ cubicWitnessAmbientSet q S) (_ : z.2 ≠ 0) :
      v (P.chart z) = chartVectorFieldPushforward (I := A) P.chart
        (fun y => (θ,relativeNewtonHorizontalFibreVector P.equation θ y)) (P.chart z) :=
    hAgree j _ ⟨z,ball_subset_closedBall hz.1,rfl⟩
      ⟨hy,by
        change (P.chart z).1 ∈ closedBall s.val D.radius
        rw [(P.chart_base z (hUC hz)).2]
        exact ball_subset_closedBall hz.2⟩
  obtain ⟨y,W,hy,hWy⟩ := exists_newtonMarkedChartMotion P.equation P.chart (cubicWitnessAmbientSet q S)
    Prod.fst (cubicWitnessMark q) j v θ hS P.convenient s.property hU hU₀ hUC hUS
    (P.chart_smooth.of_le (by decide)) (fun z hz => (P.chart_base z hz).2) P.chart_equation
    (fun z hz hY => D.mark_at_chart j z (hUB hz) (ball_subset_closedBall hz.2) hY) hLocal
  have hx' := (cubicWitnessMark_eq_some x j (D.section_injective _)).mp hMark
  have hs' : cubicWitnessAmbientBase x = s := Subtype.ext hx
  have hEq : x.val = (s.val,sectionPoint q s j) := Prod.ext hx (hs' ▸ hx').symm
  have hy' := hy.trans (P.chart_section s (hUC hU₀))
  have hxy : x = y := Subtype.ext (hEq.trans hy'.symm)
  exact ⟨W,hxy.symm ▸ hWy⟩

#print axioms exists_cubicHorizontalMotion_at_regular
#print axioms exists_cubicHorizontalMotion_at_marked

end
end MumfordUpstream.CubicAmbientTopology
