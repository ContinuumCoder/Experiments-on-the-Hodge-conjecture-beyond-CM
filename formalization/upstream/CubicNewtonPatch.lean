import MumfordUpstream.CubicNewtonAmbientCoordinates
import MumfordUpstream.RelativeNewtonHorizontalLift
import Mathlib.Topology.MetricSpace.ProperSpace

/-! Small open and closed neighborhoods in an actual Newton
chart around one of the two marked points. -/

namespace MumfordUpstream.CubicAmbientTopology

open Set Function Filter Metric MvPolynomial
open Mumford.Cubic Mumford.CubicPlaneConfiguration
open MumfordUpstream.CubicAnalyticJets MumfordUpstream.MarkedWhitneyHypersurfaceFamily
open scoped Manifold Topology ContDiff

noncomputable section

private abbrev A := (𝓘(ℝ,ℂ)).prod 𝓘(ℝ,AmbientModel)
private abbrev N := ℂ × (NewtonVariable → ℂ)

/-- The marked polynomial and its real coordinates in a small ball. -/
structure CubicNewtonPatch (q : CubicBranchParameter) (S : Set ℂ) (s : S) (j : Fin 2) where
  chart : OpenPartialHomeomorph N (ℂ × CompactAmbient)
  equation : MvPolynomial NewtonVariable (Polynomial ℂ)
  convenient : ConvenientFixedNewtonFamily S equation
  radius : ℝ
  radius_pos : 0 < radius
  closedBall_source : closedBall (s.val,0) radius ⊆ chart.source
  chart_smooth : ContMDiffOn 𝓘(ℝ,N) A 2 chart chart.source
  inverse_smooth : ContMDiffOn A 𝓘(ℝ,N) 2 chart.symm chart.target
  chart_base (z : N) (hz : z ∈ chart.source) : z.1 ∈ S ∧ (chart z).1 = z.1
  chart_equation (z : N) (hz : z ∈ chart.source) :
    chart z ∈ cubicWitnessAmbientSet q S ↔ parameterPolynomialEquation equation z = 0
  chart_section (t : S) (ht : (t.val,0) ∈ chart.source) : chart (t.val,0) = (t.val,sectionPoint q t j)
  gradient (z : N) (hz : z ∈ ball (s.val,0) radius) (hn : z.2 ≠ 0) :
    relativeNewtonFibreGradient equation z ≠ 0

private theorem mem_ball_base_normal {s : ℂ} {z : N} {r : ℝ} :
    z ∈ ball (s,0) r ↔ ‖z.1-s‖ < r ∧ ‖z.2‖ < r := by
  simp only [mem_ball,dist_eq_norm,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_zero,max_lt_iff]

def CubicNewtonPatch.outer {q : CubicBranchParameter} {S : Set ℂ} {s : S} {j : Fin 2}
    (P : CubicNewtonPatch q S s j) : Set (ℂ × CompactAmbient) :=
  P.chart '' ball (s.val,0) P.radius

def CubicNewtonPatch.inner {q : CubicBranchParameter} {S : Set ℂ} {s : S} {j : Fin 2}
    (P : CubicNewtonPatch q S s j) : Set (ℂ × CompactAmbient) :=
  P.chart '' closedBall (s.val,0) (P.radius / 2)

theorem CubicNewtonPatch.open_outer {q : CubicBranchParameter} {S : Set ℂ} {s : S} {j : Fin 2}
    (P : CubicNewtonPatch q S s j) : IsOpen P.outer := by
  exact P.chart.isOpen_image_of_subset_source isOpen_ball
    (ball_subset_closedBall.trans P.closedBall_source)

theorem CubicNewtonPatch.compact_inner {q : CubicBranchParameter} {S : Set ℂ} {s : S} {j : Fin 2}
    (P : CubicNewtonPatch q S s j) : IsCompact P.inner := by
  exact (isCompact_closedBall _ _).image_of_continuousOn
    (P.chart.continuousOn.mono ((closedBall_subset_closedBall (by linarith [P.radius_pos])).trans P.closedBall_source))

theorem CubicNewtonPatch.inner_subset_outer {q : CubicBranchParameter} {S : Set ℂ} {s : S} {j : Fin 2}
    (P : CubicNewtonPatch q S s j) : P.inner ⊆ P.outer :=
  image_mono (closedBall_subset_ball (by linarith [P.radius_pos]))

theorem CubicNewtonPatch.section_mem_inner {q : CubicBranchParameter} {S : Set ℂ} {s : S} {j : Fin 2}
    (P : CubicNewtonPatch q S s j) (t : S) (ht : ‖t.val-s.val‖ ≤ P.radius / 2) :
    (t.val,sectionPoint q t j) ∈ P.inner := by
  have hB : (t.val,(0 : NewtonVariable → ℂ)) ∈ closedBall (s.val,0) (P.radius / 2) := by
    simpa only [mem_closedBall,dist_eq_norm,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_zero,
      norm_zero,max_le_iff] using And.intro ht (by linarith [P.radius_pos] : 0 ≤ P.radius / 2)
  have hS := P.closedBall_source (closedBall_subset_closedBall (by linarith [P.radius_pos]) hB)
  exact ⟨_,hB,P.chart_section t hS⟩

set_option maxHeartbeats 3000000 in
theorem exists_cubicNewtonPatch_subordinate
    {S : Set ℂ} (hS : IsOpen S) (q : CubicBranchParameter) (j : Fin 2) (s : S)
    (K : RelativeCubicNewtonChart q S j) (hK : ConvenientFixedNewtonFamily S K.equation)
    {U : Set (ℂ × CompactAmbient)} (hU : IsOpen U) (hU₀ : (s.val,sectionPoint q s j) ∈ U) :
    ∃ P : CubicNewtonPatch q S s j, P.outer ⊆ U := by
  obtain ⟨c,hc,hc₂,hci₂,hValue,hSection⟩ := exists_cubicNewtonAmbientCoordinates hS q j K s
  have hn : c ⁻¹' U ∈ 𝓝 (s.val,(0 : NewtonVariable → ℂ)) := by
    apply ((c.continuousOn _ hc).continuousAt (c.open_source.mem_nhds hc)).preimage_mem_nhds
    apply hU.mem_nhds
    rwa [hSection s hc]
  obtain ⟨r,hr,hrU⟩ := Metric.mem_nhds_iff.mp (inter_mem (c.open_source.mem_nhds hc) hn)
  obtain ⟨a,κ,ha,hκ,hG⟩ := relativeNewton_fibre_gradient_lower_bound K.equation hS hK s.property
  let R := min r a / 4
  have hR : 0 < R := div_pos (lt_min hr ha) (by norm_num)
  have hRr : R < r := by dsimp [R]; linarith [min_le_left r a]
  have hRa : 2 * R < a := by dsimp [R]; linarith [min_le_right r a]
  have hSource : closedBall (s.val,0) R ⊆ c.source := fun z hz =>
    (hrU (closedBall_subset_ball hRr hz)).1
  let P : CubicNewtonPatch q S s j :=
    ⟨c,K.equation,hK,R,hR,hSource,hc₂,hci₂,fun z hz => ⟨(hValue z hz).1,(hValue z hz).2.1⟩,
      fun z hz => (hValue z hz).2.2,hSection,?_⟩
  · refine ⟨P,?_⟩
    rintro _ ⟨z,hz,rfl⟩
    exact (hrU (ball_subset_ball hRr.le hz)).2
  · intro z hz hzN
    have hzS := (hValue z (hSource (ball_subset_closedBall hz))).1
    have hNorm := mem_ball_base_normal.mp hz
    have hI := hG z.1 z.2 hzS (by linarith [hNorm.1,hNorm.2]) hzN
    have hM := parameterSupport_scale_pos K.equation s.property hK hzN
    intro hzero
    change κ * monomialScale (parameterSupport K.equation) z.2 ≤
      ‖z.2‖ * ‖relativeNewtonFibreGradient K.equation z‖ at hI
    rw [hzero,norm_zero,mul_zero] at hI
    exact (not_lt_of_ge hI) (mul_pos hκ hM)

#print axioms exists_cubicNewtonPatch_subordinate

end
end MumfordUpstream.CubicAmbientTopology
