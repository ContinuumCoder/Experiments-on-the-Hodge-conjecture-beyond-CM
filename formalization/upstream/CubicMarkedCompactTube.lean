import MumfordUpstream.CubicNewtonPatch
import MumfordUpstream.CubicCompactParameterDisk

/-! Choose disjoint marked neighborhoods and a common compact
parameter disk around a certified fibre. -/

namespace MumfordUpstream.CubicAmbientTopology

open Function Set Metric
open Mumford.Cubic Mumford.CubicPlaneConfiguration
open MumfordUpstream.MarkedWhitneyHypersurfaceFamily MumfordUpstream.CubicAmbientSeparation

noncomputable section

/-- Two disjoint Newton patches over a single parameter disk. -/
structure CubicMarkedCompactTube (q : CubicBranchParameter) (S : Set ℂ) (s : S) where
  patch (j : Fin 2) : CubicNewtonPatch q S s j
  disjoint_outer : Pairwise (Disjoint on fun j => (patch j).outer)
  radius : ℝ
  radius_pos : 0 < radius
  disk_base : closedBall s.val radius ⊆ S
  disk_fit (j : Fin 2) : radius ≤ (patch j).radius / 2
  section_injective (t : S) : Injective (sectionPoint q t)

variable {q : CubicBranchParameter} {S : Set ℂ} {s : S}

/-- The compact disk around one fibre fits in both inner marked neighborhoods
along their respective traces. -/
theorem CubicMarkedCompactTube.trace_subset_inner (D : CubicMarkedCompactTube q S s) (j : Fin 2) :
    cubicMarkedTraceDisk q s D.radius j ⊆ (D.patch j).inner := by
  rintro _ ⟨t,ht,rfl⟩
  have h : ‖t.val-s.val‖ ≤ D.radius := by
    rw [← dist_eq_norm]
    exact ht
  exact (D.patch j).section_mem_inner t (h.trans (D.disk_fit j))

theorem CubicMarkedCompactTube.regular_outside_inner (D : CubicMarkedCompactTube q S s)
    (z : cubicWitnessAmbientSet q S) (hb : z.val.1 ∈ closedBall s.val D.radius)
    (hz : z.val ∉ ⋃ j, (D.patch j).inner) : cubicWitnessMark q z = none := by
  apply (cubicWitnessMark_eq_none_iff_outside_traces q s D.radius z hb).mpr
  intro hz'
  obtain ⟨j,hj⟩ := mem_iUnion.mp hz'
  exact hz (mem_iUnion_of_mem j (D.trace_subset_inner j hj))

theorem CubicMarkedCompactTube.mark_at_chart (D : CubicMarkedCompactTube q S s) (j : Fin 2)
    (z : ℂ × (NewtonVariable → ℂ)) (hz : z ∈ ball (s.val,0) (D.patch j).radius)
    (hb : z.1 ∈ closedBall s.val D.radius)
    (hy : (D.patch j).chart z ∈ cubicWitnessAmbientSet q S) :
    cubicWitnessMark q ⟨(D.patch j).chart z,hy⟩ = if z.2 = 0 then some j else none := by
  let P := D.patch j
  let y : cubicWitnessAmbientSet q S := ⟨P.chart z,hy⟩
  have hzS := P.closedBall_source (ball_subset_closedBall hz)
  have hBase := (P.chart_base z hzS).2
  have hT : cubicWitnessAmbientBase y = (⟨z.1,D.disk_base hb⟩ : S) := Subtype.ext hBase
  let t : S := ⟨z.1,D.disk_base hb⟩
  have hbN : ‖t.val-s.val‖ ≤ D.radius := by
    rw [← dist_eq_norm]
    exact hb
  have h0 : (t.val,(0 : NewtonVariable → ℂ)) ∈ P.chart.source := by
    apply P.closedBall_source
    simp only [mem_closedBall,dist_eq_norm,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_zero,
      norm_zero,max_le_iff]
    exact ⟨hbN.trans ((D.disk_fit j).trans (by linarith [P.radius_pos])),
      P.radius_pos.le⟩
  by_cases hn : z.2 = 0
  · rw [ite_eq_left hn]
    apply (cubicWitnessMark_eq_some y j (D.section_injective _)).mpr
    rw [hT]
    have hZ : (t.val,(0 : NewtonVariable → ℂ)) = z := Prod.ext rfl hn.symm
    exact (congrArg Prod.snd (P.chart_section t h0)).symm.trans (congrArg (fun z => (P.chart z).2) hZ)
  · rw [ite_eq_right hn]
    apply (cubicWitnessMark_eq_none y).mpr
    rintro ⟨k,hk⟩
    have hE : P.chart z = (t.val,sectionPoint q t k) := by
      apply Prod.ext hBase
      simpa only [hT] using hk.symm
    by_cases he : j = k
    · subst k
      have hc := P.chart_section t h0
      have h' : P.chart z = P.chart (t.val,0) := hE.trans hc.symm
      exact hn (congrArg Prod.snd (P.chart.injOn hzS h0 h'))
    · have h₁ : P.chart z ∈ P.outer := ⟨z,hz,rfl⟩
      have h₂ : P.chart z ∈ (D.patch k).outer := by
        rw [hE]
        exact (D.patch k).inner_subset_outer ((D.patch k).section_mem_inner t
          (hbN.trans (D.disk_fit k)))
      exact Set.disjoint_left.mp (D.disjoint_outer he) h₁ h₂

set_option maxHeartbeats 3900000 in
theorem exists_cubicMarkedCompactTube {S : Set ℂ} (hS : IsOpen S) (q : CubicBranchParameter) (s : S)
    (e : EyralOkaIsolatedNewtonWhitneyB)
    (hGood : ∀ t ∈ S, Function.Injective (branchLineFromWitness q t).points ∧
      (branchLineFromWitness q t).toPlaneParameter ∈ certifiedCubicPlaneParameters) :
    Nonempty (CubicMarkedCompactTube q S s) := by
  letI := compactAmbient_t2Space
  have hNe (t : S) : sectionPoint q t 0 ≠ sectionPoint q t 1 :=
    movingSectionAmbientPoints_ne (branchLineFromWitness q t.val).toPlaneParameter
  have hInj (t : S) : Injective (sectionPoint q t) := by
    intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · exact (hNe t hab).elim
    · exact (hNe t hab.symm).elim
    · rfl
  have hSep : (s.val,sectionPoint q s 0) ≠ (s.val,sectionPoint q s 1) :=
    fun h => hNe s (congrArg Prod.snd h)
  obtain ⟨U,V,hU,hV,hu,hv,huv⟩ := t2_separation hSep
  let O (j : Fin 2) := if j = 0 then U else V
  have hO (j : Fin 2) : IsOpen (O j) := by
    fin_cases j
    · simpa [O] using hU
    · simpa [O] using hV
  have hOm (j : Fin 2) : (s.val,sectionPoint q s j) ∈ O j := by
    fin_cases j
    · simpa [O] using hu
    · simpa [O] using hv
  have hOdis : Pairwise (Disjoint on O) := by
    intro j k h
    fin_cases j <;> fin_cases k
    · exact (h rfl).elim
    · simpa [Function.onFun,O] using huv
    · simpa [Function.onFun,O] using huv.symm
    · exact (h rfl).elim
  have hP (j : Fin 2) : ∃ P : CubicNewtonPatch q S s j, P.outer ⊆ O j := by
    obtain ⟨K,_,hK⟩ := branchLine_has_relativeCubicNewtonChart_withCertificate e hS q hGood j
    exact exists_cubicNewtonPatch_subordinate hS q j s K hK (hO j) (hOm j)
  choose P hP' using hP
  obtain ⟨a,ha,haS⟩ := Metric.mem_nhds_iff.mp (hS.mem_nhds s.property)
  let r := min (a / 2) (min ((P 0).radius / 2) ((P 1).radius / 2))
  have hr : 0 < r := lt_min (by positivity)
    (lt_min (div_pos (P 0).radius_pos (by norm_num)) (div_pos (P 1).radius_pos (by norm_num)))
  have hra : r < a := by
    dsimp [r]
    linarith [min_le_left (a / 2) (min ((P 0).radius / 2) ((P 1).radius / 2))]
  refine ⟨⟨P,fun j k h => (hOdis h).mono (hP' j) (hP' k),r,hr,
    (closedBall_subset_ball hra).trans haS,?_,hInj⟩⟩
  intro j
  have h := min_le_right (a / 2) (min ((P 0).radius / 2) ((P 1).radius / 2))
  fin_cases j
  · exact h.trans (min_le_left _ _)
  · exact h.trans (min_le_right _ _)

#print axioms CubicMarkedCompactTube.mark_at_chart
#print axioms exists_cubicMarkedCompactTube

end
end MumfordUpstream.CubicAmbientTopology
