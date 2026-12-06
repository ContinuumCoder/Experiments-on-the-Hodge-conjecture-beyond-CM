import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! A vanishing coordinate stays zero when its derivative is locally
bounded by its distance to zero. -/

namespace MumfordUpstream.RelativeBoundaryCoordinates

open Filter Set Metric
open scoped Topology

noncomputable section

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem eventually_linearLevel_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (d : E →L[ℝ] F) (j : F →L[ℝ] E) (hj : ∀ u, d (j u) = u)
    {v : E → E} {x : E} (hx : d x = 0) {U : Set E} (hU : U ∈ 𝓝 x)
    {L : NNReal} (hLip : LipschitzOnWith L v U)
    (hTan : ∀ z ∈ U, d z = 0 → d (v z) = 0) :
    ∀ᶠ z in 𝓝 x, ‖d (v z)‖ ≤ (‖d‖ * (L : ℝ) * ‖j‖) * ‖d z‖ := by
  let p := ContinuousLinearMap.id ℝ E - j.comp d
  have hpx : p x = x := by simp [p,hx]
  have hP : ∀ᶠ z in 𝓝 x, p z ∈ U := p.continuous.continuousAt.eventually (hpx.symm ▸ hU)
  filter_upwards [hU,hP] with z hz hp
  have hdp : d (p z) = 0 := by simp [p,hj]
  have hEq : d (v z) = d (v z - v (p z)) := by rw [map_sub,hTan _ hp hdp,sub_zero]
  have hDist : ‖v z - v (p z)‖ ≤ (L : ℝ) * ‖j (d z)‖ := by
    have h := hLip.dist_le_mul z hz (p z) hp
    simpa only [dist_eq_norm,p,ContinuousLinearMap.sub_apply,ContinuousLinearMap.id_apply,
      ContinuousLinearMap.comp_apply,sub_sub_cancel] using h
  rw [hEq]
  calc
    ‖d (v z - v (p z))‖ ≤ ‖d‖ * ‖v z - v (p z)‖ := d.le_opNorm _
    _ ≤ ‖d‖ * ((L : ℝ) * ‖j (d z)‖) := mul_le_mul_of_nonneg_left hDist (norm_nonneg _)
    _ ≤ ‖d‖ * ((L : ℝ) * (‖j‖ * ‖d z‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (j.le_opNorm _) L.property) (norm_nonneg _)
    _ = (‖d‖ * (L : ℝ) * ‖j‖) * ‖d z‖ := by ring

theorem eventually_zero_of_norm_deriv_le {u u' : ℝ → F} {t₀ K : ℝ}
    (h₀ : u t₀ = 0) (hD : ∀ᶠ t in 𝓝 t₀, HasDerivAt u (u' t) t)
    (hK : ∀ᶠ t in 𝓝 t₀, ‖u' t‖ ≤ K * ‖u t‖) :
    ∀ᶠ t in 𝓝 t₀, u t = 0 := by
  obtain ⟨ε,hε,hU⟩ := Metric.mem_nhds_iff.mp (hD.and hK)
  have hSide {t e : ℝ} (hE : ‖e‖ = 1) (ht : t ∈ Ioo 0 ε) : u (t₀ + e * t) = 0 := by
    let v (s : ℝ) := u (t₀ + e * s)
    let v' (s : ℝ) := e • u' (t₀ + e * s)
    have hT (s : ℝ) (hs : s ∈ Icc 0 t) : t₀ + e * s ∈ ball t₀ ε := by
      rw [mem_ball, Real.dist_eq, add_sub_cancel_left, abs_mul, ← Real.norm_eq_abs, hE,
        one_mul, abs_of_nonneg hs.1]
      exact hs.2.trans_lt ht.2
    have hV (s : ℝ) (hs : s ∈ Icc 0 t) : HasDerivAt v (v' s) s := by
      have hv := ((hasDerivAt_id s).const_mul e).const_add t₀
      rw [mul_one] at hv
      exact (hU (hT s hs)).1.scomp s hv
    have hV' (s : ℝ) (hs : s ∈ Ico 0 t) : ‖v' s‖ ≤ K * ‖v s‖ := by
      change ‖e • u' (t₀ + e * s)‖ ≤ K * ‖u (t₀ + e * s)‖
      rw [norm_smul,hE,one_mul]
      exact (hU (hT s ⟨hs.1,hs.2.le⟩)).2
    have hV₀ : v 0 = 0 := by simpa [v] using h₀
    exact eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
      (fun s hs => (hV s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hV s ⟨hs.1, hs.2.le⟩).hasDerivWithinAt) hV₀ hV' t ⟨ht.1.le,le_rfl⟩
  filter_upwards [Metric.ball_mem_nhds t₀ hε] with t ht
  rw [mem_ball,Real.dist_eq] at ht
  rcases lt_trichotomy t t₀ with h | rfl | h
  · have hu := hSide (e := -1) (t := t₀ - t) (by norm_num) (by
      refine ⟨by linarith,?_⟩
      rwa [abs_of_neg (sub_neg.mpr h), neg_sub] at ht)
    simp only [neg_mul,one_mul] at hu
    have he : t₀ + -(t₀ - t) = t := by ring
    rwa [he] at hu
  · exact h₀
  · have hu := hSide (e := 1) (t := t - t₀) (by norm_num) (by
      refine ⟨by linarith,?_⟩
      rwa [abs_of_pos (sub_pos.mpr h)] at ht)
    rwa [one_mul,add_sub_cancel] at hu

theorem invariantClosedSet_mem_iff
    {M : Type*} [TopologicalSpace M] {Y : Set M} (hY : IsClosed Y)
    {γ : ℝ → M} {a b : ℝ} (hγ : ContinuousOn γ (Ioo a b))
    (hNear : ∀ t ∈ Ioo a b, γ t ∈ Y → ∀ᶠ u in 𝓝 t, γ u ∈ Y)
    {t₀ t : ℝ} (h₀ : t₀ ∈ Ioo a b) (ht : t ∈ Ioo a b) :
    γ t ∈ Y ↔ γ t₀ ∈ Y := by
  let S := Ioo a b
  let K : Set S := {u | γ u.val ∈ Y}
  have hC : Continuous (fun z : S => γ z.val) := continuousOn_iff_continuous_restrict.mp hγ
  have hClosed : IsClosed K := hY.preimage hC
  have hOpen : IsOpen K := by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    exact (continuous_subtype_val.tendsto z).eventually (hNear z.val z.property hz)
  let : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp (convex_Ioo a b).isPreconnected
  have hall (v : S) (hv : v ∈ K) : K = univ :=
    (show IsClopen K from ⟨hClosed,hOpen⟩).eq_univ ⟨v,hv⟩
  constructor
  · intro h
    have hm : (⟨t₀,h₀⟩ : S) ∈ K := (hall ⟨t,ht⟩ h).symm ▸ mem_univ _
    exact hm
  · intro h
    have hm : (⟨t,ht⟩ : S) ∈ K := (hall ⟨t₀,h₀⟩ h).symm ▸ mem_univ _
    exact hm

#print axioms eventually_zero_of_norm_deriv_le
#print axioms eventually_linearLevel_norm_le
#print axioms invariantClosedSet_mem_iff

end
end MumfordUpstream.RelativeBoundaryCoordinates
