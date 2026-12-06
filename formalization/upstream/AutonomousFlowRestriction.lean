import MumfordUpstream.AutonomousLocalFlow

/-! Shrink a local Picard family so its trajectories stay inside a
prescribed open set for a common time interval. -/

namespace Mumford.Cubic

open Function Set Filter Metric
open scoped Topology NNReal

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem autonomousLocalFlow_continuous_restricted (v : E → E) {x₀ : E}
    (hv : ContDiffAt ℝ 1 v x₀) {U : Set E} (hU : IsOpen U) (hx : x₀ ∈ U) :
    ∃ (V : Set E) (_ : IsOpen V) (_ : x₀ ∈ V) (T : ℝ) (_ : 0 < T)
      (Φ : V → ℝ → E),
      Continuous (fun p : V × ℝ => Φ p.1 p.2) ∧
      (∀ x : V, Φ x 0 = x.val) ∧
      ∀ (x : V) (t : ℝ), t ∈ Ioo (-T) T → Φ x t ∈ U ∧
        HasDerivAt (Φ x) (v (Φ x t)) t := by
  obtain ⟨a,ha,r,hr,F,hF₀,hD⟩ := autonomousLocalFlow_continuous v x₀ hv
  have ha' : -a ≤ a := by linarith
  let x : closedBall x₀ r := ⟨x₀,mem_closedBall_self r.property⟩
  let Q (p : closedBall x₀ r × ℝ) := F (p.1,projIcc (-a) a ha' p.2)
  have hQ : Continuous Q :=
    F.continuous.comp (continuous_fst.prodMk (continuous_projIcc.comp continuous_snd))
  have hZ : (0 : ℝ) ∈ Icc (-a) a := ⟨by linarith,ha.le⟩
  have hQ₀ : Q (x,0) = x₀ := by
    dsimp only [Q]
    rw [projIcc_of_mem ha' hZ,hF₀]
  have hNH : Q ⁻¹' U ∈ 𝓝 (x,(0 : ℝ)) :=
    hQ.continuousAt.preimage_mem_nhds (hU.mem_nhds (hQ₀.symm ▸ hx))
  obtain ⟨d,hd,hd'⟩ := Metric.mem_nhds_iff.mp hNH
  let V := ball x₀ (min d (r : ℝ))
  let T := min d a
  have hT : 0 < T := lt_min hd ha
  let ι (y : V) : closedBall x₀ r := ⟨y.val,
    ((mem_ball.mp y.property).trans_le (min_le_right _ _)).le⟩
  have hι : Continuous ι := continuous_subtype_val.subtype_mk _
  let Φ (y : V) (t : ℝ) := Q (ι y,t)
  refine ⟨V,isOpen_ball,mem_ball_self (lt_min hd hr),T,hT,Φ,
    hQ.comp ((hι.comp continuous_fst).prodMk continuous_snd),?_,?_⟩
  · intro y
    dsimp only [Φ,Q]
    rw [projIcc_of_mem ha' hZ,hF₀]
  · intro y t ht
    have hdt₁ : -d < t := (neg_le_neg (min_le_left d a)).trans_lt ht.1
    have hdt₂ : t < d := ht.2.trans_le (min_le_left d a)
    have ha₁ : -a < t := (neg_le_neg (min_le_right d a)).trans_lt ht.1
    have ha₂ : t < a := ht.2.trans_le (min_le_right d a)
    refine ⟨hd' ?_,?_⟩
    · rw [mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,sub_zero,abs_lt]
      exact ⟨(mem_ball.mp y.property).trans_le (min_le_left _ _),hdt₁,hdt₂⟩
    · have hh := hD (ι y) t ⟨ha₁,ha₂⟩
      change HasDerivAt (Φ y) (v (F (ι y,⟨t,_⟩))) t at hh
      have he : Φ y t = F (ι y,⟨t,⟨ha₁.le,ha₂.le⟩⟩) := by
        dsimp only [Φ,Q]
        rw [projIcc_of_mem ha' ⟨ha₁.le,ha₂.le⟩]
      rwa [he]

#print axioms autonomousLocalFlow_continuous_restricted

end
end Mumford.Cubic
