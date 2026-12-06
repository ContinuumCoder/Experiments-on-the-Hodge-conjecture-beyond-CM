import MumfordUpstream.RelativeNewtonPuncturedFlows
import MumfordUpstream.LocalODEUniqueness

/-! The punctured Newton flows extend across the marked section as one
jointly continuous family. -/

namespace MumfordUpstream.CubicAmbientTopology

open Filter Set Metric MvPolynomial Mumford.Cubic
open scoped NNReal Topology

noncomputable section
set_option maxHeartbeats 4400000

variable {ι : Type*} [Fintype ι]

private abbrev E (ι : Type*) := ℂ × (ι → ℂ)

/-- A genuine local horizontal motion of the marked relative
hypersurface chart, continuous jointly in time and the initial point. -/
theorem exists_relativeNewton_markedFlow
    (P : MvPolynomial ι (Polynomial ℂ)) {S : Set ℂ} (hS : IsOpen S)
    (h : ConvenientFixedNewtonFamily S P) {c : ℂ} (hc : c ∈ S) (θ : ℂ) :
    ∃ (r : ℝ≥0) (_ : 0 < r) (T : ℝ) (hT : 0 < T) (C : ℝ), 0 ≤ C ∧
      ∃ Φ : C(closedBall ((c,0) : E ι) r × Ioo (-T) T, E ι),
        (∀ x : closedBall ((c,0) : E ι) r, Φ (x,⟨0,by constructor <;> linarith⟩) = x.val) ∧
        ∀ (x : closedBall ((c,0) : E ι) r) (u : Ioo (-T) T), let z := Φ (x,u);
          z.1 = x.val.1 + (u.val : ℝ) • θ ∧ (z.2 = 0 ↔ x.val.2 = 0) ∧
          ‖z.2‖ ≤ ‖x.val.2‖ * Real.exp (C * |u.val|) ∧
          (x.val.2 ≠ 0 →
            parameterPolynomialEquation P z = parameterPolynomialEquation P x.val ∧
            z.1 ∈ S ∧ relativeNewtonFibreGradient P z ≠ 0 ∧
            HasDerivAt (fun t => if ht : t ∈ Ioo (-T) T then Φ (x,⟨t,ht⟩) else x.val)
              (θ,relativeNewtonHorizontalFibreVector P θ z) u.val) := by
  classical
  obtain ⟨r,hr,T,hT,C,hC,hF⟩ := exists_relativeNewton_puncturedFlows P hS h hc θ
  choose F hF₀ hFprop using hF
  let I := Ioo (-T) T
  let D := closedBall ((c,0) : E ι) (r : ℝ)
  let ι₀ (t : I) : Icc (-T) T := ⟨t.val,⟨t.property.1.le,t.property.2.le⟩⟩
  let F' (η : ℝ) (hη : 0 < η) (p : D × I) : E ι := F η hη (p.1,ι₀ p.2)
  have hFcont (η : ℝ) (hη : 0 < η) : Continuous (F' η hη) :=
    (F η hη).continuous.comp (continuous_fst.prodMk
      ((continuous_subtype_val.subtype_mk _ : Continuous ι₀).comp continuous_snd))
  have hTime₀ : 0 ∈ I := ⟨by linarith,hT⟩
  have hUniq (η η' : ℝ) (hη : 0 < η) (hη' : 0 < η') (x : D)
      (hx : η ≤ ‖x.val.2‖) (hx' : η' ≤ ‖x.val.2‖) (t : I) :
      F' η hη (x,t) = F' η' hη' (x,t) := by
    let g (a : ℝ) (ha : 0 < a) (t : ℝ) : E ι :=
      F a ha (x,projIcc (-T) T (by linarith) t)
    have hEval (a : ℝ) (ha : 0 < a) (t : ℝ) (ht : t ∈ I) : g a ha t = F' a ha (x,⟨t,ht⟩) := by
      dsimp only [g,F',ι₀]
      rw [projIcc_of_mem _ ⟨ht.1.le,ht.2.le⟩]
    let v (x : E ι) := (θ,relativeNewtonHorizontalFibreVector P θ x)
    have hD (a : ℝ) (ha : 0 < a) (hax : a ≤ ‖x.val.2‖) (t : ℝ) (ht : t ∈ I) :
        HasDerivAt (g a ha) (v (g a ha t)) t := by
      rw [hEval a ha t ht]
      exact (hFprop a ha x hax t ht).1
    have hSmo (t : ℝ) (ht : t ∈ I) : ContDiffAt ℝ 1 v (g η hη t) := by
      have hG : relativeNewtonFibreGradient P (g η hη t) ≠ 0 := by
        rw [hEval η hη t ht]
        exact (hFprop η hη x hx t ht).2.2.2.1
      exact contDiffAt_const.prodMk (relativeNewtonHorizontalFibreVector_contDiffAt P θ _ hG)
    have hEq₀ : g η hη 0 = g η' hη' 0 := by
      rw [hEval η hη 0 hTime₀,hEval η' hη' 0 hTime₀]
      exact (hF₀ η hη x).trans (hF₀ η' hη' x).symm
    have hh := autonomousSolutions_eqOn_of_local_smoothness v (g η hη) (g η' hη') hTime₀
      (hD η hη hx) (hD η' hη' hx') hSmo hEq₀ t.property
    rw [hEval η hη t.val t.property,hEval η' hη' t.val t.property] at hh
    exact hh
  let ψ (p : D × I) : E ι :=
    if hn : 0 < ‖p.1.val.2‖ then F' ‖p.1.val.2‖ hn p
    else (p.1.val.1 + p.2.val • θ,0)
  have hLaw (p : D × I) :
      (ψ p).1 = p.1.val.1 + p.2.val • θ ∧ ((ψ p).2 = 0 ↔ p.1.val.2 = 0) ∧
      ‖(ψ p).2‖ ≤ ‖p.1.val.2‖ * Real.exp (C * |p.2.val|) ∧
      (p.1.val.2 ≠ 0 → parameterPolynomialEquation P (ψ p) = parameterPolynomialEquation P p.1.val) := by
    by_cases hp : 0 < ‖p.1.val.2‖
    · rw [show ψ p = F' ‖p.1.val.2‖ hp p from dite_eq_left hp]
      obtain ⟨_,hBase,_,_,hNZ,hUpper,_,hEq⟩ := hFprop ‖p.1.val.2‖ hp p.1 le_rfl p.2.val p.2.property
      exact ⟨hBase,iff_of_false hNZ (norm_pos_iff.mp hp),hUpper,fun _ => hEq⟩
    · have hZ : p.1.val.2 = 0 := norm_eq_zero.mp (le_antisymm (le_of_not_gt hp) (norm_nonneg _))
      rw [show ψ p = (p.1.val.1 + p.2.val • θ,0) from dite_eq_right hp,hZ]
      simp
  have hCont : Continuous ψ := by
    apply continuous_iff_continuousAt.2
    intro p
    by_cases hn : p.1.val.2 = 0
    · have hX : Continuous (fun p : D × I => p.1.val.2) :=
        continuous_snd.comp (continuous_subtype_val.comp continuous_fst)
      have hFst : Continuous (fun p : D × I => (ψ p).1) := by
        have ht : Continuous (fun p : D × I => p.2.val) := continuous_subtype_val.comp continuous_snd
        have hx₁ : Continuous (fun p : D × I => p.1.val.1) :=
          continuous_fst.comp (continuous_subtype_val.comp continuous_fst)
        exact (hx₁.add (ht.smul continuous_const)).congr (fun q => (hLaw q).1.symm)
      have hY : ContinuousAt (fun q : D × I => (ψ q).2) p := by
        have hp : (ψ p).2 = 0 := (hLaw p).2.1.mpr hn
        change Tendsto (fun q : D × I => (ψ q).2) (𝓝 p) (𝓝 ((ψ p).2))
        rw [hp]
        apply tendsto_zero_iff_norm_tendsto_zero.2
        have hNX := (hX.continuousAt (x := p)).tendsto.norm.mul_const (Real.exp (C * T))
        rw [hn,norm_zero,zero_mul] at hNX
        refine squeeze_zero (fun _ => norm_nonneg _) (fun q => ?_) hNX
        have ht : |q.2.val| ≤ T := abs_le.mpr ⟨q.2.property.1.le,q.2.property.2.le⟩
        exact (hLaw q).2.2.1.trans (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht hC)) (norm_nonneg _))
      exact hFst.continuousAt.prodMk hY
    · let η := ‖p.1.val.2‖ / 2
      have hη : 0 < η := div_pos (norm_pos_iff.mpr hn) (by norm_num)
      have hη' : η < ‖p.1.val.2‖ := half_lt_self (norm_pos_iff.mpr hn)
      have hContNorm : Continuous (fun q : D × I => ‖q.1.val.2‖) :=
        (continuous_snd.comp (continuous_subtype_val.comp continuous_fst)).norm
      have hE : ∀ᶠ q : D × I in 𝓝 p, ψ q = F' η hη q := by
        filter_upwards [hContNorm.continuousAt.eventually (Ioi_mem_nhds hη')] with q hq
        have hq' : 0 < ‖q.1.val.2‖ := hη.trans hq
        rw [show ψ q = F' ‖q.1.val.2‖ hq' q from dite_eq_left hq']
        exact hUniq ‖q.1.val.2‖ η hq' hη q.1 le_rfl hq.le q.2
      exact (hFcont η hη).continuousAt.congr_of_eventuallyEq hE
  refine ⟨r,hr,T,hT,C,hC,⟨ψ,hCont⟩,?_,?_⟩
  · intro x
    by_cases hx : 0 < ‖x.val.2‖
    · exact (dite_eq_left hx).trans (hF₀ ‖x.val.2‖ hx x)
    · have hZ : x.val.2 = 0 := norm_eq_zero.mp (le_antisymm (le_of_not_gt hx) (norm_nonneg _))
      exact (dite_eq_right hx).trans (Prod.ext (by simp) hZ.symm)
  · intro x u
    obtain ⟨hb,hz,hNorm,hEq⟩ := hLaw (x,u)
    refine ⟨hb,hz,hNorm,fun hx => ⟨hEq hx,?_⟩⟩
    have hη := norm_pos_iff.mpr hx
    let γ (t : ℝ) := F ‖x.val.2‖ hη (x,projIcc (-T) T (by linarith) t)
    have he (t : ℝ) (ht : t ∈ I) : ψ (x,⟨t,ht⟩) = γ t := by
      rw [show ψ (x,⟨t,ht⟩) = F' ‖x.val.2‖ hη (x,⟨t,ht⟩) from dite_eq_left hη]
      dsimp only [γ,F',ι₀]
      rw [projIcc_of_mem _ ⟨ht.1.le,ht.2.le⟩]
    obtain ⟨hd,_,hB,hG,_,_,_,_⟩ := hFprop ‖x.val.2‖ hη x le_rfl u.val u.property
    have he' : ψ (x,u) = F ‖x.val.2‖ hη (x,ι₀ u) := dite_eq_left hη
    change (ψ (x,u)).1 ∈ S ∧ relativeNewtonFibreGradient P (ψ (x,u)) ≠ 0 ∧
      HasDerivAt (fun t => if ht : t ∈ I then ψ (x,⟨t,ht⟩) else x.val)
        (θ,relativeNewtonHorizontalFibreVector P θ (ψ (x,u))) u.val
    refine ⟨by rw [he']; exact hB,by rw [he']; exact hG,?_⟩
    have hN : (fun t => if ht : t ∈ I then ψ (x,⟨t,ht⟩) else x.val) =ᶠ[𝓝 u.val] γ := by
      filter_upwards [isOpen_Ioo.mem_nhds u.property] with t ht
      rw [dite_eq_left ht,he t ht]
    rw [he']
    exact hd.congr_of_eventuallyEq hN

#print axioms exists_relativeNewton_markedFlow

end
end MumfordUpstream.CubicAmbientTopology
