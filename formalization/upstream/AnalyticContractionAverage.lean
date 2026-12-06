import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! A holomorphic germ can be averaged along a continuous family of
linear contractions fixing its center. The formal construction integrates
the homogeneous coefficients separately, following the radial series
argument in OAI.Analysis.DifferentialForms.HolomorphicPoincare. -/

namespace MumfordUpstream.LogarithmicMeridian

open Filter MeasureTheory Set
open scoped Interval Topology

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

private theorem integrand_continuous (L : ℝ → E →L[ℂ] E) (hL : Continuous L)
    {k : ℕ} (p : ContinuousMultilinearMap ℂ (fun _ : Fin k => E) F) :
    Continuous (fun t => p.compContinuousLinearMap (fun _ => L t)) :=
  (p.compContinuousLinearMapLRight.cont.comp
    (continuous_pi (fun _ => hL)))

/-- Integrating continuous linear contractions preserves the local
holomorphic power series and does not decrease its convergence radius. -/
theorem analyticAt_contractionAverage (L : ℝ → E →L[ℂ] E) (hL : Continuous L)
    (hL₁ : ∀ t ∈ Icc (0 : ℝ) 1, ‖L t‖ ≤ 1)
    (f : E → F) (hf : AnalyticAt ℂ f 0) :
    AnalyticAt ℂ (fun z => ∫ t in (0 : ℝ)..1, f (L t z)) 0 := by
  obtain ⟨p,R,hp⟩ := hf
  let q : FormalMultilinearSeries ℂ E F := fun k =>
    ∫ t in (0 : ℝ)..1, (p k).compContinuousLinearMap (fun _ => L t)
  have hq (k : ℕ) : ‖q k‖ ≤ ‖p k‖ := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun t => (p k).compContinuousLinearMap (fun _ => L t)) (C := ‖p k‖)
      (a := (0 : ℝ)) (b := 1) (by
        intro t ht
        have ht' : t ∈ Icc (0 : ℝ) 1 := by
          rw [uIoc_of_le zero_le_one] at ht
          exact Ioc_subset_Icc_self ht
        exact (ContinuousMultilinearMap.norm_compContinuousLinearMap_le (p k) (fun _ => L t)).trans
          (by rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
              exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (hL₁ t ht'))))
    simpa only [q,sub_zero,abs_one,mul_one,one_mul] using h
  have hqr : p.radius ≤ q.radius := by
    refine ENNReal.le_of_forall_pos_nnreal_lt fun r _ hr => ?_
    apply FormalMultilinearSeries.le_radius_of_summable_norm
    exact (p.summable_norm_mul_pow hr).of_nonneg_of_le
      (fun n => by positivity)
      (fun n => mul_le_mul_of_nonneg_right (hq n) (by positivity))
  refine ⟨q,R,⟨hp.r_le.trans hqr,hp.r_pos,?_⟩⟩
  intro z hz
  have htz (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : L t z ∈ Metric.eball 0 R := by
    rw [mem_eball_zero_iff] at hz ⊢
    have hnorm : ‖L t z‖ ≤ ‖z‖ :=
      ((L t).le_opNorm z).trans (mul_le_of_le_one_left (norm_nonneg _) (hL₁ t ht))
    exact (enorm_le_iff_norm_le.mpr hnorm).trans_lt hz
  let a (k : ℕ) (t : ℝ) := p k (fun _ => L t z)
  let bound (k : ℕ) (_ : ℝ) := ‖p k‖ * ‖z‖ ^ k
  have hB (t : ℝ) (ht : t ∈ uIoc (0 : ℝ) 1) : t ∈ Icc (0 : ℝ) 1 := by
    rw [uIoc_of_le zero_le_one] at ht
    exact Ioc_subset_Icc_self ht
  have hInt : HasSum (fun k => ∫ t in (0 : ℝ)..1, a k t)
      (∫ t in (0 : ℝ)..1, f (L t z)) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence bound (fun k => ?_)
      (fun k => ?_) ?_ ?_ ?_
    · exact ((p k).cont.comp (continuous_pi fun _ => hL.clm_apply continuous_const)).aestronglyMeasurable
    · filter_upwards [] with t ht
      have hz₁ : ‖L t z‖ ≤ ‖z‖ :=
        ((L t).le_opNorm z).trans (mul_le_of_le_one_left (norm_nonneg _) (hL₁ t (hB t ht)))
      exact ((p k).le_opNorm (fun _ => L t z)).trans (by
        rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz₁ _) (norm_nonneg _))
    · filter_upwards [] with t _
      have hz' : (‖z‖₊ : ENNReal) < p.radius := by
        have hpz : z ∈ Metric.eball (0 : E) p.radius := Metric.eball_subset_eball hp.r_le hz
        simpa only [mem_eball_zero_iff,enorm_eq_nnnorm] using hpz
      exact p.summable_norm_mul_pow hz'
    · simp [bound]
    · filter_upwards [] with t ht
      simpa only [zero_add] using hp.hasSum (htz t (hB t ht))
  have hEval (k : ℕ) : q k (fun _ => z) = ∫ t in (0 : ℝ)..1, a k t := by
    let v := ContinuousMultilinearMap.apply ℂ (fun _ : Fin k => E) F (fun _ => z)
    have hL' := integrand_continuous L hL (p k)
    exact (v.intervalIntegral_comp_comm (hL'.intervalIntegrable (μ := volume) 0 1)).symm
  have h := HasSum.congr_fun hInt hEval
  simpa only [zero_add] using h

#print axioms analyticAt_contractionAverage

end
end MumfordUpstream.LogarithmicMeridian
