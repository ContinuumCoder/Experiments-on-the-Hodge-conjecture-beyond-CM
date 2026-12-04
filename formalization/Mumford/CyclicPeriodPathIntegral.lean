import Mumford.CyclicPeriodMovingRootDerivative
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-! Differentiating the period integral of an actual compact unbranched
path in the cyclic covering. -/

namespace Mumford.CyclicPeriodField

open Polynomial Mumford.Cubic Filter Topology Set Metric MeasureTheory

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

private theorem hasDerivAt_compactPathIntegral {δ : ℝ} (hδ : 0 < δ) (F F' : ℂ × ℝ → ℂ)
    (hF : ContinuousOn F (Metric.ball (0:ℂ) δ ×ˢ uIcc (0:ℝ) 1))
    (hF' : ContinuousOn F' (Metric.ball (0:ℂ) δ ×ˢ uIcc (0:ℝ) 1))
    (hDeriv : ∀ ε ∈ Metric.ball (0:ℂ) δ, ∀ t ∈ uIcc (0:ℝ) 1,
      HasDerivAt (fun e => F (e,t)) (F' (ε,t)) ε) :
    HasDerivAt (fun ε => ∫ t in (0:ℝ)..1, F (ε,t)) (∫ t in (0:ℝ)..1, F' (0,t)) 0 := by
  let I := uIcc (0:ℝ) 1
  let B := Metric.ball (0:ℂ) δ
  let C := Metric.closedBall (0:ℂ) (δ/2)
  have hHalf : 0 < δ/2 := half_pos hδ
  have hC : C ⊆ B := fun ε hε => Metric.mem_ball.mpr
    ((Metric.mem_closedBall.mp hε).trans_lt (by linarith))
  have hSmall : Metric.ball (0:ℂ) (δ/2) ⊆ C := Metric.ball_subset_closedBall
  have hInt (G : ℂ × ℝ → ℂ) (hG : ContinuousOn G (B ×ˢ I)) (ε : ℂ) (hε : ε ∈ B) :
      IntervalIntegrable (fun t => G (ε,t)) volume 0 1 := by
    have hComp : Continuous (fun t : ℝ => (ε,t)) := continuous_const.prodMk continuous_id
    exact (hG.comp hComp.continuousOn (fun t ht => ⟨hε,ht⟩)).intervalIntegrable
  have h0 : (0:ℂ) ∈ B := Metric.mem_ball_self hδ
  have hU : IsCompact ((fun q : ℂ × ℝ => ‖F' q‖) '' (C ×ˢ I)) :=
    ((isCompact_closedBall _ _).prod isCompact_uIcc).image_of_continuousOn
      ((hF'.mono (Set.prod_mono hC Subset.rfl)).norm)
  obtain ⟨M,hM⟩ := hU.bddAbove
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F' := fun ε t => F' (ε,t)) (bound := fun _ => M)
    (Metric.ball_mem_nhds (0:ℂ) hHalf) ?_ (hInt F hF 0 h0) ?_ ?_
    intervalIntegrable_const ?_).2
  · filter_upwards [Metric.ball_mem_nhds (0:ℂ) hδ] with ε hε
    exact (intervalIntegrable_iff.mp (hInt F hF ε hε)).aestronglyMeasurable
  · exact (intervalIntegrable_iff.mp (hInt F' hF' 0 h0)).aestronglyMeasurable
  · filter_upwards with t ht ε hε
    exact hM ⟨(ε,t),⟨hSmall hε,uIoc_subset_uIcc ht⟩,rfl⟩
  · filter_upwards with t ht ε hε
    exact hDeriv ε (hC (hSmall hε)) t (uIoc_subset_uIcc ht)

/-- Transport an actual curve path in the uniformly unbranched chart and
differentiate its integral of `dt/y` at the central configuration. -/
theorem exists_hasDerivAt_unbranched_period_path (b : CoverType) (p v : IncidenceIndex → ℂ)
    (T Y : ℝ → ℂ) (hT : ContinuousOn T (uIcc (0:ℝ) 1)) (hY : ContinuousOn Y (uIcc (0:ℝ) 1))
    (hDerivT : ContinuousOn (deriv T) (uIcc (0:ℝ) 1))
    (hAvoid : ∀ t ∈ uIcc (0:ℝ) 1, T t ∉ Set.range p)
    (hCurve : ∀ t ∈ uIcc (0:ℝ) 1, (Y t)^b.coverDegree = (coverBranchPolynomial b p).eval (T t)) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ u : ℂ × ℂ → ℂ,
      ContinuousOn u (Metric.ball (0:ℂ) δ ×ˢ (T '' uIcc (0:ℝ) 1)) ∧
      (∀ t ∈ uIcc (0:ℝ) 1, u (0,T t) = 1) ∧
      (∀ ε ∈ Metric.ball (0:ℂ) δ, ∀ t ∈ uIcc (0:ℝ) 1,
         (u (ε,T t) * Y t)^b.coverDegree =
           (coverBranchPolynomial b (fun i => p i+ε*v i)).eval (T t)) ∧
      HasDerivAt (fun ε => ∫ t in (0:ℝ)..1, deriv T t * (u (ε,T t)*Y t)⁻¹)
        (∫ t in (0:ℝ)..1, deriv T t *
          (((periodVelocityPolynomial b p v).eval (T t) / (markedDivisorPolynomial p).eval (T t)) / Y t)) 0 := by
  let I := uIcc (0:ℝ) 1
  let K := T '' I
  have hK : IsCompact K := isCompact_uIcc.image_of_continuousOn hT
  have hKavoid : ∀ z ∈ K, z ∉ Set.range p := by
    rintro z ⟨t,ht,rfl⟩
    exact hAvoid t ht
  obtain ⟨δ,hδ,u,hU,hOne,hRoot,hAnalytic⟩ := exists_compact_unbranched_root_transport b p v K hK hKavoid
  let B := Metric.ball (0:ℂ) δ
  let S := B ×ˢ I
  have hTK (t : ℝ) (ht : t ∈ I) : T t ∈ K := ⟨t,ht,rfl⟩
  have hLift (ε : ℂ) (hε : ε ∈ B) (t : ℝ) (ht : t ∈ I) :
      (u (ε,T t) * Y t)^b.coverDegree =
        (coverBranchPolynomial b (fun i => p i+ε*v i)).eval (T t) := by
    rw [mul_pow,hCurve t ht]
    exact (hRoot ε hε _ (hTK t ht)).2
  have hY₀ (t : ℝ) (ht : t ∈ I) : Y t ≠ 0 := by
    intro he
    have h := hCurve t ht
    rw [he,zero_pow b.coverDegree_ne_zero] at h
    exact unbranched_coverEvaluation_ne_zero b p _ (hAvoid t ht) h.symm
  have hLift₀ (ε : ℂ) (hε : ε ∈ B) (t : ℝ) (ht : t ∈ I) : u (ε,T t)*Y t ≠ 0 :=
    mul_ne_zero (hRoot ε hε _ (hTK t ht)).1 (hY₀ t ht)
  have hShifted (ε : ℂ) (hε : ε ∈ B) (t : ℝ) (ht : t ∈ I) :
      T t ∉ Set.range (fun i => p i+ε*v i) :=
    unbranched_at_parameter b p v ε _ _ (hLift₀ ε hε t ht) (hLift ε hε t ht)
  let Z (q : ℂ × ℝ) := u (q.1,T q.2)*Y q.2
  let V (q : ℂ × ℝ) := ∑ i : IncidenceIndex, periodWeight b i*v i / (T q.2-(p i+q.1*v i))
  let F (q : ℂ × ℝ) := deriv T q.2 * (Z q)⁻¹
  let F' (q : ℂ × ℝ) := deriv T q.2 * (V q / Z q)
  have hTc : ContinuousOn (fun q : ℂ × ℝ => T q.2) S := hT.comp continuous_snd.continuousOn (fun q hq => hq.2)
  have hZ : ContinuousOn Z S := by
    have hu' : ContinuousOn (fun q : ℂ × ℝ => u (q.1,T q.2)) S :=
      hU.comp (continuous_fst.continuousOn.prodMk hTc) (fun q hq => ⟨hq.1,hTK q.2 hq.2⟩)
    exact hu'.mul (hY.comp continuous_snd.continuousOn (fun q hq => hq.2))
  have hZ₀ (q : ℂ × ℝ) (hq : q ∈ S) : Z q ≠ 0 := hLift₀ q.1 hq.1 q.2 hq.2
  have hV : ContinuousOn V S := by
    change ContinuousOn (fun q : ℂ × ℝ => ∑ i : IncidenceIndex,
      periodWeight b i*v i / (T q.2-(p i+q.1*v i))) S
    apply continuousOn_finsetSum Finset.univ
    intro i _
    have hi : Continuous (fun q : ℂ × ℝ => p i+q.1*v i) := by fun_prop
    exact continuousOn_const.div (hTc.sub hi.continuousOn) (fun q hq =>
      sub_ne_zero.mpr (fun h => hShifted q.1 hq.1 q.2 hq.2 ⟨i,h.symm⟩))
  have hDT : ContinuousOn (fun q : ℂ × ℝ => deriv T q.2) S :=
    hDerivT.comp continuous_snd.continuousOn (fun q hq => hq.2)
  have hF : ContinuousOn F S := hDT.mul (hZ.inv₀ hZ₀)
  have hF' : ContinuousOn F' S := hDT.mul (hV.div hZ hZ₀)
  have hd (ε : ℂ) (hε : ε ∈ B) (t : ℝ) (ht : t ∈ I) :
      HasDerivAt (fun e => F (e,t)) (F' (ε,t)) ε := by
    let f (e : ℂ) := Z (e,t)
    have hf : AnalyticAt ℂ f ε := by
      change AnalyticAt ℂ (fun e : ℂ => u (e,T t)*Y t) ε
      exact (hAnalytic ε hε _ (hTK t ht)).mul (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => Y t) ε)
    exact (hasDerivAt_reciprocalCoveringCoordinate b p v δ ε (T t) hε f hf
      (hLift₀ ε hε t ht) (fun e he => hLift e he t ht)).const_mul (deriv T t)
  refine ⟨δ,hδ,u,hU,(fun t ht => (hOne _ (hTK t ht)).1),hLift,?_⟩
  have hD := hasDerivAt_compactPathIntegral hδ F F' hF hF' hd
  have hI : (∫ t in (0:ℝ)..1, F' (0,t)) = ∫ t in (0:ℝ)..1, deriv T t *
      (((periodVelocityPolynomial b p v).eval (T t) / (markedDivisorPolynomial p).eval (T t)) / Y t) := by
    apply intervalIntegral.integral_congr
    intro t ht
    dsimp only [F',V,Z]
    simp only [zero_mul,add_zero,(hOne _ (hTK t ht)).1,one_mul,
      periodVelocityPolynomial_eval_divisor b p v (T t) (hAvoid t ht)]
  rw [hI] at hD
  exact hD

#print axioms exists_hasDerivAt_unbranched_period_path

end

end Mumford.CyclicPeriodField
