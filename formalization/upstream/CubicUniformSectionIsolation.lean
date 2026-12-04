import Mumford.CubicActualConvergentCorrection
import Mumford.CubicQuadraticPreimages
import MumfordUpstream.CubicNativeMovingIsolation

/-! Noncoalescence of singular points in the original moving charts. -/

namespace MumfordUpstream.CubicAnalyticJets

open Filter MvPolynomial Matrix
open Mumford.Cubic Mumford.CubicPlaneConfiguration Mumford.CubicDivisorTransition
open scoped Topology

noncomputable section

set_option maxHeartbeats 1900000
set_option maxRecDepth 4096

variable (P : Option ℕ → PlaneRows ℂ) (lambdaValue : Option ℕ → ℂ)
  (h₀ : ∀ j, (P j).entries 0 2 ≠ 0) (h₁ : ∀ j, (P j).entries 1 2 ≠ 0)
  (hA : ∀ j, (coefficients (P j) (lambdaValue j)).a5Base ≠ 0)
  (hdet : ∀ j, sectionChartEvaluation (P j) (lambdaValue j) (h₀ j) (h₁ j) (hA j) sectionFrameDeterminant ≠ 0)

private theorem actualFrame_symm_tendsto_zero
    (hP : ∀ i j, Tendsto (fun n => (P (some n)).entries i j) atTop (𝓝 ((P none).entries i j)))
    (hlambda : Tendsto (fun n => lambdaValue (some n)) atTop (𝓝 (lambdaValue none)))
    (k : Fin 2) (x : ℕ → Coordinates 5) (hx : Tendsto x atTop (𝓝 0)) :
    Tendsto (fun n => (movingFrameEquiv (P (some n)) (lambdaValue (some n))
      (h₀ (some n)) (h₁ (some n)) (hA (some n)) (hdet (some n)) k).symm (x n)) atTop (𝓝 0) := by
  apply tendsto_pi_nhds.mpr
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa only [movingFrameEquiv_symm_last] using tendsto_pi_nhds.mp hx (Fin.last 4)
  · simp only [movingFrameEquiv_symm_castSucc, Matrix.mulVec, dotProduct, Matrix.map_apply]
    have h (l : Fin 4) := framedConfigurationPoint_tendsto P lambdaValue h₀ h₁ hA hdet hP hlambda (chartFrame k j l)
    simpa only [Pi.zero_apply,mul_zero,Finset.sum_const_zero] using
      tendsto_finsetSum (Finset.univ : Finset (Fin 4)) (fun l _ => (h l).mul ((tendsto_pi_nhds.mp hx) l.castSucc))

/-- A sequence of nonzero critical points in either actual finite chart
cannot approach its prescribed section along convergent configurations
whose limit remains on the certified open. The variables here precede
both changes of coordinates. -/
theorem unframed_moving_sections_no_coalescence
    (hP : ∀ i j, Tendsto (fun n => (P (some n)).entries i j) atTop (𝓝 ((P none).entries i j)))
    (hlambda : Tendsto (fun n => lambdaValue (some n)) atTop (𝓝 (lambdaValue none)))
    (hOpen : ∀ j, NewtonFaceFamily.fieldPoint (framedConfigurationPoint (P j) (lambdaValue j)
      (h₀ j) (h₁ j) (hA j) (hdet j)) ∈ configurationNewtonFaces.principalOpen)
    (k : Fin 2) (x : ℕ → Coordinates 5) (hx : Tendsto x atTop (𝓝 0))
    (hcrit : ∀ᶠ n in atTop, x n ≠ 0 ∧ ∀ i,
      eval (x n) (pderiv i (unframedMovingEquation (P (some n)) (lambdaValue (some n)) k)) = 0) : False := by
  obtain ⟨D,-,hD,hNo⟩ := actual_convergent_frames_no_coalescence P lambdaValue h₀ h₁ hA hdet hP hlambda hOpen k
  let L (n : ℕ) := movingFrameEquiv (P (some n)) (lambdaValue (some n))
    (h₀ (some n)) (h₁ (some n)) (hA (some n)) (hdet (some n)) k
  let y (n : ℕ) := (L n).symm (x n)
  have hy : Tendsto y atTop (𝓝 0) := actualFrame_symm_tendsto_zero P lambdaValue h₀ h₁ hA hdet hP hlambda k x hx
  obtain ⟨w,hw,hInv⟩ := convergent_corrections_have_preimages D hD (fun n i => y n i.castSucc)
    (tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mp hy i.castSucc)
  let z (n : ℕ) : Coordinates 5 := Fin.snoc (w n) (y n (Fin.last 4))
  have hz : Tendsto z atTop (𝓝 0) := by
    apply tendsto_pi_nhds.mpr
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [z, Fin.snoc_last] using (tendsto_pi_nhds.mp hy) (Fin.last 4)
    · simpa only [z, Fin.snoc_castSucc, Pi.zero_apply] using (tendsto_pi_nhds.mp hw) j
  let u (n : ℕ) : NewtonVariable → ℂ := z n ∘ newtonAnalyticIndex
  have hu : Tendsto u atTop (𝓝 0) := tendsto_pi_nhds.mpr fun i => (tendsto_pi_nhds.mp hz) (newtonAnalyticIndex i)
  apply hNo u hu
  filter_upwards [hInv,hcrit] with n hn hraw
  let D' : Fin 4 → BranchPolynomial ℂ := fun i => (D i).map (convergentComplexEval (some n))
  let Q := actualFramedBranchEquation (P (some n)) (lambdaValue (some n))
    (h₀ (some n)) (h₁ (some n)) (hA (some n)) (hdet (some n)) k
  let f : MvPolynomial (Fin 5) ℂ := X (Fin.last 4) ^ 2 + rename Fin.castSucc Q
  let g : MvPolynomial (Fin 5) ℂ := X (Fin.last 4) ^ 2 + rename Fin.castSucc (branchCorrection D' Q)
  let g' : MvPolynomial NewtonVariable ℂ := X .z ^ 2 + rename branchToNewton (branchCorrection D' Q)
  have hD' (i : Fin 4) : (D' i).IsHomogeneous 2 := by
    intro a ha
    exact hD i (mem_support_iff.mp (convergentPolynomial_support (D i) (some n) (mem_support_iff.mpr ha)))
  have hc : correctionFive D' (z n) = y n := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [correctionFive_last,z,Fin.snoc_last]
    · rw [correctionFive_castSucc]
      have h : (fun i : Fin 4 => z n i.castSucc) = w n := by funext i; simp [z]
      change analyticCorrection D' (fun i => z n i.castSucc) j = _
      rw [h]
      exact congrFun hn j
  have hY : (L n) (y n) = x n := (L n).apply_symm_apply (x n)
  have hnz : u n ≠ 0 := by
    intro h
    have hz₀ : z n = 0 := by
      funext i
      obtain ⟨a,rfl⟩ := newtonAnalyticIndex.surjective i
      exact congrFun h a
    have hy₀ : y n = 0 := by rw [← hc, hz₀, correctionFive_zero D' hD']
    apply hraw.1
    rw [← hY, hy₀, map_zero]
  refine ⟨hnz,fun i => ?_⟩
  have hF : ∀ j, eval (y n) (pderiv j f) = 0 := by
    refine partials_zero_of_local_eval_comp (unframedMovingEquation (P (some n)) (lambdaValue (some n)) k) f
      (L n) (y n) (L n).differentiable.differentiableAt
      (Eventually.of_forall (unframedMovingEquation_eval_frame (P (some n)) (lambdaValue (some n))
        (h₀ (some n)) (h₁ (some n)) (hA (some n)) (hdet (some n)) k)) ?_
    rw [hY]
    exact hraw.2
  have hG : ∀ j, eval (z n) (pderiv j g) = 0 := by
    refine partials_zero_of_local_eval_comp f g (correctionFive D') (z n)
      (analyticAt_correctionFive D' (z n)).differentiableAt (Eventually.of_forall (correctionFive_eval_eq D' Q)) ?_
    rw [hc]
    exact hF
  have he : rename newtonAnalyticIndex g' = g := by
    simp only [g',g,map_add,map_pow,rename_X,rename_rename,newtonAnalyticIndex_comp]
    rfl
  have hI := hG (newtonAnalyticIndex i)
  rw [← he, pderiv_rename newtonAnalyticIndex.injective, eval_rename] at hI
  exact hI

/-- One ball about the translated section excludes other critical points for
all sufficiently late configurations in the sequence. -/
theorem eventually_uniform_unframed_sections_isolated
    (hP : ∀ i j, Tendsto (fun n => (P (some n)).entries i j) atTop (𝓝 ((P none).entries i j)))
    (hlambda : Tendsto (fun n => lambdaValue (some n)) atTop (𝓝 (lambdaValue none)))
    (hOpen : ∀ j, NewtonFaceFamily.fieldPoint (framedConfigurationPoint (P j) (lambdaValue j)
      (h₀ j) (h₁ j) (hA j) (hdet j)) ∈ configurationNewtonFaces.principalOpen)
    (k : Fin 2) : ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in atTop, ∀ x : Coordinates 5, ‖x‖ < ε →
      (∀ i, eval x (pderiv i (unframedMovingEquation (P (some n)) (lambdaValue (some n)) k)) = 0) →
      x = 0 := by
  by_contra h
  let r (j : ℕ) : ℝ := ((j : ℝ) + 1)⁻¹
  have hr (j : ℕ) : 0 < r j := by dsimp [r]; positivity
  have hb (j : ℕ) : ∃ (n : ℕ) (x : Coordinates 5), j ≤ n ∧ ‖x‖ < r j ∧ x ≠ 0 ∧
      ∀ i, eval x (pderiv i (unframedMovingEquation (P (some n)) (lambdaValue (some n)) k)) = 0 := by
    have hf := (not_eventually.mp (fun he => h ⟨r j, hr j, he⟩)).and_eventually (eventually_ge_atTop j)
    obtain ⟨n,hn,hjn⟩ := hf.exists
    push Not at hn
    obtain ⟨x,hx,hcrit,hnz⟩ := hn
    exact ⟨n,x,hjn,hx,hnz,hcrit⟩
  choose n x hx using hb
  have hn : Tendsto n atTop atTop := tendsto_atTop_mono (fun j => (hx j).1) tendsto_id
  have hr₀ : Tendsto r atTop (𝓝 0) := by
    have hs : Tendsto (fun j : ℕ => (j : ℝ) + 1) atTop atTop :=
      tendsto_atTop_mono (fun j => le_add_of_nonneg_right (by norm_num)) tendsto_natCast_atTop_atTop
    exact tendsto_inv_atTop_zero.comp hs
  have hx₀ : Tendsto x atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hr₀ ε hε] with j hj
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos (hr j)] at hj
    rw [dist_zero_right]
    exact (hx j).2.1.trans hj
  let s : Option ℕ → Option ℕ := Option.map n
  exact unframed_moving_sections_no_coalescence (P ∘ s) (lambdaValue ∘ s)
    (fun j => h₀ (s j)) (fun j => h₁ (s j)) (fun j => hA (s j)) (fun j => hdet (s j))
    (fun i j => (hP i j).comp hn) (hlambda.comp hn) (fun j => hOpen (s j)) k x hx₀
    (Eventually.of_forall fun j => ⟨(hx j).2.2.1, (hx j).2.2.2⟩)

#print axioms unframed_moving_sections_no_coalescence
#print axioms eventually_uniform_unframed_sections_isolated

end

end MumfordUpstream.CubicAnalyticJets
