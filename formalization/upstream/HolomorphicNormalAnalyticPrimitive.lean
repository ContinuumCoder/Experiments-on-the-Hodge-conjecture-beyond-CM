import MumfordUpstream.AnalyticContractionAverage
import MumfordUpstream.HolomorphicLogNormalGerm

/-! A logarithmic primitive represented by an analytic germ, with the
same centered segment integration as the holomorphic normal primitive. -/

namespace MumfordUpstream.LogarithmicMeridian

open Set Filter MeasureTheory TopologicalSpace
open scoped Topology ContDiff Interval

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E]

private def normalDilation (t : ℝ) : (E × ℂ) →L[ℂ] E × ℂ :=
  (ContinuousLinearMap.fst ℂ E ℂ).prod 0 +
    (t : ℂ) • ((0 : (E × ℂ) →L[ℂ] E).prod (ContinuousLinearMap.snd ℂ E ℂ))

private theorem normalDilation_apply (t : ℝ) (z : E × ℂ) :
    normalDilation t z = (z.1,t • z.2) := by
  ext <;> simp [normalDilation,Complex.real_smul]

private theorem normalDilation_continuous : Continuous (normalDilation (E := E)) :=
  continuous_const.add (Complex.continuous_ofReal.smul continuous_const)

private theorem normalDilation_norm_le (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖normalDilation (E := E) t‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro z
  rw [normalDilation_apply,Prod.norm_def,Prod.norm_def,one_mul]
  have hn : ‖t • z.2‖ ≤ ‖z.2‖ := by
    rw [norm_smul,Real.norm_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  exact max_le (le_max_left _ _) (hn.trans (le_max_right _ _))

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- Analyticity of normal averaging at any point of the zero section. -/
theorem analyticAt_normalAverage (x : E) (f : E × ℂ → F) (hf : AnalyticAt ℂ f (x,0)) :
    AnalyticAt ℂ (fun z : E × ℂ => ∫ t in (0 : ℝ)..1, f (z.1,t • z.2)) (x,0) := by
  let c : E × ℂ := (x,0)
  let g (z : E × ℂ) := f (c + z)
  have hg : AnalyticAt ℂ g 0 := by
    have ha : AnalyticAt ℂ f ((fun y : E × ℂ => c + y) 0) := by
      simpa only [add_zero,c] using hf
    have hb : AnalyticAt ℂ (fun y : E × ℂ => c + y) 0 :=
      analyticAt_const.add analyticAt_id
    exact ha.comp hb
  let A (z : E × ℂ) := ∫ t in (0 : ℝ)..1, g (normalDilation t z)
  have h := analyticAt_contractionAverage (normalDilation (E := E)) normalDilation_continuous
    normalDilation_norm_le g hg
  have h' : AnalyticAt ℂ (fun z : E × ℂ => ∫ t in (0 : ℝ)..1,
      g (normalDilation t (z-c))) c := by
    have ha : AnalyticAt ℂ A ((fun y : E × ℂ => y - c) c) := by
      simpa only [sub_self,A] using h
    have hb : AnalyticAt ℂ (fun y : E × ℂ => y - c) c :=
      analyticAt_id.sub analyticAt_const
    change AnalyticAt ℂ (A ∘ fun y : E × ℂ => y - c) c
    exact AnalyticAt.comp (f := fun y : E × ℂ => y - c) ha hb
  apply h'.congr
  exact Eventually.of_forall (fun z => by
    apply intervalIntegral.integral_congr
    intro t _
    have hc : normalDilation t c = c := by simp [normalDilation_apply,c]
    change f (c + normalDilation t (z-c)) = f (z.1,t • z.2)
    rw [map_sub,hc]
    have hall : c + (normalDilation t z - c) = normalDilation t z := by abel
    rw [hall,normalDilation_apply])

omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] in
private theorem zeroSection_hat (x : E) (f : E × ℂ → F) (hf : AnalyticAt ℂ f (x,0)) :
    AnalyticAt ℂ (fun z => fderiv ℂ f z (0,1)) (x,0) :=
  ((ContinuousLinearMap.apply ℂ F ((0,1) : E × ℂ)).analyticAt _).comp hf.fderiv

theorem analyticAt_normalDifferenceQuotient (x : E) (f : E × ℂ → F)
    (hf : AnalyticAt ℂ f (x,0)) :
    AnalyticAt ℂ (fun z : E × ℂ => ∫ t in (0 : ℝ)..1,
      fderiv ℂ f (z.1,t • z.2) (0,1)) (x,0) :=
  analyticAt_normalAverage x _ (zeroSection_hat x f hf)

theorem analyticAt_holomorphicNormalPrimitive (x : E) (g : E × ℂ → ℂ)
    (hg : AnalyticAt ℂ g (x,0)) :
    AnalyticAt ℂ (holomorphicNormalPrimitive g) (x,0) := by
  refine (analyticAt_snd.mul (analyticAt_normalAverage x g hg)).congr ?_
  exact Eventually.of_forall (fun z => (holomorphicNormalPrimitive_eq_integral g z).symm)

private theorem normalDividedDifference_eq (U : Opens (E × ℂ))
    (hU : ∀ z ∈ (U : Set (E × ℂ)), ∀ t ∈ Icc (0:ℝ) 1, (z.1,t • z.2) ∈ U)
    (f : E × ℂ → F) (hf : AnalyticOnNhd ℂ f U) (z : E × ℂ) (hz : z ∈ U) :
    f z - f (z.1,0) =
      z.2 • ∫ t in (0 : ℝ)..1, fderiv ℂ f (z.1,t • z.2) (0,1) := by
  let R (t : ℝ) : E × ℂ := (z.1,t • z.2)
  let g (t : ℝ) := fderiv ℂ f (R t) (0,1)
  have hR : Continuous R := continuous_const.prodMk (continuous_id.smul continuous_const)
  have hcont : ContinuousOn g (uIcc (0 : ℝ) 1) := by
    have hF : ContinuousOn (fderiv ℂ f) U := hf.fderiv.continuousOn
    have hT' : MapsTo R (uIcc (0 : ℝ) 1) U := by
      intro t ht
      exact hU z hz t (by simpa only [uIcc_of_le zero_le_one] using ht)
    exact (hF.comp hR.continuousOn hT').clm_apply continuousOn_const
  have hDer (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) :
      HasDerivAt (f ∘ R) (z.2 • g t) t := by
    have ht' : t ∈ Icc (0 : ℝ) 1 := by simpa only [uIcc_of_le zero_le_one] using ht
    have hD : HasDerivAt R (0,z.2) t := by
      simpa only [R,id,one_smul] using
        (hasDerivAt_const t z.1).prodMk ((hasDerivAt_id t).smul_const z.2)
    have hF := (hf _ (hU z hz t ht')).differentiableAt.hasFDerivAt
    have h := (hF.restrictScalars ℝ).comp_hasDerivAt t hD
    change HasDerivAt (f ∘ R) (fderiv ℂ f (R t) (0,z.2)) t at h
    have he : ((0:E),z.2) = z.2 • ((0,1) : E × ℂ) := by simp
    rw [he,map_smul] at h
    exact h
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hDer
    (continuousOn_const.smul hcont).intervalIntegrable
  rw [intervalIntegral.integral_smul] at h
  simpa only [Function.comp_apply,R,zero_smul,one_smul,g] using h.symm

private theorem normal_ball_mem (x : E) (r : ℝ) (z : E × ℂ)
    (hz : z ∈ Metric.ball (x,(0 : ℂ)) r) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    (z.1,t • z.2) ∈ Metric.ball (x,(0 : ℂ)) r := by
  rw [Metric.mem_ball,Prod.dist_eq,dist_zero_right,max_lt_iff] at hz ⊢
  exact ⟨hz.1,(by
    rw [norm_smul,Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hz.2)⟩

/-- A holomorphic coefficient germ whose restriction to the zero
section is zero is the normal coordinate times an analytic germ. -/
theorem exists_analytic_normalQuotient (x : E) (f : E × ℂ → F)
    (hf : AnalyticAt ℂ f (x,0))
    (h : restrictNormalGerm x (f : Germ (𝓝 (x,(0 : ℂ))) F) = 0) :
    ∃ g : E × ℂ → F, AnalyticAt ℂ g (x,0) ∧
      ∀ᶠ z : E × ℂ in 𝓝 (x,(0 : ℂ)), f z = z.2 • g z := by
  let g (z : E × ℂ) := ∫ t in (0 : ℝ)..1, fderiv ℂ f (z.1,t • z.2) (0,1)
  have hg : AnalyticAt ℂ g (x,0) := analyticAt_normalDifferenceQuotient x f hf
  obtain ⟨r,hr,hrs⟩ := Metric.mem_nhds_iff.mp hf.eventually_analyticAt
  let U : Opens (E × ℂ) := ⟨Metric.ball (x,(0 : ℂ)) r,Metric.isOpen_ball⟩
  have hfU : AnalyticOnNhd ℂ f (U : Set (E × ℂ)) := fun _ hz => hrs hz
  have h₀ : ∀ᶠ y in 𝓝 x, f (y,0) = 0 := Germ.coe_eq.mp h
  have h₀' : ∀ᶠ z : E × ℂ in 𝓝 (x,(0 : ℂ)), f (z.1,0) = 0 :=
    (continuous_fst.continuousAt (x := (x,(0 : ℂ)))).eventually h₀
  refine ⟨g,hg,?_⟩
  filter_upwards [Metric.ball_mem_nhds (x,(0 : ℂ)) hr,h₀'] with z hz hz₀
  simpa only [hz₀,sub_zero] using normalDividedDifference_eq U (normal_ball_mem x r) f hfU z hz

/-- The normal primitive for a scalar analytic germ can itself be
chosen analytic, so tangential differentiation remains available. -/
theorem exists_analytic_logNormalScalarPrimitive (x : E) (f : E × ℂ → ℂ)
    (hf : AnalyticAt ℂ f (x,0))
    (h : restrictNormalGerm x (f : Germ (𝓝 (x,(0 : ℂ))) ℂ) = 0) :
    ∃ p : E × ℂ → ℂ, AnalyticAt ℂ p (x,0) ∧
      (∀ y : E, p (y,0) = 0) ∧
      logNormalDerivativeGerm x (p : Germ (𝓝 (x,(0 : ℂ))) ℂ) = f := by
  let g (z : E × ℂ) := ∫ t in (0 : ℝ)..1, fderiv ℂ f (z.1,t • z.2) (0,1)
  have hg : AnalyticAt ℂ g (x,0) := analyticAt_normalDifferenceQuotient x f hf
  obtain ⟨r,hr,hrs⟩ := Metric.mem_nhds_iff.mp
    (inter_mem hf.eventually_analyticAt hg.eventually_analyticAt)
  let U : Opens (E × ℂ) := ⟨Metric.ball (x,(0 : ℂ)) r,Metric.isOpen_ball⟩
  have hU (z : E × ℂ) (hz : z ∈ U) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      (z.1,t • z.2) ∈ U := normal_ball_mem x r z hz t ht
  have hgU : AnalyticOnNhd ℂ g (U : Set (E × ℂ)) := fun _ hz => (hrs hz).2
  have hfU : AnalyticOnNhd ℂ f (U : Set (E × ℂ)) := fun _ hz => (hrs hz).1
  have h₀ : ∀ᶠ y in 𝓝 x, f (y,0) = 0 := Germ.coe_eq.mp h
  have h₀' : ∀ᶠ z : E × ℂ in 𝓝 (x,(0 : ℂ)), f (z.1,0) = 0 :=
    (continuous_fst.continuousAt (x := (x,(0 : ℂ)))).eventually h₀
  obtain ⟨_,hP⟩ := holomorphicNormalPrimitive_hasDerivative U hU g
    (hgU.contDiffOn U.isOpen.uniqueDiffOn)
  refine ⟨holomorphicNormalPrimitive g,analyticAt_holomorphicNormalPrimitive x g hg,
    holomorphicNormalPrimitive_zero g,?_⟩
  apply Germ.coe_eq.mpr
  filter_upwards [Metric.ball_mem_nhds (x,(0 : ℂ)) hr,h₀'] with z hz hz₀
  change z.2 * fderiv ℂ (holomorphicNormalPrimitive g) z (0,1) = f z
  rw [hP z hz]
  simpa only [hz₀,sub_zero,smul_eq_mul] using (normalDividedDifference_eq U hU f hfU z hz).symm

#print axioms analyticAt_normalAverage
#print axioms analyticAt_normalDifferenceQuotient
#print axioms analyticAt_holomorphicNormalPrimitive
#print axioms exists_analytic_normalQuotient
#print axioms exists_analytic_logNormalScalarPrimitive

end
end MumfordUpstream.LogarithmicMeridian
