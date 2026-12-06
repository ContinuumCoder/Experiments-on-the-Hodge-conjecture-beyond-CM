import MumfordUpstream.HolomorphicNormalAnalyticPrimitive

/-! Analytic primitive of the normal Euler operator for a
Banach-valued coefficient germ. -/

namespace MumfordUpstream.LogarithmicMeridian

open Filter MeasureTheory Set TopologicalSpace
open scoped Interval Topology

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- The log normal primitive is analytic and its Euler derivative is
the given coefficient. The normal section itself has primitive zero. -/
theorem exists_analytic_logNormalPrimitive (x : E) (f : E × ℂ → F)
    (hf : AnalyticAt ℂ f (x,0))
    (hr : restrictNormalGerm x (f : Germ (𝓝 (x,(0 : ℂ))) F) = 0) :
    ∃ P : E × ℂ → F, AnalyticAt ℂ P (x,0) ∧
      (∀ y : E, P (y,0) = 0) ∧
      logNormalDerivativeGerm x (P : Germ (𝓝 (x,(0 : ℂ))) F) = f := by
  obtain ⟨g,hg,hfg⟩ := exists_analytic_normalQuotient x f hf hr
  let P (z : E × ℂ) : F := z.2 • ∫ t in (0:ℝ)..1, g (z.1,t • z.2)
  have hP : AnalyticAt ℂ P (x,0) :=
    analyticAt_snd.smul (analyticAt_normalAverage x g hg)
  obtain ⟨r,hr,hBall⟩ := Metric.mem_nhds_iff.mp hg.eventually_analyticAt
  let U : Opens (E × ℂ) := ⟨Metric.ball (x,(0:ℂ)) r,Metric.isOpen_ball⟩
  have hU (z : E × ℂ) (hz : z ∈ U) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      (z.1,t • z.2) ∈ U := by
    change z ∈ Metric.ball (x,(0:ℂ)) r at hz
    change (z.1,t • z.2) ∈ Metric.ball (x,(0:ℂ)) r
    rw [Metric.mem_ball,Prod.dist_eq,dist_zero_right,max_lt_iff] at hz ⊢
    exact ⟨hz.1,(by
      rw [norm_smul,Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hz.2)⟩
  refine ⟨P,hP,fun y => by simp [P],?_⟩
  apply Germ.coe_eq.mpr
  filter_upwards [Metric.ball_mem_nhds (x,(0:ℂ)) hr,hP.eventually_analyticAt,hfg] with z hz hPz hfgz
  let L (t : ℝ) : E × ℂ := (z.1,t • z.2)
  let a (t : ℝ) := g (L t)
  have hL : Continuous L := continuous_const.prodMk (continuous_id.smul continuous_const)
  have hG : ContinuousOn g (U : Set (E × ℂ)) := fun y hy =>
    (hBall hy).continuousAt.continuousWithinAt
  have h_a : ContinuousOn a (L ⁻¹' (U : Set (E × ℂ))) :=
    hG.comp hL.continuousOn (fun _ h => h)
  have hAbs : ContinuousOn a (uIcc (0:ℝ) 1) := by
    apply h_a.mono
    intro t ht
    exact hU z hz t (by simpa only [uIcc_of_le zero_le_one] using ht)
  have h1 : (1:ℝ) ∈ L ⁻¹' (U : Set (E × ℂ)) := by
    change L 1 ∈ U
    have hL1 : L 1 = z := Prod.ext rfl (one_smul ℝ z.2)
    rw [hL1]
    exact hz
  have hS := U.isOpen.preimage hL
  have hFTC := intervalIntegral.integral_hasDerivAt_right hAbs.intervalIntegrable
    (h_a.stronglyMeasurableAtFilter hS 1 h1)
    (h_a.continuousAt (hS.mem_nhds h1))
  have hComp : (fun s : ℝ => P (L s)) = fun s => z.2 • ∫ t in (0:ℝ)..s, a t := by
    funext s
    change (s • z.2) • (∫ t in (0:ℝ)..1,g (z.1,t • (s • z.2))) =
      z.2 • ∫ t in (0:ℝ)..s,a t
    have hi : (∫ t in (0:ℝ)..1,g (z.1,t • (s • z.2))) =
        ∫ t in (0:ℝ)..1,a (t * s) := by
      simp only [a,L,smul_smul]
    rw [hi,smul_assoc,smul_comm s z.2,intervalIntegral.smul_integral_comp_mul_right,zero_mul,one_mul]
  have hPath : HasDerivAt L (0,z.2) 1 := by
    simpa only [L,id,one_smul] using
      (hasDerivAt_const (1:ℝ) z.1).prodMk ((hasDerivAt_id (1:ℝ)).smul_const z.2)
  have hP' : DifferentiableAt ℂ P (L 1) := by
    simpa only [L,one_smul] using hPz.differentiableAt
  have hLeft := (hP'.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt 1 hPath
  have hRight := hFTC.const_smul z.2
  change HasDerivAt (fun s => z.2 • ∫ t in (0:ℝ)..s, a t) (z.2 • a 1) 1 at hRight
  rw [← hComp] at hRight
  have hDer := hLeft.unique hRight
  change fderiv ℂ P (L 1) (0,z.2) = z.2 • a 1 at hDer
  have hu : ((0:E),z.2) = z.2 • ((0,1) : E × ℂ) := by simp
  rw [hu,map_smul] at hDer
  change z.2 • fderiv ℂ P z (0,1) = f z
  simpa only [a,L,one_smul,← hfgz] using hDer

#print axioms exists_analytic_logNormalPrimitive

end
end MumfordUpstream.LogarithmicMeridian
