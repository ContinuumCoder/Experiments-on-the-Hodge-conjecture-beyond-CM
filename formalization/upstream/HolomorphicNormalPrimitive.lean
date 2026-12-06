import MumfordUpstream.LogarithmicNormalDivision
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-! A holomorphic primitive in one normal variable, with simultaneous
holomorphic dependence on the tangential coordinates. -/

namespace MumfordUpstream.LogarithmicMeridian

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Interval Topology

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E]

private abbrev V (E : Type) := E × ℂ

private def dilation (t : ℝ) : V E →L[ℂ] V E :=
  (ContinuousLinearMap.fst ℂ E ℂ).prod 0 +
    (t : ℂ) • ((0 : V E →L[ℂ] E).prod (ContinuousLinearMap.snd ℂ E ℂ))

private theorem dilation_apply (t : ℝ) (z : V E) :
    dilation t z = (z.1,t • z.2) := by
  ext <;> simp [dilation,Complex.real_smul]

private theorem dilation_continuous : Continuous (dilation (E := E)) :=
  continuous_const.add (Complex.continuous_ofReal.smul continuous_const)

/-- Integration along the linear normal segment based on the zero section. -/
def holomorphicNormalPrimitive (g : V E → ℂ) (z : V E) : ℂ :=
  ∫ t in (0:ℝ)..1, z.2 • g (dilation t z)

theorem holomorphicNormalPrimitive_eq_integral (g : V E → ℂ) (z : V E) :
    holomorphicNormalPrimitive g z = z.2 * ∫ t in (0:ℝ)..1, g (z.1,t • z.2) := by
  simp only [holomorphicNormalPrimitive,dilation_apply,smul_eq_mul,intervalIntegral.integral_const_mul]

theorem holomorphicNormalPrimitive_zero (g : V E → ℂ) (x : E) :
    holomorphicNormalPrimitive g (x,0) = 0 := by
  simp [holomorphicNormalPrimitive]

/-- The normal primitive is holomorphic jointly in all variables.
Its complex derivative in the unit normal direction is the original
coefficient, with the normal origin as its prescribed initial value. -/
theorem holomorphicNormalPrimitive_hasDerivative (U : Opens (V E))
    (hU : ∀ z ∈ (U : Set (V E)), ∀ t ∈ Icc (0:ℝ) 1, (z.1,t • z.2) ∈ U)
    (g : V E → ℂ) (hg : ContDiffOn ℂ 1 g (U : Set (V E))) :
    DifferentiableOn ℂ (holomorphicNormalPrimitive g) U ∧
      ∀ z ∈ U, fderiv ℂ (holomorphicNormalPrimitive g) z (0,1) = g z := by
  let A : Set (V E × ℝ) := (U : Set (V E)) ×ˢ uIcc (0:ℝ) 1
  let R (p : V E × ℝ) := dilation p.2 p.1
  let F (z : V E) (t : ℝ) := z.2 • g (dilation t z)
  let J (p : V E × ℝ) := (fderiv ℂ g (R p)).comp (dilation p.2)
  let S := ContinuousLinearMap.snd ℂ E ℂ
  let G (p : V E × ℝ) := p.1.2 • J p + S.smulRight (g (R p))
  have hR : Continuous R := (dilation_continuous.comp continuous_snd).clm_apply continuous_fst
  have hRU : MapsTo R A U := by
    intro p hp
    rw [show R p = (p.1.1,p.2 • p.1.2) from dilation_apply p.2 p.1]
    exact hU p.1 hp.1 p.2 (by simpa only [uIcc_of_le zero_le_one] using hp.2)
  have hgR : ContinuousOn (g ∘ R) A := hg.continuousOn.comp hR.continuousOn hRU
  have hF : ContinuousOn (Function.uncurry F) A :=
    continuous_snd.comp continuous_fst |>.continuousOn.smul hgR
  have hDer (p : V E × ℝ) (hp : p ∈ A) : HasFDerivAt (fun z => F z p.2) (G p) p.1 := by
    have hg' := (hg.contDiffAt (U.isOpen.mem_nhds (hRU hp))).differentiableAt one_ne_zero
    have hd : HasFDerivAt (dilation p.2) (dilation p.2) p.1 :=
      @ContinuousLinearMap.hasFDerivAt ℂ _ (E × ℂ) _ _ _ (E × ℂ) _ _ _
        (dilation p.2) p.1
    exact S.hasFDerivAt.fun_smul (hg'.hasFDerivAt.comp p.1 hd)
  have hJ : ContinuousOn J A := by
    have hg' (x : V E) (hx : x ∈ U) : ContinuousAt (fderiv ℂ g) x :=
      (hg.contDiffAt (U.isOpen.mem_nhds hx)).continuousAt_fderiv one_ne_zero
    have hg₁ : ContinuousOn (fderiv ℂ g) (U : Set (V E)) :=
      fun x hx => (hg' x hx).continuousWithinAt
    have h' : ContinuousOn (fderiv ℂ g ∘ R) A := hg₁.comp hR.continuousOn hRU
    exact h'.clm_comp (dilation_continuous.comp continuous_snd).continuousOn
  have hG : ContinuousOn G A := by
    have hS (a : ℂ) : S.smulRight a = a • S := by
      apply ContinuousLinearMap.ext
      intro v
      change S v * a = a * S v
      exact mul_comm _ _
    have hG' : ContinuousOn (fun p : V E × ℝ => S.smulRight (g (R p))) A :=
      (hgR.smul (continuousOn_const (c := S))).congr (fun p _ => hS (g (R p)))
    exact (continuous_snd.comp continuous_fst |>.continuousOn.smul hJ).add hG'
  have hDiff (z : V E) (hz : z ∈ U) :
      HasFDerivAt (holomorphicNormalPrimitive g) (∫ t in (0:ℝ)..1, G (z,t)) z := by
    obtain ⟨ε,hε,hεU⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (U.isOpen.mem_nhds hz)
    have hFInt (y : V E) (hy : y ∈ U) : IntervalIntegrable (F y) volume 0 1 :=
      (hF.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun _ ht => ⟨hy,ht⟩)).intervalIntegrable
    have hGInt : IntervalIntegrable (fun t : ℝ => G (z,t)) volume 0 1 :=
      (hG.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun _ ht => ⟨hz,ht⟩)).intervalIntegrable
    have hinside : Metric.closedBall z ε ×ˢ uIcc (0:ℝ) 1 ⊆ A :=
      fun _ hp => ⟨hεU hp.1,hp.2⟩
    obtain ⟨C,hC⟩ := ((isCompact_closedBall z ε).prod
      (isCompact_uIcc : IsCompact (uIcc (0:ℝ) 1))).exists_bound_of_continuousOn
        (hG.mono hinside)
    apply intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := F) (F' := fun y t => G (y,t))
      (bound := fun _ => C) (s := Metric.ball z ε) (Metric.ball_mem_nhds z hε)
    · filter_upwards [U.isOpen.mem_nhds hz] with y hy
      exact (intervalIntegrable_iff.mp (hFInt y hy)).1
    · exact hFInt z hz
    · exact (intervalIntegrable_iff.mp hGInt).1
    · exact Eventually.of_forall fun t ht y hy =>
        hC (y,t) ⟨Metric.ball_subset_closedBall hy,uIoc_subset_uIcc ht⟩
    · exact intervalIntegrable_const
    · exact Eventually.of_forall fun t ht y hy =>
        hDer (y,t) ⟨hεU (Metric.ball_subset_closedBall hy),uIoc_subset_uIcc ht⟩
  refine ⟨fun z hz => (hDiff z hz).differentiableAt.differentiableWithinAt,?_⟩
  intro z hz
  have hGz : ContinuousOn (fun t : ℝ => G (z,t)) (uIcc (0:ℝ) 1) :=
    hG.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ ht => ⟨hz,ht⟩)
  have hInt : IntervalIntegrable (fun t : ℝ => G (z,t)) volume 0 1 := hGz.intervalIntegrable
  rw [(hDiff z hz).fderiv,ContinuousLinearMap.intervalIntegral_apply hInt]
  let p (t : ℝ) := t • g (dilation t z)
  have hTime (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) : HasDerivAt p (G (z,t) (0,1)) t := by
    have ht' : t ∈ Icc (0:ℝ) 1 := by simpa only [uIcc_of_le zero_le_one] using ht
    have hz' : dilation t z ∈ U := by rw [dilation_apply]; exact hU z hz t ht'
    have hD : HasDerivAt (fun s : ℝ => dilation s z) (0,z.2) t := by
      simpa only [dilation_apply,id,one_smul] using
        (hasDerivAt_const t z.1).prodMk ((hasDerivAt_id t).smul_const z.2)
    have hg' := (hg.contDiffAt (U.isOpen.mem_nhds hz')).differentiableAt one_ne_zero
    have hgD := (hg'.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hD
    have hp := (hasDerivAt_id t).smul hgD
    change HasDerivAt p
      (t • fderiv ℂ g (dilation t z) (0,z.2) + 1 • g (dilation t z)) t at hp
    convert hp using 1
    change z.2 • fderiv ℂ g (dilation t z) (dilation t ((0,1) : V E)) +
      (1 : ℂ) • g (dilation t z) =
      t • fderiv ℂ g (dilation t z) (0,z.2) + (1 : ℝ) • g (dilation t z)
    have hd : dilation t ((0,1) : V E) = (t : ℂ) • ((0,1) : V E) := by
      rw [dilation_apply]
      simp [Complex.real_smul]
    have hz₂ : ((0 : E),z.2) = z.2 • ((0,1) : V E) := by simp
    rw [hd,hz₂,map_smul,map_smul,Complex.real_smul,one_smul,one_smul]
    simp only [smul_eq_mul]
    ring
  have hEval : ContinuousOn (fun t : ℝ => G (z,t) (0,1)) (uIcc (0:ℝ) 1) :=
    hGz.clm_apply continuousOn_const
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hTime hEval.intervalIntegrable
  simpa only [p,dilation_apply,one_smul,zero_smul,sub_zero] using hFTC

omit [FiniteDimensional ℝ E] in
private theorem contDiffOn_complex_one_of_real_smooth (U : Opens (V E)) (g : V E → ℂ)
    (hr : ContDiffOn ℝ ∞ g (U : Set (V E))) (hc : DifferentiableOn ℂ g (U : Set (V E))) :
    ContDiffOn ℂ 1 g (U : Set (V E)) := by
  let L := ContinuousLinearMap.restrictScalarsIsometry ℂ (V E) ℂ ℝ ℝ
  have hR : ContinuousOn (fderiv ℝ g) U := by
    intro z hz
    exact ((hr.contDiffAt (U.isOpen.mem_nhds hz)).continuousAt_fderiv (by simp)).continuousWithinAt
  have he : ContinuousOn (fun z => L (fderiv ℂ g z)) U := by
    apply hR.congr
    intro z hz
    let d := hc.differentiableAt (U.isOpen.mem_nhds hz)
    exact (d.hasFDerivAt.restrictScalars ℝ).fderiv.symm
  have hh : ContinuousOn (fderiv ℂ g) U := L.isometry.isEmbedding.continuousOn_iff.mpr he
  rw [show (1 : ℕ∞ω) = 0 + 1 from rfl, contDiffOn_succ_iff_fderiv_of_isOpen U.isOpen]
  exact ⟨hc,by simp,contDiffOn_zero.mpr hh⟩

/-- The normal logarithmic derivative has image the holomorphic
coefficient functions vanishing on the zero section. Its complementary
term is their literal restriction to that section. -/
theorem exists_holomorphicLogNormalPrimitive (U : Opens (V E))
    (hU : ∀ z ∈ (U : Set (V E)), ∀ t ∈ Icc (0:ℝ) 1, (z.1,t • z.2) ∈ U)
    (f : V E → ℂ) (hf : AnalyticOnNhd ℂ f U) :
    ∃ P : V E → ℂ, (∀ z : E, P (z,0) = 0) ∧ DifferentiableOn ℂ P U ∧
      ∀ z ∈ U, f z - f (z.1,0) = z.2 * fderiv ℂ P z (0,1) := by
  obtain ⟨g,hr,hc,he⟩ := exists_holomorphic_normalQuotient U hU f hf
  obtain ⟨hP,h⟩ := holomorphicNormalPrimitive_hasDerivative U hU g
    (contDiffOn_complex_one_of_real_smooth U g hr hc)
  exact ⟨holomorphicNormalPrimitive g,holomorphicNormalPrimitive_zero g,hP,
    fun z hz => (he z hz).trans (congrArg (z.2 * ·) (h z hz).symm)⟩

#print axioms holomorphicNormalPrimitive_hasDerivative
#print axioms exists_holomorphicLogNormalPrimitive

end
end MumfordUpstream.LogarithmicMeridian
