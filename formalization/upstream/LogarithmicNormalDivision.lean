import OAI.AlgebraicTopology.DeRham.Comparison.CompactFormExtension
import OAI.AlgebraicTopology.DeRham.Comparison.ParameterIntegralSmooth
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Division by the transverse coordinate after subtracting the value
on the normal section. -/

namespace MumfordUpstream.LogarithmicMeridian

open Filter Set TopologicalSpace MeasureTheory
open OAI.AlgebraicTopology.DeRham.Comparison
open scoped ContDiff Topology

noncomputable section

set_option maxHeartbeats 1400000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E]

private def radial (z : E × ℂ) (t : ℝ) : E × ℂ := (z.1,t • z.2)

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] in
private theorem radial_smooth : ContDiff ℝ ∞ (fun z : (E × ℂ) × ℝ => radial z.1 z.2) := by
  unfold radial
  fun_prop

private def radialCoefficient (f : E × ℂ → ℂ) (z : (E × ℂ) × ℝ) : ℂ :=
  fderiv ℂ f (radial z.1 z.2) (0,1)

/-- On a neighborhood that is stable under contraction in the complex
normal coordinate, subtracting the restriction to the zero section
leaves the normal coordinate times a jointly smooth function. The factor
is the integral of the actual holomorphic normal derivative. -/
theorem exists_smooth_normalQuotient (U : Opens (E × ℂ))
    (hU : ∀ z ∈ (U : Set (E × ℂ)), ∀ t ∈ Icc (0:ℝ) 1, (z.1,t • z.2) ∈ U)
    (f : E × ℂ → ℂ) (hf : AnalyticOnNhd ℂ f U) :
    ∃ g : E × ℂ → ℂ, ContDiffOn ℝ ∞ g U ∧
      ∀ z ∈ U, f z - f (z.1,0) = z.2 * g z := by
  let V : Opens ((E × ℂ) × ℝ) := ⟨(fun z => radial z.1 z.2) ⁻¹' U,
    U.isOpen.preimage radial_smooth.continuous⟩
  let a := radialCoefficient f
  let g (z : E × ℂ) := ∫ t in (0:ℝ)..1, a (z,t)
  have ha : ContDiffOn ℝ ∞ a V := by
    intro y hy
    have hs : ContDiffAt ℂ ∞ (fderiv ℂ f) (radial y.1 y.2) := (hf _ hy).fderiv.contDiffAt
    have he := (hs.restrict_scalars ℝ).comp y (radial_smooth.contDiffAt (x := y))
    let ev : ((E × ℂ) →L[ℂ] ℂ) →L[ℝ] ℂ :=
      (ContinuousLinearMap.apply ℂ ℂ ((0,1) : E × ℂ)).restrictScalars ℝ
    exact (ev.contDiff.contDiffAt.comp y he).contDiffWithinAt
  refine ⟨g,?_,?_⟩
  · intro z hz
    let K : Set ((E × ℂ) × ℝ) := {z} ×ˢ Icc (0:ℝ) 1
    have hK : IsCompact K := isCompact_singleton.prod isCompact_Icc
    have hKV : K ⊆ V := by
      rintro ⟨x,t⟩ ⟨hx,ht⟩
      change x = z at hx
      subst x
      exact hU z hz t ht
    obtain ⟨ρ,hρ,hSupp,hOne⟩ := CompactFormExtension.exists_contDiff_cutoff_nhdsSet V hK hKV
    have hPair : ContDiff ℝ ∞ (fun y => ρ y • a y) := by
      rw [contDiff_iff_contDiffAt]
      intro y
      by_cases hy : y ∈ (V : Set ((E × ℂ) × ℝ))
      · exact hρ.contDiffAt.smul (ha.contDiffAt (V.isOpen.mem_nhds hy))
      · apply contDiffAt_const (c := (0:ℂ)) |>.congr_of_eventuallyEq
        have hZero := notMem_tsupport_iff_eventuallyEq.mp (fun h => hy (hSupp h))
        filter_upwards [hZero] with y hy
        change ρ y = 0 at hy
        rw [hy,zero_smul]
    have hNear : ∀ᶠ x in 𝓝 z, ∀ t ∈ Icc (0:ℝ) 1, ρ (x,t) = 1 := by
      apply isCompact_Icc.eventually_forall_of_forall_eventually
      intro t ht
      have h : (z,t) ∈ K := ⟨rfl,ht⟩
      exact hOne.filter_mono (nhds_le_nhdsSet h)
    have hEq : g =ᶠ[𝓝 z] fun x => ∫ t in (0:ℝ)..1, ρ (x,t) • a (x,t) := by
      filter_upwards [hNear] with x hx
      apply intervalIntegral.integral_congr
      intro t ht
      change a (x,t) = ρ (x,t) • a (x,t)
      rw [hx t (by simpa only [uIcc_of_le zero_le_one] using ht),one_smul]
    have hSmooth := ParameterIntegralSmooth.contDiff_intervalIntegral_of_smooth hPair 0 1
    exact (hSmooth.contDiffAt.congr_of_eventuallyEq hEq).contDiffWithinAt
  · intro z hz
    have hDerivative (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
        HasDerivAt (fun u : ℝ => f (radial z u)) (z.2 * a (z,t)) t := by
      have htF := (hf _ (hU z hz t ht)).differentiableAt.hasFDerivAt.restrictScalars ℝ
      have hv : HasDerivAt (radial z) (0,z.2) t := by
        change HasDerivAt (fun u : ℝ => (z.1, id u • z.2)) (0,z.2) t
        simpa only [one_smul] using
          HasDerivAt.prodMk (hasDerivAt_const t z.1) ((hasDerivAt_id t).smul_const z.2)
      have hh := htF.comp_hasDerivAt t hv
      have he : (0,z.2) = z.2 • ((0,1) : E × ℂ) := by
        simp
      change HasDerivAt (fun u => f (radial z u))
        (fderiv ℂ f (radial z t) (0,z.2)) t at hh
      rw [he,map_smul,smul_eq_mul] at hh
      exact hh
    have hCont : ContinuousOn (fun t : ℝ => a (z,t)) (Icc 0 1) :=
      ha.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn (fun t ht => hU z hz t ht)
    have hIntegrable : IntervalIntegrable (fun t : ℝ => z.2 * a (z,t)) volume 0 1 :=
      (continuousOn_const.mul hCont).intervalIntegrable_of_Icc zero_le_one
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => hDerivative t (by simpa only [uIcc_of_le zero_le_one] using ht)) hIntegrable
    rw [intervalIntegral.integral_const_mul] at hFTC
    simpa only [radial,one_smul,zero_smul,g] using hFTC.symm

/-- The regular coefficient from normal division is also complex
differentiable on the divisor itself. Continuity of its real derivative
extends the complex-linearity identity from the dense punctured open. -/
theorem exists_holomorphic_normalQuotient (U : Opens (E × ℂ))
    (hU : ∀ z ∈ (U : Set (E × ℂ)), ∀ t ∈ Icc (0:ℝ) 1, (z.1,t • z.2) ∈ U)
    (f : E × ℂ → ℂ) (hf : AnalyticOnNhd ℂ f U) :
    ∃ g : E × ℂ → ℂ, ContDiffOn ℝ ∞ g U ∧ DifferentiableOn ℂ g U ∧
      ∀ z ∈ U, f z - f (z.1,0) = z.2 * g z := by
  obtain ⟨g,hg,hFormula⟩ := exists_smooth_normalQuotient U hU f hf
  let D : Set (E × ℂ) := Set.univ ×ˢ ({0}ᶜ : Set ℂ)
  have hD : Dense D := dense_univ.prod (dense_compl_singleton 0)
  have hAway (z : E × ℂ) (hz : z ∈ U) (hn : z.2 ≠ 0) : DifferentiableAt ℂ g z := by
    let S (w : E × ℂ) : E × ℂ := (w.1,0)
    have hS : AnalyticAt ℂ S z := analyticAt_fst.prod analyticAt_const
    have hz0 : S z ∈ U := by simpa only [S,zero_smul] using hU z hz 0 ⟨le_rfl,zero_le_one⟩
    have hC : AnalyticAt ℂ (fun w => (f w - f (S w)) / w.2) z :=
      ((hf _ hz).sub ((hf _ hz0).comp hS)).div analyticAt_snd hn
    apply hC.differentiableAt.congr_of_eventuallyEq
    have hn' : ∀ᶠ w : E × ℂ in 𝓝 z, w.2 ≠ 0 :=
      (isOpen_ne_fun continuous_snd continuous_const).mem_nhds hn
    filter_upwards [U.isOpen.mem_nhds hz,hn'] with w hw hnw
    rw [hFormula w hw, mul_comm, mul_div_cancel_right₀ _ hnw]
  refine ⟨g,hg,?_,hFormula⟩
  intro z hz
  have hReal : DifferentiableAt ℝ g z :=
    (hg.contDiffAt (U.isOpen.mem_nhds hz)).differentiableAt (by simp)
  have hLinear (c : ℂ) (v : E × ℂ) :
      fderiv ℝ g z (c • v) = c • fderiv ℝ g z v := by
    let G (w : E × ℂ) := fderiv ℝ g w (c • v) - c • fderiv ℝ g w v
    have hContF : ContinuousAt (fderiv ℝ g) z :=
      (hg.contDiffAt (U.isOpen.mem_nhds hz)).continuousAt_fderiv (by simp)
    have hContR : ContinuousAt (fun w : E × ℂ => c • fderiv ℝ g w v) z :=
      (hContF.clm_apply (continuousAt_const : ContinuousAt (fun _ : E × ℂ => v) z)).const_smul c
    have hCont : ContinuousAt G z :=
      (hContF.clm_apply continuousAt_const).sub hContR
    have hZero : Set.MapsTo G ((U : Set (E × ℂ)) ∩ D) ({0} : Set ℂ) := by
      intro w hw
      have hfW := hAway w hw.1 hw.2.2
      have hh := (hfW.hasFDerivAt.restrictScalars ℝ).fderiv
      change fderiv ℝ g w (c • v) - c • fderiv ℝ g w v = 0
      rw [hh]
      change fderiv ℂ g w (c • v) - c • fderiv ℂ g w v = 0
      rw [map_smul, sub_self]
    have h := hCont.continuousWithinAt.mem_closure
      (hD.open_subset_closure_inter U.isOpen hz) hZero
    have hG : G z = 0 := by simpa only [closure_singleton,mem_singleton_iff] using h
    exact sub_eq_zero.mp hG
  let L : (E × ℂ) →L[ℂ] ℂ :=
    { toFun := fderiv ℝ g z
      map_add' := map_add _
      map_smul' := hLinear
      cont := (fderiv ℝ g z).continuous }
  have hF : HasFDerivAt g L z := hasFDerivAt_of_restrictScalars ℝ hReal.hasFDerivAt rfl
  exact hF.differentiableAt.differentiableWithinAt

#print axioms exists_smooth_normalQuotient
#print axioms exists_holomorphic_normalQuotient

end
end MumfordUpstream.LogarithmicMeridian
