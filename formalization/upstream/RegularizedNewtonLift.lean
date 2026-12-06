import MumfordUpstream.RelativeNewtonLiftRegularity
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! Cut off the normal lift in a small tube around the marked section.
Outside that tube the regularized field retains the exact Newton lift. -/

namespace MumfordUpstream.CubicAmbientTopology

open Filter Set Metric MvPolynomial Mumford.Cubic
open scoped Topology ContDiff

noncomputable section
set_option maxHeartbeats 3400000

variable {ι : Type*} [Fintype ι]

private abbrev E (ι : Type*) := ℂ × (ι → ℂ)

/-- The vertical component has smooth compactly supported approximants.
They satisfy the same linear normal bound and agree with the exact
lift in a fixed ball outside the excluded tube. -/
theorem exists_regularizedNewtonLift
    (P : MvPolynomial ι (Polynomial ℂ)) {S : Set ℂ} (hS : IsOpen S)
    (h : ConvenientFixedNewtonFamily S P) {c : ℂ} (hc : c ∈ S) (θ : ℂ) :
    ∃ ρ B : ℝ, 0 < ρ ∧ 0 ≤ B ∧ ∀ δ : ℝ, 0 < δ →
      ∃ V : E ι → (ι → ℂ), ContDiff ℝ 1 V ∧ HasCompactSupport V ∧
        (∀ z, ‖V z‖ ≤ B * ‖θ‖ * ‖z.2‖) ∧
        ∀ z ∈ closedBall (c,0) ρ, 2 * δ ≤ ‖z.2‖ →
          V z = relativeNewtonHorizontalFibreVector P θ z ∧ z.1 ∈ S ∧
          relativeNewtonFibreGradient P z ≠ 0 := by
  obtain ⟨r,B,hr,hB,hBound⟩ := relativeNewton_horizontalVector_bound P hS h hc
  obtain ⟨q,hq,hBall⟩ := Metric.mem_nhds_iff.mp (hS.mem_nhds hc)
  obtain ⟨R,κ,hR,hκ,hGrad⟩ := relativeNewton_fibre_gradient_lower_bound P hS h hc
  let ρ := min (min r R) q / 8
  have hρ : 0 < ρ := div_pos (lt_min (lt_min hr hR) hq) (by norm_num)
  let c₀ : E ι := (c,0)
  have hCentre (z : E ι) (hz : z ∈ closedBall c₀ (2 * ρ)) :
      z.1 ∈ S ∧ ‖z.1 - c‖ + ‖z.2‖ < r ∧ ‖z.1 - c‖ + ‖z.2‖ < R := by
    have hz' : max ‖z.1 - c‖ ‖z.2‖ ≤ 2 * ρ := by
      simpa only [Metric.mem_closedBall,dist_eq_norm,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,
        sub_zero,c₀] using hz
    have hqr : 8 * ρ ≤ q := by dsimp [ρ]; linarith [min_le_right (min r R) q]
    have hrr : 8 * ρ ≤ r := by dsimp [ρ]; linarith [(min_le_left (min r R) q).trans (min_le_left r R)]
    have hRR : 8 * ρ ≤ R := by dsimp [ρ]; linarith [(min_le_left (min r R) q).trans (min_le_right r R)]
    have h₁ := (max_le_iff.mp hz').1
    have h₂ := (max_le_iff.mp hz').2
    exact ⟨hBall (by rw [Metric.mem_ball,dist_eq_norm]; linarith),by linarith,by linarith⟩
  have hNZ (z : E ι) (hz : z ∈ closedBall c₀ (2 * ρ)) (hx : z.2 ≠ 0) :
      relativeNewtonFibreGradient P z ≠ 0 := by
    intro he
    have hZ := hCentre z hz
    have hLow := hGrad z.1 z.2 hZ.1 hZ.2.2 hx
    change κ * monomialScale (parameterSupport P) z.2 ≤ ‖z.2‖ * ‖relativeNewtonFibreGradient P z‖ at hLow
    rw [he,norm_zero,mul_zero] at hLow
    exact (not_lt_of_ge hLow) (mul_pos hκ (parameterSupport_scale_pos P hc h hx))
  refine ⟨ρ,B,hρ,hB,fun δ hδ => ?_⟩
  let outer : ContDiffBump c₀ := ⟨ρ,2 * ρ,hρ,by linarith⟩
  let inner : ContDiffBump (0 : ι → ℂ) := ⟨δ,2 * δ,hδ,by linarith⟩
  let scale (z : E ι) := outer z * (1 - inner z.2)
  let V (z : E ι) := scale z • relativeNewtonHorizontalFibreVector P θ z
  have hscale : ContDiff ℝ 1 scale :=
    outer.contDiff.mul (contDiff_const.sub (inner.contDiff.comp contDiff_snd))
  have hSmall (z : E ι) : 0 ≤ scale z ∧ scale z ≤ 1 :=
    ⟨mul_nonneg outer.nonneg (sub_nonneg.mpr inner.le_one),
      (mul_le_of_le_one_right outer.nonneg (sub_le_self _ inner.nonneg)).trans outer.le_one⟩
  have hOuterZero (z : E ι) (hz : z ∉ closedBall c₀ (2 * ρ)) : V z = 0 := by
    have hOut : outer z = 0 :=
      outer.zero_of_le_dist (le_of_lt (lt_of_not_ge hz))
    simp [V,scale,hOut]
  have hInnerZero (z : E ι) (hz : z.2 ∈ closedBall (0 : ι → ℂ) δ) : V z = 0 := by
    have hIn : inner z.2 = 1 := inner.one_of_mem_closedBall hz
    simp [V,scale,hIn]
  refine ⟨V,?_ ,?_ ,?_ ,?_⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro z
    by_cases hz : z ∈ closedBall c₀ (2 * ρ)
    · by_cases hx : z.2 = 0
      · have hEvent : ∀ᶠ z' : E ι in 𝓝 z, z'.2 ∈ closedBall (0 : ι → ℂ) δ := by
          have hBall : ball (0 : ι → ℂ) δ ∈ 𝓝 z.2 := by rw [hx]; exact ball_mem_nhds _ hδ
          have ht : ∀ᶠ z' : E ι in 𝓝 z, z'.2 ∈ ball (0 : ι → ℂ) δ :=
            continuous_snd.continuousAt.preimage_mem_nhds hBall
          exact ht.mono fun _ hy => ball_subset_closedBall hy
        exact (contDiffAt_const (c := (0 : ι → ℂ))).congr_of_eventuallyEq
          (hEvent.mono fun z' hz' => hInnerZero z' hz')
      · exact hscale.contDiffAt.smul (relativeNewtonHorizontalFibreVector_contDiffAt P θ z (hNZ z hz hx))
    · have hEvent : ∀ᶠ z' : E ι in 𝓝 z, z' ∉ closedBall c₀ (2 * ρ) :=
        isClosed_closedBall.isOpen_compl.mem_nhds hz
      exact (contDiffAt_const (c := (0 : ι → ℂ))).congr_of_eventuallyEq
        (hEvent.mono fun z' hz' => hOuterZero z' hz')
  · exact (isCompact_closedBall c₀ (2 * ρ)).of_isClosed_subset isClosed_closure
      (closure_minimal (fun z hz => by
        by_contra hn
        exact hz (hOuterZero z hn)) isClosed_closedBall)
  · intro z
    by_cases hz : z ∈ closedBall c₀ (2 * ρ)
    · by_cases hx : z.2 = 0
      · rw [hInnerZero z (by rw [hx]; exact mem_closedBall_self hδ.le),norm_zero]
        positivity
      · have hh := hCentre z hz
        have hN := (hBound z.1 z.2 hh.1 hh.2.1 hx θ).2
        rw [show V z = scale z • relativeNewtonHorizontalFibreVector P θ z from rfl,
          norm_smul,Real.norm_eq_abs,abs_of_nonneg (hSmall z).1]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hSmall z).2).trans hN
    · rw [hOuterZero z hz,norm_zero]
      positivity
  · intro z hz hδz
    have hOut : outer z = 1 := outer.one_of_mem_closedBall hz
    have hIn : inner z.2 = 0 := inner.zero_of_le_dist (by simpa only [dist_zero_right] using hδz)
    have hz' := closedBall_subset_closedBall (show ρ ≤ 2 * ρ by linarith) hz
    have hx : z.2 ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt ((by positivity : 0 < 2 * δ).trans_le hδz))
    exact ⟨by simp [V,scale,hOut,hIn],(hCentre z hz').1,hNZ z hz' hx⟩

#print axioms exists_regularizedNewtonLift

end
end MumfordUpstream.CubicAmbientTopology
