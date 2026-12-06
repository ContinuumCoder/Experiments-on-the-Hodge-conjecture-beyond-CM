import MumfordUpstream.BoundedTranslationFlow
import MumfordUpstream.RegularizedNewtonLift
import MumfordUpstream.RelativeNewtonTrajectory

/-! On any set of initial points bounded away from the section, the
regularized flow is the exact Newton flow for a uniform time. -/

namespace MumfordUpstream.CubicAmbientTopology

open Set Metric MvPolynomial Mumford.Cubic
open scoped NNReal

noncomputable section
set_option maxHeartbeats 4200000

variable {ι : Type*} [Fintype ι]

private abbrev E (ι : Type*) := ℂ × (ι → ℂ)

/-- The local Newton flows for initial points away from the section can
be chosen on a common time interval. The equation is preserved for each
trajectory, and the normal coordinate remains nonzero. -/
theorem exists_relativeNewton_puncturedFlows
    (P : MvPolynomial ι (Polynomial ℂ)) {S : Set ℂ} (hS : IsOpen S)
    (h : ConvenientFixedNewtonFamily S P) {c : ℂ} (hc : c ∈ S) (θ : ℂ) :
    ∃ (r : ℝ≥0) (_ : 0 < r) (T : ℝ) (_ : 0 < T) (C : ℝ), 0 ≤ C ∧
      ∀ η : ℝ, 0 < η →
        ∃ Φ : C(closedBall ((c,0) : E ι) r × Icc (-T) T, E ι),
          (∀ x : closedBall ((c,0) : E ι) r, Φ (x,⟨0,by constructor <;> linarith⟩) = x.val) ∧
          ∀ (x : closedBall ((c,0) : E ι) r), η ≤ ‖x.val.2‖ →
            ∀ (t : ℝ) (ht : t ∈ Ioo (-T) T), let z := Φ (x,⟨t,⟨ht.1.le,ht.2.le⟩⟩);
              HasDerivAt (fun u => Φ (x,projIcc (-T) T (by linarith) u))
                (θ,relativeNewtonHorizontalFibreVector P θ z) t ∧
              z.1 = x.val.1 + t • θ ∧ z.1 ∈ S ∧ relativeNewtonFibreGradient P z ≠ 0 ∧ z.2 ≠ 0 ∧
              ‖z.2‖ ≤ ‖x.val.2‖ * Real.exp (C * |t|) ∧
              ‖x.val.2‖ ≤ ‖z.2‖ * Real.exp (C * |t|) ∧
              parameterPolynomialEquation P z = parameterPolynomialEquation P x.val := by
  obtain ⟨ρ,B,hρ,hB,hLift⟩ := exists_regularizedNewtonLift P hS h hc θ
  let C := B * ‖θ‖
  have hC : 0 ≤ C := mul_nonneg hB (norm_nonneg _)
  let T := ρ / (8 * (‖θ‖ + 1))
  have hT : 0 < T := by dsimp [T]; positivity
  let A := Real.exp (C * T)
  have hA : 0 < A := Real.exp_pos _
  have hA₁ : 1 ≤ A := Real.one_le_exp (mul_nonneg hC hT.le)
  let r₀ := (ρ / 4) / A
  have hr₀ : 0 < r₀ := by dsimp [r₀]; positivity
  let r : ℝ≥0 := ⟨r₀,hr₀.le⟩
  have hRad : ((r : ℝ) * A) = ρ / 4 := div_mul_cancel₀ _ hA.ne'
  have hr : (r : ℝ) ≤ ρ / 4 := by
    rw [← hRad]
    exact le_mul_of_one_le_right r.property hA₁
  have hTθ : T * ‖θ‖ ≤ ρ / 8 := by
    have hh : T * (8 * (‖θ‖ + 1)) = ρ := div_mul_cancel₀ _ (by positivity)
    nlinarith [mul_nonneg hT.le (norm_nonneg θ)]
  refine ⟨r,hr₀,T,hT,C,hC,fun η hη => ?_⟩
  let δ := (η / 4) / A
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨V,hV,hK,hNV,hAgree⟩ := hLift δ hδ
  obtain ⟨Φ,h₀,hF⟩ := compactlySupportedTranslationFlow V hV hK θ C hNV (c,0) r T hT
  refine ⟨Φ,h₀,?_⟩
  intro x hx
  have hxR : ‖x.val.1 - c‖ ≤ r ∧ ‖x.val.2‖ ≤ r := by
    simpa only [Metric.mem_closedBall,dist_eq_norm,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,
      sub_zero,max_le_iff] using x.property
  have hOn (t : ℝ) (ht : t ∈ Ioo (-T) T) :
      let z := Φ (x,⟨t,⟨ht.1.le,ht.2.le⟩⟩);
      z ∈ closedBall (c,0) ρ ∧ 2 * δ ≤ ‖z.2‖ := by
    intro z
    obtain ⟨_,hbase,hUp,hDown⟩ := hF x t ht
    have ht' : |t| ≤ T := abs_le.mpr ⟨ht.1.le,ht.2.le⟩
    have he : Real.exp (C * |t|) ≤ A := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht' hC)
    have hz₂ : ‖z.2‖ ≤ ρ / 4 :=
      ((hUp.trans (mul_le_mul hxR.2 he (Real.exp_pos _).le r.property))).trans_eq hRad
    have hz₁ : ‖z.1 - c‖ ≤ ρ / 2 := by
      rw [hbase,show x.val.1 + t • θ - c = (x.val.1 - c) + t • θ by abel]
      calc
        _ ≤ ‖x.val.1 - c‖ + ‖t • θ‖ := norm_add_le _ _
        _ ≤ ρ / 4 + ρ / 8 := by
          rw [norm_smul,Real.norm_eq_abs]
          exact add_le_add (hxR.1.trans hr)
            ((mul_le_mul_of_nonneg_right ht' (norm_nonneg θ)).trans hTθ)
        _ ≤ _ := by linarith
    have hLower : η ≤ ‖z.2‖ * A :=
      hx.trans (hDown.trans (mul_le_mul_of_nonneg_left he (norm_nonneg _)))
    refine ⟨?_,?_⟩
    · rw [Metric.mem_closedBall,dist_eq_norm,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_zero,max_le_iff]
      exact ⟨hz₁.trans (by linarith),hz₂.trans (by linarith)⟩
    · have hη' : η / A ≤ ‖z.2‖ := (div_le_iff₀ hA).2 hLower
      dsimp [δ]
      calc
        _ ≤ η / A := by field_simp; linarith
        _ ≤ _ := hη'
  let γ (u : ℝ) := Φ (x,projIcc (-T) T (by linarith) u)
  have hEval (t : ℝ) (ht : t ∈ Ioo (-T) T) :
      γ t = Φ (x,⟨t,⟨ht.1.le,ht.2.le⟩⟩) := by
    dsimp only [γ]
    rw [projIcc_of_mem _ ⟨ht.1.le,ht.2.le⟩]
  have hG (t : ℝ) (ht : t ∈ Ioo (-T) T) : relativeNewtonFibreGradient P (γ t) ≠ 0 := by
    rw [hEval t ht]
    exact (hAgree _ (hOn t ht).1 (hOn t ht).2).2.2
  have hD (t : ℝ) (ht : t ∈ Ioo (-T) T) :
      HasDerivAt γ (θ,relativeNewtonHorizontalFibreVector P θ (γ t)) t := by
    rw [hEval t ht]
    exact (hF x t ht).1.congr_deriv (congrArg (fun v => (θ,v))
      (hAgree _ (hOn t ht).1 (hOn t ht).2).1)
  have h0 : 0 ∈ Ioo (-T) T := ⟨by linarith,hT⟩
  have hEq := relativeNewton_trajectory_preserves_equation P θ γ h0 hD hG
  intro t ht z
  obtain ⟨hZ,hN⟩ := hOn t ht
  have hn : z.2 ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt ((by positivity : 0 < 2 * δ).trans_le hN))
  have he := (hEq t ht).2
  rw [hEval t ht,hEval 0 h0,h₀] at he
  have hd := hD t ht
  rw [hEval t ht] at hd
  exact ⟨hd,(hF x t ht).2.1,(hAgree z hZ hN).2.1,(hAgree z hZ hN).2.2,hn,
    (hF x t ht).2.2.1,(hF x t ht).2.2.2,he⟩

#print axioms exists_relativeNewton_puncturedFlows

end
end MumfordUpstream.CubicAmbientTopology
