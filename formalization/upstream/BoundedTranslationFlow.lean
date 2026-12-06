import MumfordUpstream.BoundedLipschitzFlow
import MumfordUpstream.NormalVelocityFlowBounds

/-! A regularized horizontal flow translates the base and has
two-sided exponential control in the normal coordinates. -/

namespace Mumford.Cubic

open Set Metric
open scoped NNReal

noncomputable section
set_option maxHeartbeats 2900000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- A trajectory with fixed base velocity has the stated base coordinate. -/
theorem trajectory_base_translation (γ : ℝ → ℂ × E) (w : ℝ → E) (θ : ℂ)
    {a b u : ℝ} (hu : u ∈ Ioo a b)
    (hD : ∀ t ∈ Ioo a b, HasDerivAt γ (θ,w t) t) :
    ∀ t ∈ Ioo a b, (γ t).1 = (γ u).1 + (t - u) • θ := by
  let p (t : ℝ) := (γ t).1
  let q (t : ℝ) := (γ u).1 + (t - u) • θ
  have hp (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt p θ t :=
    ((ContinuousLinearMap.fst ℝ ℂ E).hasFDerivAt.comp_hasDerivAt t (hD t ht))
  have hq (t : ℝ) : HasDerivAt q θ t := by
    have h := ((hasDerivAt_id t).sub_const u).smul_const θ
    simpa only [q,id_eq,one_smul] using h.const_add (γ u).1
  exact isOpen_Ioo.eqOn_of_deriv_eq (convex_Ioo a b).isPreconnected
    (fun t ht => (hp t ht).differentiableAt.differentiableWithinAt)
    (fun t _ => (hq t).differentiableAt.differentiableWithinAt)
    (fun t ht => ((hp t ht).deriv).trans ((hq t).deriv).symm)
    hu (by change (γ u).1 = (γ u).1 + ((u - u) : ℝ) • θ; simp)

/-- The jointly continuous solutions for a cutoff vertical field preserve
the prescribed base motion and are uniformly controlled in both time
directions. -/
theorem compactlySupportedTranslationFlow
    (V : ℂ × E → E) (hV : ContDiff ℝ 1 V) (hK : HasCompactSupport V)
    (θ : ℂ) (C : ℝ) (hC : ∀ x, ‖V x‖ ≤ C * ‖x.2‖)
    (x₀ : ℂ × E) (r : ℝ≥0) (T : ℝ) (hT : 0 < T) :
    ∃ Φ : C(closedBall x₀ r × Icc (-T) T,ℂ × E),
      (∀ x : closedBall x₀ r, Φ (x,⟨0,by constructor <;> linarith⟩) = x.val) ∧
      ∀ (x : closedBall x₀ r) (t : ℝ) (ht : t ∈ Ioo (-T) T),
        let z := Φ (x,⟨t,⟨ht.1.le,ht.2.le⟩⟩)
        HasDerivAt (fun u => Φ (x,projIcc (-T) T (by linarith) u)) (θ,V z) t ∧
        z.1 = x.val.1 + t • θ ∧
        ‖z.2‖ ≤ ‖x.val.2‖ * Real.exp (C * |t|) ∧
        ‖x.val.2‖ ≤ ‖z.2‖ * Real.exp (C * |t|) := by
  obtain ⟨L,K,hL,hLip⟩ := compactSupport_boundedLipschitz V hV hK
  let W (z : ℂ × E) := (θ,V z)
  have hW : LipschitzWith K W := LipschitzWith.of_dist_le_mul fun x y => by
    rw [show dist (W x) (W y) = dist (V x) (V y) by simp [W,Prod.dist_eq]]
    exact hLip.dist_le_mul _ _
  let L' : ℝ≥0 := ⟨‖θ‖,norm_nonneg _⟩ + L
  have hL' (z : ℂ × E) : ‖W z‖ ≤ (L' : ℝ) := by
    change max ‖θ‖ ‖V z‖ ≤ (L' : ℝ)
    change max ‖θ‖ ‖V z‖ ≤ ‖θ‖ + (L : ℝ)
    exact max_le (le_add_of_nonneg_right L.property)
      ((hL z).trans (le_add_of_nonneg_left (norm_nonneg _)))
  obtain ⟨Φ,h₀,hDeriv⟩ := boundedLipschitz_autonomousFlow W x₀ r T hT L' K hL' hW
  refine ⟨Φ,h₀,?_⟩
  intro x t ht
  let γ (u : ℝ) := Φ (x,projIcc (-T) T (by linarith) u)
  have hγ (u : ℝ) (hu : u ∈ Ioo (-T) T) :
      HasDerivAt γ (θ,V (γ u)) u := by
    have hh : projIcc (-T) T (by linarith) u = ⟨u,⟨hu.1.le,hu.2.le⟩⟩ :=
      projIcc_of_mem _ ⟨hu.1.le,hu.2.le⟩
    simpa only [γ,hh,W] using hDeriv x u hu
  have h0 : 0 ∈ Ioo (-T) T := ⟨by linarith,hT⟩
  have hγ₀ : γ 0 = x.val := by
    dsimp only [γ]
    rw [projIcc_of_mem _ ⟨h0.1.le,h0.2.le⟩,h₀]
  have hγt : γ t = Φ (x,⟨t,⟨ht.1.le,ht.2.le⟩⟩) := by
    dsimp only [γ]
    rw [projIcc_of_mem _ ⟨ht.1.le,ht.2.le⟩]
  have hBase := trajectory_base_translation γ (fun u => V (γ u)) θ h0 hγ t ht
  rw [hγ₀,sub_zero,hγt] at hBase
  refine ⟨hDeriv x t ht,hBase,?_⟩
  let y (u : ℝ) := (γ u).2
  have hY (u : ℝ) (hu : u ∈ Ioo (-T) T) : HasDerivAt y (V (γ u)) u :=
    ((ContinuousLinearMap.snd ℝ ℂ E).hasFDerivAt.comp_hasDerivAt u (hγ u hu))
  have hYe {a b : ℝ} (hab : a ≤ b) (hI : Icc a b ⊆ Ioo (-T) T) :
      ‖y b‖ ≤ ‖y a‖ * Real.exp (C * (b - a)) ∧ ‖y a‖ ≤ ‖y b‖ * Real.exp (C * (b - a)) :=
    normalCurve_exponential_bounds y (V ∘ γ) hab
      (fun u hu => (hY u (hI hu)).continuousAt.continuousWithinAt)
      (fun u hu => hY u (hI hu)) (fun u _ => hC (γ u))
  by_cases hSign : 0 ≤ t
  · have hh := hYe hSign (fun u hu => ⟨h0.1.trans_le hu.1,hu.2.trans_lt ht.2⟩)
    simpa only [y,hγt,hγ₀,sub_zero,abs_of_nonneg hSign] using hh
  · have hNeg : t ≤ 0 := le_of_not_ge hSign
    have hh := hYe hNeg (fun u hu => ⟨ht.1.trans_le hu.1,hu.2.trans_lt h0.2⟩)
    simpa only [y,hγt,hγ₀,zero_sub,abs_of_nonpos hNeg] using And.comm.mp hh

#print axioms trajectory_base_translation
#print axioms compactlySupportedTranslationFlow

end
end Mumford.Cubic
