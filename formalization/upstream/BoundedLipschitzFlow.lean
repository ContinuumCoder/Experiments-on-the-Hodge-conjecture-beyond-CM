import MumfordUpstream.AutonomousLocalFlow

/-! A bounded Lipschitz field has a jointly continuous flow on any
prescribed finite time interval and any closed ball of initial values. -/

namespace Mumford.Cubic

open Set Metric
open scoped NNReal

noncomputable section
set_option maxHeartbeats 2300000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem boundedLipschitz_autonomousFlow
    (f : E → E) (x₀ : E) (r : ℝ≥0) (T : ℝ) (hT : 0 < T)
    (L K : ℝ≥0) (hL : ∀ x : E, ‖f x‖ ≤ (L : ℝ)) (hK : LipschitzWith K f) :
    ∃ Φ : C(closedBall x₀ r × Icc (-T) T,E),
      (∀ x : closedBall x₀ r, Φ (x,⟨0,by constructor <;> linarith⟩) = x.val) ∧
      ∀ (x : closedBall x₀ r) (t : ℝ) (ht : t ∈ Ioo (-T) T),
        HasDerivAt (fun u => Φ (x,projIcc (-T) T (by linarith) u))
          (f (Φ (x, ⟨t,⟨ht.1.le,ht.2.le⟩⟩))) t := by
  let a : ℝ≥0 := r + L * ⟨T,hT.le⟩
  let t₀ : Icc (-T) T := ⟨0,by constructor <;> linarith⟩
  have hP : IsPicardLindelof (fun (_ : ℝ) => f) t₀ x₀ a r L K := by
    apply IsPicardLindelof.of_time_independent (fun x _ => hL x) (hK.lipschitzOnWith)
    simp [a,t₀,NNReal.coe_add]
    exact le_rfl
  exact picardContinuousFamily (fun (_ : ℝ) => f) t₀ x₀ hP

omit [CompleteSpace E] in
/-- Compact support of a continuously differentiable function bounds
its derivative and gives a global Lipschitz constant. -/
theorem compactSupport_boundedLipschitz
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (V : E → F) (hV : ContDiff ℝ 1 V) (hK : HasCompactSupport V) :
    ∃ L K : ℝ≥0, (∀ x : E, ‖V x‖ ≤ (L : ℝ)) ∧ LipschitzWith K V := by
  obtain ⟨L,hL⟩ := hV.continuous.bounded_above_of_compact_support hK
  obtain ⟨K,hD⟩ := (hV.continuous_fderiv (by norm_num)).bounded_above_of_compact_support (hK.fderiv ℝ)
  refine ⟨⟨max L 0,le_max_right _ _⟩,⟨max K 0,le_max_right _ _⟩,
    fun x => (hL x).trans (le_max_left _ _),?_⟩
  apply lipschitzWith_of_nnnorm_fderiv_le (hV.differentiable (by norm_num))
  intro x
  exact_mod_cast (hD x).trans (le_max_left K 0)

#print axioms boundedLipschitz_autonomousFlow
#print axioms compactSupport_boundedLipschitz

end
end Mumford.Cubic
