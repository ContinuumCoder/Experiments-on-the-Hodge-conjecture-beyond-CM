import Mathlib.Analysis.ODE.Gronwall

/-! A linear bound on the normal velocity keeps a trajectory away
from the marked section in both time directions. -/

namespace Mumford.Cubic

open Set

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem normalCurve_exponential_bound_forward (f f' : ℝ → E) (a b K : ℝ)
    (hCont : ContinuousOn f (Icc a b)) (hDeriv : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t)
    (hBound : ∀ t ∈ Icc a b, ‖f' t‖ ≤ K * ‖f t‖)
    (t : ℝ) (ht : t ∈ Icc a b) :
    ‖f t‖ ≤ ‖f a‖ * Real.exp (K * (t - a)) := by
  have h := norm_le_gronwallBound_of_norm_deriv_right_le hCont
    (fun u hu => (hDeriv u (Ico_subset_Icc_self hu)).hasDerivWithinAt) (δ := ‖f a‖) (K := K)
    le_rfl (ε := 0) (fun u hu => by simpa using hBound u (Ico_subset_Icc_self hu)) t ht
  simpa only [gronwallBound_ε0] using h

/-- Both endpoint norms of a curve with controlled normal velocity
are bounded in terms of the other. -/
theorem normalCurve_exponential_bounds (f f' : ℝ → E) {a b K : ℝ} (hab : a ≤ b)
    (hCont : ContinuousOn f (Icc a b)) (hDeriv : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t)
    (hBound : ∀ t ∈ Icc a b, ‖f' t‖ ≤ K * ‖f t‖) :
    ‖f b‖ ≤ ‖f a‖ * Real.exp (K * (b - a)) ∧
    ‖f a‖ ≤ ‖f b‖ * Real.exp (K * (b - a)) := by
  refine ⟨normalCurve_exponential_bound_forward f f' a b K hCont hDeriv hBound b ⟨hab,le_rfl⟩,?_⟩
  let rev (t : ℝ) := a + b - t
  have hRev : MapsTo rev (Icc a b) (Icc a b) := by
    intro t ht
    constructor <;> dsimp [rev] <;> linarith [ht.1,ht.2]
  have hR : Continuous rev := continuous_const.sub continuous_id
  have hC : ContinuousOn (f ∘ rev) (Icc a b) := hCont.comp hR.continuousOn hRev
  have hD (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt (f ∘ rev) (-f' (rev t)) t := by
    have hder : HasDerivAt rev (-1) t := by
      simpa only [rev,Pi.sub_def,id_eq,zero_sub] using (hasDerivAt_const t (a + b)).sub (hasDerivAt_id t)
    simpa only [neg_smul,one_smul] using (hDeriv (rev t) (hRev ht)).scomp t hder
  have hB (t : ℝ) (ht : t ∈ Icc a b) : ‖-f' (rev t)‖ ≤ K * ‖(f ∘ rev) t‖ := by
    rw [norm_neg,Function.comp_apply]
    exact hBound (rev t) (hRev ht)
  have hh := normalCurve_exponential_bound_forward (f ∘ rev) (fun t => -f' (rev t))
    a b K hC hD hB b ⟨hab,le_rfl⟩
  simpa [rev,add_comm a b] using hh

theorem normalCurve_ne_zero_at_endpoint (f f' : ℝ → E) {a b K : ℝ} (hab : a ≤ b)
    (hCont : ContinuousOn f (Icc a b)) (hDeriv : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t)
    (hBound : ∀ t ∈ Icc a b, ‖f' t‖ ≤ K * ‖f t‖) (ha : f a ≠ 0) : f b ≠ 0 := by
  intro hb
  have h := (normalCurve_exponential_bounds f f' hab hCont hDeriv hBound).2
  rw [hb,norm_zero,zero_mul] at h
  exact ha (norm_le_zero_iff.mp h)

#print axioms normalCurve_exponential_bounds
#print axioms normalCurve_ne_zero_at_endpoint

end
end Mumford.Cubic
