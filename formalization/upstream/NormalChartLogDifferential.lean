import MumfordUpstream.NormalChartAnalyticLogForms

/-! The logarithmic differential and the signed residue map in actual
normal coordinates. -/

namespace MumfordUpstream.LogarithmicMeridian

open Filter ContinuousAlternatingMap
open scoped Topology

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 150000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

private abbrev Tangential (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (n : ℕ) :=
  E [⋀^Fin n]→L[ℂ] ℂ

/-- The actual tangential exterior derivative, keeping the normal
coordinate fixed. -/
def tangentialExtDeriv {n : ℕ} (a : E × ℂ → Tangential E n) (z : E × ℂ) :
    Tangential E (n+1) :=
  extDeriv (fun x : E => a (x,z.2)) z.1

/-- The normal coefficient of the logarithmic exterior derivative. -/
def logarithmicNormalDifferential {n : ℕ} (a : E × ℂ → Tangential E (n+1))
    (b : E × ℂ → Tangential E n) (z : E × ℂ) : Tangential E (n+1) :=
  z.2 • fderiv ℂ a z (0,1) - tangentialExtDeriv b z

theorem tangentialExtDeriv_analyticAt {n : ℕ} {a : E × ℂ → Tangential E n}
    {z : E × ℂ} (ha : AnalyticAt ℂ a z) :
    AnalyticAt ℂ (tangentialExtDeriv a) z := by
  let H (w : E × ℂ) := ambientHorizontalExtension (a w)
  let Q : ((E × ℂ) →L[ℂ] ((E × ℂ) [⋀^Fin n]→L[ℂ] ℂ)) →L[ℂ]
      ((E × ℂ) [⋀^Fin (n+1)]→L[ℂ] ℂ) :=
    ContinuousAlternatingMap.alternatizeUncurryFinCLM (n := n) ℂ (E × ℂ) ℂ
  let T : ((E × ℂ) [⋀^Fin (n+1)]→L[ℂ] ℂ) →L[ℂ] Tangential E (n+1) :=
    ContinuousAlternatingMap.compContinuousLinearMapCLM (ContinuousLinearMap.inl ℂ E ℂ)
  have hH : AnalyticAt ℂ H z := ambientHorizontalExtension_analyticAt ha
  have hD : AnalyticAt ℂ (extDeriv H) z := by
    have hQA : AnalyticAt ℂ (Q ∘ fderiv ℂ H) z :=
      (Q.analyticAt (fderiv ℂ H z)).comp hH.fderiv
    apply hQA.congr
    exact Eventually.of_forall fun w => by
      change Q (fderiv ℂ H w) = extDeriv H w
      exact ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply (fderiv ℂ H w)
  apply ((T.analyticAt (extDeriv H z)).comp hD).congr
  filter_upwards [hH.eventually_analyticAt] with w hw
  change ambientTangentialCoefficient (extDeriv H w) = _
  rw [ambientTangentialCoefficient_extDeriv H w hw.differentiableAt]
  simp only [H,ambientTangentialCoefficient_horizontalExtension,tangentialExtDeriv]

theorem logarithmicNormalDifferential_analyticAt {n : ℕ}
    {a : E × ℂ → Tangential E (n+1)} {b : E × ℂ → Tangential E n}
    {z : E × ℂ} (ha : AnalyticAt ℂ a z) (hb : AnalyticAt ℂ b z) :
    AnalyticAt ℂ (logarithmicNormalDifferential a b) z := by
  let C : ((E × ℂ) →L[ℂ] Tangential E (n+1)) →L[ℂ] Tangential E (n+1) :=
    ContinuousLinearMap.apply ℂ (Tangential E (n+1)) ((0,1):E × ℂ)
  have hD : AnalyticAt ℂ (fun z => fderiv ℂ a z (0,1)) z :=
    ((C.analyticAt (fderiv ℂ a z)).comp ha.fderiv).congr
      (Eventually.of_forall fun _ => rfl)
  exact (analyticAt_snd.smul hD).sub (tangentialExtDeriv_analyticAt hb)

/-- Restricting the logarithmic differential to the divisor is the
negative of the ordinary exterior derivative of the residue. -/
theorem logarithmicNormalDifferential_residue {n : ℕ}
    (a : E × ℂ → Tangential E (n+1)) (b : E × ℂ → Tangential E n) (x : E) :
    restrictNormalGerm x
      (logarithmicNormalDifferential a b : Germ (𝓝 (x,(0 : ℂ))) (Tangential E (n+1))) =
      ((fun y => -extDeriv (fun t : E => b (t,0)) y) : Germ (𝓝 x) (Tangential E (n+1))) := by
  apply Germ.coe_eq.mpr
  exact Eventually.of_forall fun y => by
    change (0 : ℂ) • fderiv ℂ a (y,0) (0,1) - extDeriv (fun t : E => b (t,0)) y = _
    have hz := zero_smul ℂ (fderiv ℂ a (y,0) (0,1) : Tangential E (n+1))
    rw [hz,zero_sub]

#print axioms tangentialExtDeriv_analyticAt
#print axioms logarithmicNormalDifferential_analyticAt
#print axioms logarithmicNormalDifferential_residue

end
end MumfordUpstream.LogarithmicMeridian
