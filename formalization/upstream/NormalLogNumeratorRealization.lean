import MumfordUpstream.NormalChartLogGermPoincare

/-! A genuine normal numerator whose tangential restriction vanishes
defines an analytic logarithmic form, away from any other boundary. -/

namespace MumfordUpstream.LogarithmicMeridian

open Filter ContinuousAlternatingMap TopologicalSpace
open scoped Topology

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

private abbrev F (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (n : ℕ) :=
  E [⋀^Fin n]→L[ℂ] ℂ

theorem ambientTangentialCoefficient_analyticAt {n : ℕ} {W : E × ℂ → F (E × ℂ) n}
    {z : E × ℂ} (hW : AnalyticAt ℂ W z) :
    AnalyticAt ℂ (fun w => ambientTangentialCoefficient (W w)) z := by
  let L : F (E × ℂ) n →L[ℂ] F E n := ContinuousAlternatingMap.compContinuousLinearMapCLM
    (ContinuousLinearMap.inl ℂ E ℂ)
  exact ((L.analyticAt (W z)).comp hW).congr (Eventually.of_forall fun _ => rfl)

theorem ambientNormalCoefficient_analyticAt {n : ℕ} {W : E × ℂ → F (E × ℂ) (n+1)}
    {z : E × ℂ} (hW : AnalyticAt ℂ W z) :
    AnalyticAt ℂ (fun w => ambientNormalCoefficient (W w)) z := by
  let L : F (E × ℂ) (n+1) →L[ℂ] ((E × ℂ) →L[ℂ] F (E × ℂ) n) :=
    ContinuousAlternatingMap.curryLeftLI.toContinuousLinearMap
  let ev : ((E × ℂ) →L[ℂ] F (E × ℂ) n) →L[ℂ] F (E × ℂ) n :=
    ContinuousLinearMap.apply ℂ (F (E × ℂ) n) ((0,1) : E × ℂ)
  let R : F (E × ℂ) n →L[ℂ] F E n := ContinuousAlternatingMap.compContinuousLinearMapCLM
    (ContinuousLinearMap.inl ℂ E ℂ)
  let A := R.comp (ev.comp L)
  exact ((A.analyticAt (W z)).comp hW).congr (Eventually.of_forall fun _ => rfl)

variable [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E]

/-- If the numerator has zero tangential restriction on the strict divisor,
its fraction is an actual logarithmic form, and the second coefficient is
the literal normal contraction divided by the same auxiliary unit. -/
theorem exists_logarithmicCoefficients_of_numerator (n : ℕ) (x : E)
    (W : E × ℂ → F (E × ℂ) (n+1)) (t : E × ℂ → ℂ)
    (hW : AnalyticAt ℂ W (x,0)) (ht : AnalyticAt ℂ t (x,0)) (ht₀ : t (x,0) ≠ 0)
    (hvan : ∀ᶠ y in 𝓝 x, ambientTangentialCoefficient (W (y,0)) = 0) :
    ∃ a : E × ℂ → F E (n+1), AnalyticAt ℂ a (x,0) ∧
      AnalyticAt ℂ (fun z => (t z)⁻¹ • ambientNormalCoefficient (W z)) (x,0) ∧
      ∀ᶠ z : E × ℂ in 𝓝 (x,(0:ℂ)), z.2 ≠ 0 →
        (z.2 * t z)⁻¹ • W z = logarithmicFormOfCoefficients a
          (fun w => (t w)⁻¹ • ambientNormalCoefficient (W w)) z := by
  let A (z : E × ℂ) := ambientTangentialCoefficient (W z)
  have hA : AnalyticAt ℂ A (x,0) := ambientTangentialCoefficient_analyticAt hW
  have hAz : restrictNormalGerm x (A : Germ (𝓝 (x,(0:ℂ))) (F E (n+1))) = 0 :=
    Germ.coe_eq.mpr hvan
  obtain ⟨Q,hQ,hAQ⟩ := exists_analytic_normalQuotient x A hA hAz
  let a (z : E × ℂ) := (t z)⁻¹ • Q z
  let b (z : E × ℂ) := (t z)⁻¹ • ambientNormalCoefficient (W z)
  have ha : AnalyticAt ℂ a (x,0) := (ht.inv ht₀).smul hQ
  have hb : AnalyticAt ℂ b (x,0) := (ht.inv ht₀).smul (ambientNormalCoefficient_analyticAt hW)
  refine ⟨a,ha,hb,?_⟩
  filter_upwards [hAQ] with z hz
  intro hw
  apply puncturedNormalCoefficient_ext hw
  · rw [logarithmicFormOfCoefficients_tangential]
    change (z.2 * t z)⁻¹ • A z = (t z)⁻¹ • Q z
    rw [hz,smul_smul,mul_inv_rev,mul_assoc,inv_mul_cancel₀ hw,mul_one]
  · rw [logarithmicFormOfCoefficients_normal,smul_smul,mul_inv_cancel₀ hw,one_smul]
    exact logarithmicNormalCoefficient_cancel_equation W t hw

#print axioms exists_logarithmicCoefficients_of_numerator

end
end MumfordUpstream.LogarithmicMeridian
