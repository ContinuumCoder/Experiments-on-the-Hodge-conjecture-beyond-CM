import MumfordUpstream.NormalChartLogGermPoincare

/-! Equality and closedness of the intrinsic holomorphic differential on
the complement in terms of its analytic logarithmic coefficients. -/

namespace MumfordUpstream.LogarithmicMeridian

open Filter ContinuousAlternatingMap TopologicalSpace
open scoped Topology

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

private abbrev Form (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (n : ℕ) :=
  E [⋀^Fin n]→L[ℂ] ℂ

/-- Exterior differentiation preserves the logarithmic coefficient class,
with the genuine local differential on the punctured open. -/
theorem extDeriv_logarithmicFormOfCoefficients {n : ℕ}
    {a : E × ℂ → Form E (n+1)} {b : E × ℂ → Form E n}
    {z : E × ℂ} (hz : z.2 ≠ 0) (ha : AnalyticAt ℂ a z) (hb : AnalyticAt ℂ b z) :
    extDeriv (logarithmicFormOfCoefficients a b) z =
      logarithmicFormOfCoefficients (tangentialExtDeriv a) (logarithmicNormalDifferential a b) z := by
  apply puncturedNormalCoefficient_ext hz
  · rw [logarithmicFormOfCoefficients_tangential]
    exact (logarithmicFormOfCoefficients_extDeriv hz ha hb).1
  · rw [logarithmicFormOfCoefficients_normal,smul_smul,mul_inv_cancel₀ hz,one_smul]
    exact (logarithmicFormOfCoefficients_extDeriv hz ha hb).2

/-- The coefficient equations hold at a point of the divisor as well as
away from it if the genuine holomorphic form is closed off the divisor. -/
theorem logarithmicCoefficients_closed_of_punctured_extDeriv_zero {n : ℕ}
    (U : Opens (E × ℂ)) (a : E × ℂ → Form E (n+1)) (b : E × ℂ → Form E n)
    (ha : AnalyticOnNhd ℂ a U) (hb : AnalyticOnNhd ℂ b U)
    (hD : ∀ z ∈ U, z.2 ≠ 0 → extDeriv (logarithmicFormOfCoefficients a b) z = 0)
    (z : E × ℂ) (hz : z ∈ U) :
    tangentialExtDeriv a z = 0 ∧ logarithmicNormalDifferential a b z = 0 := by
  let D : Set (E × ℂ) := Set.univ ×ˢ ({0}ᶜ : Set ℂ)
  have hDense : Dense D := dense_univ.prod (dense_compl_singleton 0)
  let H (z : E × ℂ) := (tangentialExtDeriv a z, logarithmicNormalDifferential a b z)
  have hCont : ContinuousAt H z := (tangentialExtDeriv_analyticAt (ha z hz)).continuousAt.prodMk
    (logarithmicNormalDifferential_analyticAt (ha z hz) (hb z hz)).continuousAt
  have hNull : Set.MapsTo H ((U : Set (E × ℂ)) ∩ D) ({0} : Set (Form E (n+2) × Form E (n+1))) := by
    intro w hw
    have hw₂ : w.2 ≠ 0 := hw.2.2
    have hd := hD w hw.1 hw₂
    have hc := logarithmicFormOfCoefficients_extDeriv hw₂ (ha w hw.1) (hb w hw.1)
    dsimp only at hc
    rw [hd] at hc
    have ht : ambientTangentialCoefficient (0 : Form (E × ℂ) (n+2)) = 0 := by ext v; rfl
    have hv : ambientNormalCoefficient (0 : Form (E × ℂ) (n+2)) = 0 := by ext v; rfl
    rw [ht,hv] at hc
    have hzv : w.2 • (0 : Form E (n+1)) = 0 := by
      ext v
      exact mul_zero w.2
    exact Set.mem_singleton_iff.mpr (Prod.ext hc.1.symm (hc.2.symm.trans hzv))
  have hIn := hCont.continuousWithinAt.mem_closure
    (hDense.open_subset_closure_inter U.isOpen hz) hNull
  have hH : H z = 0 := by simpa only [closure_singleton,Set.mem_singleton_iff] using hIn
  exact ⟨congrArg Prod.fst hH,congrArg Prod.snd hH⟩

#print axioms extDeriv_logarithmicFormOfCoefficients
#print axioms logarithmicCoefficients_closed_of_punctured_extDeriv_zero

end
end MumfordUpstream.LogarithmicMeridian
