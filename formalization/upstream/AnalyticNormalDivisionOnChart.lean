import MumfordUpstream.HolomorphicNormalAnalyticPrimitive
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! Normal division extends over the whole open chart by assigning the
normal derivative on the zero section. -/

namespace MumfordUpstream.LogarithmicMeridian

open Filter TopologicalSpace
open scoped Topology

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
  [CompleteSpace F]

def chartNormalQuotient (f : E × ℂ → F) (z : E × ℂ) : F :=
  if z.2 = 0 then fderiv ℂ f z (0,1) else z.2⁻¹ • f z

omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [CompleteSpace F] in
private theorem chartNormalQuotient_eq_of_local (f b : E × ℂ → F) (z : E × ℂ)
    (hb : DifferentiableAt ℂ b z) (he : ∀ᶠ w : E × ℂ in 𝓝 z, f w = w.2 • b w) :
    chartNormalQuotient f z = b z := by
  by_cases hz : z.2 = 0
  · rw [chartNormalQuotient, ite_eq_left hz]
    let p := ContinuousLinearMap.snd ℂ E ℂ
    have he' : f =ᶠ[𝓝 z] (fun w : E × ℂ => p w • b w) := he
    rw [he'.fderiv_eq, fderiv_fun_smul p.differentiableAt hb, p.fderiv]
    change (z.2 • fderiv ℂ b z + p.smulRight (b z)) (0,1) = b z
    simp [hz,p]
  · rw [chartNormalQuotient, ite_eq_right hz, he.self_of_nhds, smul_smul, inv_mul_cancel₀ hz, one_smul]

/-- A holomorphic function valued in a finite coefficient space that
vanishes on the whole zero section is divisible on the entire chart. -/
theorem analyticOnNhd_chartNormalQuotient (V : Opens (E × ℂ)) (f : E × ℂ → F)
    (hf : AnalyticOnNhd ℂ f V) (hz : ∀ x : E, (x,(0 : ℂ)) ∈ V → f (x,0) = 0) :
    AnalyticOnNhd ℂ (chartNormalQuotient f) V ∧
      ∀ z ∈ V, f z = z.2 • chartNormalQuotient f z := by
  constructor
  · rintro ⟨x,t⟩ hxt
    by_cases ht : t = 0
    · subst t
      have hs : ∀ᶠ y in 𝓝 x, f (y,0) = 0 :=
        ((V.isOpen.preimage (continuous_id.prodMk continuous_const)).eventually_mem hxt).mono
          (fun _ hy => hz _ hy)
      obtain ⟨b,hb,he⟩ := exists_analytic_normalQuotient x f (hf _ hxt) (Germ.coe_eq.mpr hs)
      apply hb.congr
      filter_upwards [hb.eventually_analyticAt, he.eventually_nhds] with z hbz hez
      exact (chartNormalQuotient_eq_of_local f b z hbz.differentiableAt hez).symm
    · apply ((analyticAt_snd.inv ht).smul (hf _ hxt)).congr
      have hN : IsOpen {z : E × ℂ | z.2 ≠ 0} :=
        isClosed_singleton.isOpen_compl.preimage continuous_snd
      filter_upwards [hN.eventually_mem ht] with z hz'
      exact (ite_eq_right hz').symm
  · rintro ⟨x,t⟩ hxt
    by_cases ht : t = 0
    · subst t
      rw [hz x hxt,zero_smul]
    · rw [chartNormalQuotient, ite_eq_right ht, smul_smul, mul_inv_cancel₀ ht, one_smul]

#print axioms analyticOnNhd_chartNormalQuotient

end
end MumfordUpstream.LogarithmicMeridian
