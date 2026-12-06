import MumfordUpstream.AutonomousFlowRestriction
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic

/-! A local tangent field on a linear slice has a flow in that slice. -/

namespace Mumford.Cubic

open Function Set
open scoped Topology

noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem exists_linearLevelFlow
    (d : E →L[ℝ] F) (j : F →L[ℝ] E) (hj : ∀ a, d (j a) = a)
    (b : E →L[ℝ] ℂ) (θ : ℂ) (v : E → E)
    {x₀ : E} (hv : ContDiffAt ℝ 1 v x₀) {U : Set E} (hU : IsOpen U) (hx : x₀ ∈ U)
    (hTan : ∀ x ∈ U, d x = 0 → d (v x) = 0 ∧ b (v x) = θ) :
    ∃ (V : Set E) (_ : IsOpen V) (_ : x₀ ∈ V) (T : ℝ) (_ : 0 < T) (Φ : V → ℝ → E),
      Continuous (fun p : V × ℝ => Φ p.1 p.2) ∧
      (∀ x : V, Φ x 0 = x.val) ∧
      ∀ (x : V) (_ : d x.val = 0) (t : ℝ) (_ : t ∈ Ioo (-T) T),
        Φ x t ∈ U ∧ d (Φ x t) = 0 ∧ b (Φ x t) = b x.val + t • θ ∧
        HasDerivAt (Φ x) (v (Φ x t)) t := by
  let L := (ContinuousLinearMap.id ℝ E) - j.comp d
  let F := L ∘ v
  have hF : ContDiffAt ℝ 1 F x₀ := L.contDiff.contDiffAt.comp x₀ hv
  have hDL (x : E) : d (L x) = 0 := by
    simp only [L,ContinuousLinearMap.sub_apply,ContinuousLinearMap.id_apply,
      ContinuousLinearMap.comp_apply,map_sub,hj,sub_self]
  obtain ⟨V,hV,hxV,T,hT,Φ,hΦ,hInit,hFlow⟩ := autonomousLocalFlow_continuous_restricted F hF hU hx
  refine ⟨V,hV,hxV,T,hT,Φ,hΦ,hInit,?_⟩
  intro x hx0 t ht
  have h0 : (0 : ℝ) ∈ Ioo (-T) T := ⟨by linarith,hT⟩
  have hD (s : ℝ) (hs : s ∈ Ioo (-T) T) : HasDerivAt (d ∘ Φ x) 0 s := by
    have h := d.hasFDerivAt.comp_hasDerivAt s (hFlow x s hs).2
    change HasDerivAt (d ∘ Φ x) (d (L (v (Φ x s)))) s at h
    rwa [hDL] at h
  have hL (s : ℝ) (hs : s ∈ Ioo (-T) T) : d (Φ x s) = 0 := by
    have h := isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo (-T) T).isPreconnected
      (fun u hu => (hD u hu).differentiableAt.differentiableWithinAt)
      (fun u hu => (hD u hu).deriv) hs h0
    simpa only [comp_apply,hInit,hx0] using h
  have hVd (s : ℝ) (hs : s ∈ Ioo (-T) T) : HasDerivAt (Φ x) (v (Φ x s)) s := by
    have hdu := (hTan _ (hFlow x s hs).1 (hL s hs)).1
    have hEq : F (Φ x s) = v (Φ x s) := by
      simp only [F,L,comp_apply,ContinuousLinearMap.sub_apply,ContinuousLinearMap.id_apply,
        ContinuousLinearMap.comp_apply,hdu,map_zero,sub_zero]
    exact (hFlow x s hs).2.congr_deriv hEq
  have hB (s : ℝ) (hs : s ∈ Ioo (-T) T) : HasDerivAt (b ∘ Φ x) θ s := by
    have h := b.hasFDerivAt.comp_hasDerivAt s (hVd s hs)
    rwa [(hTan _ (hFlow x s hs).1 (hL s hs)).2] at h
  let p (s : ℝ) := b x.val + s • θ
  have hp (s : ℝ) : HasDerivAt p θ s := by
    simpa only [p,id_eq,one_smul] using (((hasDerivAt_id s).smul_const θ).const_add (b x.val))
  have hb := isOpen_Ioo.eqOn_of_deriv_eq (convex_Ioo (-T) T).isPreconnected
    (fun u hu => (hB u hu).differentiableAt.differentiableWithinAt)
    (fun u _ => (hp u).differentiableAt.differentiableWithinAt)
    (fun u hu => ((hB u hu).deriv).trans (hp u).deriv.symm)
    h0 (by simp [p,hInit])
  exact ⟨(hFlow x t ht).1,hL t ht,hb ht,hVd t ht⟩

#print axioms exists_linearLevelFlow

end
end Mumford.Cubic
