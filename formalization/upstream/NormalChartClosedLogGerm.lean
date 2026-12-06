import MumfordUpstream.NormalChartHorizontalDerivative
import MumfordUpstream.AnalyticNormalEulerPrimitive

/-! A closed logarithmic germ is cohomologous to a horizontal form and
a logarithmic normal term both pulled back from the zero section. -/

namespace MumfordUpstream.LogarithmicMeridian

open Filter ContinuousAlternatingMap
open scoped Topology ContDiff

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E]

private abbrev Form (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (n : ℕ) :=
  E [⋀^Fin n]→L[ℂ] ℂ

private abbrev S (z : E × ℂ) := (z.1,(0 : ℂ))

private theorem extDeriv_sub_at {n : ℕ} {a b : E → Form E n} {x : E}
    (ha : DifferentiableAt ℂ a x) (hb : DifferentiableAt ℂ b x) :
    extDeriv (fun y => a y - b y) x = extDeriv a x - extDeriv b x := by
  have he : fderiv ℂ (fun y => a y - b y) x = fderiv ℂ a x - fderiv ℂ b x :=
    (ha.hasFDerivAt.sub hb.hasFDerivAt).fderiv
  unfold extDeriv
  rw [he]
  simpa only [ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply] using
    map_sub (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℂ E ℂ) (fderiv ℂ a x) (fderiv ℂ b x)

private theorem sliceCont {n : ℕ} {a : E × ℂ → Form E n} {z : E × ℂ}
    (ha : AnalyticAt ℂ a z) : AnalyticAt ℂ (fun x : E => a (x,z.2)) z.1 := by
  have h : AnalyticAt ℂ (fun u : E => (u,z.2)) z.1 :=
    analyticAt_id.prod analyticAt_const
  have ha' : AnalyticAt ℂ a (z.1,z.2) := ha
  exact AnalyticAt.comp (f := fun u : E => (u,z.2)) ha' h

/-- Subtracting the differential of one ordinary horizontal germ
leaves a closed pair pulled back from the divisor. -/
theorem closedLogGerm_reduces_to_zeroSection (n : ℕ) (x : E)
    (a : E × ℂ → Form E (n+1)) (b : E × ℂ → Form E n)
    (ha : AnalyticAt ℂ a (x,0)) (hb : AnalyticAt ℂ b (x,0))
    (hclosed : ∀ᶠ z in 𝓝 (x,(0 : ℂ)), tangentialExtDeriv a z = 0 ∧
      z.2 • fderiv ℂ a z (0,1) = tangentialExtDeriv b z) :
    ∃ p : E × ℂ → Form E n, AnalyticAt ℂ p (x,0) ∧
      ∃ a₀ : E → Form E (n+1), ∃ b₀ : E → Form E n,
        AnalyticAt ℂ a₀ x ∧ AnalyticAt ℂ b₀ x ∧
        (∀ᶠ y in 𝓝 x, extDeriv a₀ y = 0 ∧ extDeriv b₀ y = 0) ∧
        ∀ᶠ z in 𝓝 (x,(0 : ℂ)), a z = a₀ z.1 + tangentialExtDeriv p z ∧
          b z = b₀ z.1 + z.2 • fderiv ℂ p z (0,1) := by
  let b₀ (y : E) := b (y,0)
  let f (z : E × ℂ) := b z - b₀ z.1
  have hb₀ : AnalyticAt ℂ b₀ x := sliceCont hb
  have hbExt : AnalyticAt ℂ (b₀ ∘ (Prod.fst : E × ℂ → E)) (x,0) :=
    AnalyticAt.comp (f := (Prod.fst : E × ℂ → E)) hb₀ analyticAt_fst
  have hf : AnalyticAt ℂ f (x,0) := hb.sub hbExt
  have hR : restrictNormalGerm x (f : Germ (𝓝 (x,(0 : ℂ))) (Form E n)) = 0 := by
    apply Germ.coe_eq.mpr
    exact Eventually.of_forall fun y => sub_self (b (y,0))
  obtain ⟨p,hp,_,hE⟩ := exists_analytic_logNormalPrimitive x f hf hR
  have he : (fun z : E × ℂ => z.2 • fderiv ℂ p z (0,1)) =ᶠ[𝓝 (x,(0 : ℂ))] f :=
    Germ.coe_eq.mp hE
  let a' (z : E × ℂ) := a z - tangentialExtDeriv p z
  let a₀ (y : E) := a' (y,0)
  have ha' : AnalyticAt ℂ a' (x,0) := ha.sub (tangentialExtDeriv_analyticAt hp)
  have ha₀ : AnalyticAt ℂ a₀ x := sliceCont ha'
  have hZero : Tendsto (fun y : E => (y,(0 : ℂ))) (𝓝 x) (𝓝 (x,(0 : ℂ))) :=
    (continuous_id.prodMk continuous_const).continuousAt
  have hProj : Tendsto (Prod.fst : E × ℂ → E) (𝓝 (x,(0 : ℂ))) (𝓝 x) :=
    continuous_fst.continuousAt
  have hb₀d : ∀ᶠ y in 𝓝 x, extDeriv b₀ y = 0 := by
    filter_upwards [hZero.eventually hclosed] with y hy
    exact hy.2.symm.trans (zero_smul ℂ (fderiv ℂ a (y,0) (0,1)))
  have hb₀d' : ∀ᶠ z : E × ℂ in 𝓝 (x,(0 : ℂ)), extDeriv b₀ z.1 = 0 :=
    hProj.eventually hb₀d
  have hEuler : ∀ᶠ z : E × ℂ in 𝓝 (x,(0 : ℂ)), z.2 • fderiv ℂ a' z (0,1) = 0 := by
    filter_upwards [ha.eventually_analyticAt,hb.eventually_analyticAt,hp.eventually_analyticAt,
      hProj.eventually hb₀.eventually_analyticAt,
      he.eventually_nhds,hb₀d',hclosed] with z hAz hBz hPz hb0z hEz hz₀ hCz
    have hT : Tendsto (fun y : E => (y,z.2)) (𝓝 z.1) (𝓝 z) :=
      (continuous_id.prodMk continuous_const).continuousAt
    have hEqSlice : (fun y : E => z.2 • fderiv ℂ p (y,z.2) (0,1)) =ᶠ[𝓝 z.1]
        (fun y : E => b (y,z.2) - b₀ y) := hT.eventually hEz
    have hExt := congrArg ContinuousAlternatingMap.alternatizeUncurryFin
      (hEqSlice.fderiv_eq (𝕜 := ℂ))
    change tangentialExtDeriv (fun w : E × ℂ => w.2 • fderiv ℂ p w (0,1)) z =
      extDeriv (fun y : E => b (y,z.2) - b₀ y) z.1 at hExt
    have hAderiv : fderiv ℂ a' z = fderiv ℂ a z - fderiv ℂ (tangentialExtDeriv p) z :=
      (hAz.differentiableAt.hasFDerivAt.sub
        (tangentialExtDeriv_analyticAt hPz).differentiableAt.hasFDerivAt).fderiv
    rw [hAderiv,ContinuousLinearMap.sub_apply,smul_sub,hCz.2,
      normalEuler_tangentialExtDeriv_comm hPz,hExt,
      extDeriv_sub_at (sliceCont hBz).differentiableAt hb0z.differentiableAt,hz₀,sub_zero]
    exact sub_self _
  have hAp₀ :
      extendNormalGerm x (restrictNormalGerm x (a' : Germ (𝓝 (x,(0 : ℂ))) (Form E (n+1)))) = a' :=
    extend_restrictNormalGerm_of_logNormalDerivativeGerm_zero x a'
      (ha'.eventually_analyticAt.mono fun _ h => h.differentiableAt) (Germ.coe_eq.mpr hEuler)
  have hAp : ∀ᶠ z : E × ℂ in 𝓝 (x,(0 : ℂ)), a₀ z.1 = a' z := Germ.coe_eq.mp hAp₀
  have ha₀d : ∀ᶠ y in 𝓝 x, extDeriv a₀ y = 0 := by
    filter_upwards [hZero.eventually hclosed,hZero.eventually ha.eventually_analyticAt,
      hZero.eventually hp.eventually_analyticAt] with y hy hAy hPy
    let py (t : E) := p (t,0)
    have hP₂ : ContDiffAt ℂ 2 py y := (sliceCont hPy).contDiffAt
    have hP₁ : DifferentiableAt ℂ (extDeriv py) y := (analyticAt_extDeriv (sliceCont hPy)).differentiableAt
    change extDeriv (fun t : E => a (t,0) - extDeriv py t) y = 0
    rw [extDeriv_sub_at (sliceCont hAy).differentiableAt hP₁,
      extDeriv_extDeriv_apply hP₂ (by simp),sub_zero]
    exact hy.1
  refine ⟨p,hp,a₀,b₀,ha₀,hb₀,ha₀d.and hb₀d,?_⟩
  filter_upwards [hAp,he] with z hAz hEz
  refine ⟨sub_eq_iff_eq_add.mp hAz.symm,?_⟩
  exact (sub_eq_iff_eq_add.mp hEz.symm).trans (add_comm _ _)

#print axioms closedLogGerm_reduces_to_zeroSection

end
end MumfordUpstream.LogarithmicMeridian
