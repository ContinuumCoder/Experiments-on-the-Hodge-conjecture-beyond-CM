import MumfordUpstream.NormalChartLogDifferential

/-! The ordinary differential of a horizontal form, with its normal
component valid also in degree zero. -/

namespace MumfordUpstream.LogarithmicMeridian

open Filter ContinuousAlternatingMap
open scoped ContDiff Topology

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

private abbrev V (E : Type) := E × ℂ
private abbrev horizontal : E →L[ℂ] V E := ContinuousLinearMap.inl ℂ E ℂ
private abbrev vertical : V E := (0,1)
private abbrev Form (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (n : ℕ) :=
  E [⋀^Fin n]→L[ℂ] ℂ

theorem ambientNormalCoefficient_extDeriv_horizontal {n : ℕ}
    {P : V E → Form E n} {z : V E} (hP : AnalyticAt ℂ P z) :
    ambientNormalCoefficient (extDeriv (fun w => ambientHorizontalExtension (P w)) z) =
      fderiv ℂ P z vertical := by
  let H (w : V E) := ambientHorizontalExtension (P w)
  have hH : DifferentiableAt ℂ H z :=
    (ambientHorizontalExtension_analyticAt hP).differentiableAt
  ext v
  let u : Fin (n + 1) → V E := Fin.cons vertical (horizontal ∘ v)
  change extDeriv H z u = _
  rw [extDeriv_apply hH,Fin.sum_univ_succ]
  have hH₀ : (fun w => H w ((0 : Fin (n+1)).removeNth u)) = fun w => P w v := by
    funext w
    have he : (0 : Fin (n+1)).removeNth u = horizontal ∘ v := by
      funext j
      simp [Fin.removeNth,u]
    rw [he]
    exact DFunLike.congr_fun (ambientTangentialCoefficient_horizontalExtension (P w)) v
  have hH₁ (i : Fin n) : (fun w => H w (i.succ.removeNth u)) = 0 := by
    cases n with
    | zero => exact Fin.elim0 i
    | succ k =>
      funext w
      let x := (ContinuousLinearMap.fst ℂ E ℂ) ∘ i.succ.removeNth u
      change P w x = 0
      apply (P w).map_coord_zero 0
      change ((ContinuousLinearMap.fst ℂ E ℂ) ∘ i.succ.removeNth u) 0 = 0
      rw [show i.succ.removeNth u = Fin.cons vertical ((horizontal ∘ v) ∘ i.succAbove) from
        Fin.cons_comp_succ_succAbove vertical (horizontal ∘ v) i]
      rfl
  rw [Fin.val_zero,pow_zero,one_smul,hH₀,show u 0 = vertical from rfl]
  simp only [hH₁,fderiv_zero,Pi.zero_apply,ContinuousLinearMap.zero_apply,
    smul_zero,Finset.sum_const_zero,add_zero]
  exact fderiv_continuousAlternatingMap_apply_const_apply hP.differentiableAt v vertical

/-- Exterior differentiation preserves analyticity for form fields. -/
theorem analyticAt_extDeriv {n : ℕ} {a : E → Form E n} {z : E}
    (ha : AnalyticAt ℂ a z) : AnalyticAt ℂ (extDeriv a) z := by
  let Q : (E →L[ℂ] Form E n) →L[ℂ] Form E (n+1) :=
    ContinuousAlternatingMap.alternatizeUncurryFinCLM (n := n) ℂ E ℂ
  have h : AnalyticAt ℂ (Q ∘ fderiv ℂ a) z :=
    (Q.analyticAt (fderiv ℂ a z)).comp ha.fderiv
  exact h.congr (Eventually.of_forall fun w => by
    change Q (fderiv ℂ a w) = extDeriv a w
    exact ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply (fderiv ℂ a w))

/-- The ordinary tangential exterior differential commutes with the
normal Euler operator. This follows from the second exterior
differential of the ordinary horizontal form. -/
theorem normalEuler_tangentialExtDeriv_comm {n : ℕ}
    {P : V E → Form E n} {z : V E} (hP : AnalyticAt ℂ P z) :
    z.2 • fderiv ℂ (tangentialExtDeriv P) z vertical =
      tangentialExtDeriv (fun w : V E => w.2 • fderiv ℂ P w vertical) z := by
  let H (w : V E) := ambientHorizontalExtension (P w)
  have hH : AnalyticAt ℂ H z := ambientHorizontalExtension_analyticAt hP
  have hₜ : (fun w => ambientTangentialCoefficient (extDeriv H w)) =ᶠ[𝓝 z]
      tangentialExtDeriv P := by
    filter_upwards [hH.eventually_analyticAt] with w hw
    rw [ambientTangentialCoefficient_extDeriv H w hw.differentiableAt]
    simp only [H,ambientTangentialCoefficient_horizontalExtension,tangentialExtDeriv]
  have hₙ : (fun w : V E => w.2 • ambientNormalCoefficient (extDeriv H w)) =ᶠ[𝓝 z]
      (fun w : V E => w.2 • fderiv ℂ P w vertical) := by
    exact hP.eventually_analyticAt.mono (fun w hw => congrArg (w.2 • ·)
      (ambientNormalCoefficient_extDeriv_horizontal hw))
  have hₙ' : (fun x : E => z.2 • ambientNormalCoefficient (extDeriv H (x,z.2))) =ᶠ[𝓝 z.1]
      fun x : E => z.2 • fderiv ℂ P (x,z.2) vertical :=
    (continuous_id.prodMk continuous_const).continuousAt.eventually hₙ
  have hd := ambientLogNormalCoefficient_extDeriv (extDeriv H) z
    (analyticAt_extDeriv hH).differentiableAt
  have hH₂ : ContDiffAt ℂ 2 H z := hH.contDiffAt
  have hExt : extDeriv (fun x : E => z.2 • ambientNormalCoefficient (extDeriv H (x,z.2))) z.1 =
      tangentialExtDeriv (fun w : V E => w.2 • fderiv ℂ P w vertical) z :=
    congrArg ContinuousAlternatingMap.alternatizeUncurryFin (hₙ'.fderiv_eq (𝕜 := ℂ))
  rw [extDeriv_extDeriv_apply hH₂ (by simp),hₜ.fderiv_eq (𝕜 := ℂ),hExt] at hd
  have hz : z.2 • ambientNormalCoefficient (0 : Form (V E) (n+2)) = 0 := by
    change z.2 • (0 : Form E (n+1)) = 0
    exact smul_zero (A := Form E (n+1)) z.2
  rw [hz] at hd
  exact sub_eq_zero.mp hd.symm

#print axioms ambientNormalCoefficient_extDeriv_horizontal
#print axioms normalEuler_tangentialExtDeriv_comm

end
end MumfordUpstream.LogarithmicMeridian
