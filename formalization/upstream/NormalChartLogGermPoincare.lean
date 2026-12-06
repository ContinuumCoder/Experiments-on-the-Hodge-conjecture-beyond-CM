import MumfordUpstream.NormalChartClosedLogGerm
import MumfordUpstream.AnalyticDeRhamGerms

/-! Local analytic Poincaré lemma for a smooth logarithmic divisor.
In degree one the remaining germ is the normal logarithmic form,
with coefficient its actual residue. -/

namespace MumfordUpstream.LogarithmicMeridian

open Filter ContinuousAlternatingMap
open scoped Topology

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [FiniteDimensional ℂ E]

private abbrev F (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (n : ℕ) :=
  E [⋀^Fin n]→L[ℂ] ℂ

omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [FiniteDimensional ℂ E] in
theorem puncturedNormalCoefficient_ext {n : ℕ} {A B : F (E × ℂ) (n+1)}
    {w : ℂ} (hw : w ≠ 0)
    (ht : ambientTangentialCoefficient A = ambientTangentialCoefficient B)
    (hn : w • ambientNormalCoefficient A = w • ambientNormalCoefficient B) : A = B := by
  apply sub_eq_zero.mp
  apply ambientForm_eq_zero_of_coefficients
  · have h : ambientTangentialCoefficient (A-B) =
        ambientTangentialCoefficient A - ambientTangentialCoefficient B := by ext v; rfl
    rw [h,ht,sub_self]
  · have h : ambientNormalCoefficient (A-B) =
        ambientNormalCoefficient A - ambientNormalCoefficient B := by ext v; rfl
    rw [h]
    have hz : w • (ambientNormalCoefficient A - ambientNormalCoefficient B) = 0 := by
      rw [smul_sub,hn,sub_self]
    exact (smul_eq_zero.mp hz).resolve_left hw

private theorem lift_analyticAt {n : ℕ} {a : E → F E n} {z : E × ℂ}
    (ha : AnalyticAt ℂ a z.1) : AnalyticAt ℂ (fun w : E × ℂ => a w.1) z :=
  AnalyticAt.comp (f := (Prod.fst : E × ℂ → E)) ha analyticAt_fst

private theorem lift_normal_derivative_zero {n : ℕ} {a : E → F E n} {z : E × ℂ}
    (ha : AnalyticAt ℂ a z.1) : fderiv ℂ (fun w : E × ℂ => a w.1) z (0,1) = 0 := by
  let L := ContinuousLinearMap.fst ℂ E ℂ
  have hz : HasFDerivAt L L z := ContinuousLinearMap.hasFDerivAt L
  have h := (ha.differentiableAt.hasFDerivAt.comp z hz).fderiv
  change fderiv ℂ (fun w : E × ℂ => a w.1) z = (fderiv ℂ a z.1).comp L at h
  rw [h,ContinuousLinearMap.comp_apply]
  exact map_zero (fderiv ℂ a z.1)

private theorem tangentialExtDeriv_add_lift {n : ℕ} {p : E × ℂ → F E n} {u : E → F E n}
    {z : E × ℂ} (hp : AnalyticAt ℂ p z) (hu : AnalyticAt ℂ u z.1) :
    tangentialExtDeriv (fun w => p w + u w.1) z = tangentialExtDeriv p z + extDeriv u z.1 := by
  have hi : AnalyticAt ℂ (fun x : E => (x,z.2)) z.1 := analyticAt_id.prod analyticAt_const
  have hp' : AnalyticAt ℂ (fun x : E => p (x,z.2)) z.1 :=
    AnalyticAt.comp (f := fun x : E => (x,z.2)) hp hi
  exact extDeriv_fun_add hp'.differentiableAt hu.differentiableAt

private theorem normalEuler_add_lift {n : ℕ} {p : E × ℂ → F E n} {u : E → F E n}
    {z : E × ℂ} (hp : AnalyticAt ℂ p z) (hu : AnalyticAt ℂ u z.1) :
    fderiv ℂ (fun w : E × ℂ => p w + u w.1) z (0,1) = fderiv ℂ p z (0,1) := by
  have h := (hp.differentiableAt.hasFDerivAt.add (lift_analyticAt hu).differentiableAt.hasFDerivAt).fderiv
  change fderiv ℂ (fun w : E × ℂ => p w + u w.1) z = _ at h
  rw [h,ContinuousLinearMap.add_apply,lift_normal_derivative_zero hu,add_zero]

private theorem tangentialExtDeriv_neg_lift {n : ℕ} (v : E → F E n) (z : E × ℂ) :
    tangentialExtDeriv (fun w : E × ℂ => -v w.1) z = -extDeriv v z.1 := by
  change extDeriv (fun y => -v y) z.1 = _
  have he : (fun y => -v y) = (-1:ℂ) • v := by
    funext y
    exact (neg_one_smul ℂ (v y)).symm
  rw [he,extDeriv_smul,neg_one_smul]

/-- In every degree at least two, a closed local analytic logarithmic
form has an analytic logarithmic primitive on the same punctured germ. -/
theorem exists_logarithmicFormLocalPrimitive (n : ℕ) (x : E)
    (a : E × ℂ → F E (n+2)) (b : E × ℂ → F E (n+1))
    (ha : AnalyticAt ℂ a (x,0)) (hb : AnalyticAt ℂ b (x,0))
    (hc : ∀ᶠ z in 𝓝 (x,(0 : ℂ)), tangentialExtDeriv a z = 0 ∧
      z.2 • fderiv ℂ a z (0,1) = tangentialExtDeriv b z) :
    ∃ A : E × ℂ → F E (n+1), ∃ B : E × ℂ → F E n,
      AnalyticAt ℂ A (x,0) ∧ AnalyticAt ℂ B (x,0) ∧
      ∀ᶠ z : E × ℂ in 𝓝 (x,(0:ℂ)), z.2 ≠ 0 →
        extDeriv (logarithmicFormOfCoefficients A B) z = logarithmicFormOfCoefficients a b z := by
  obtain ⟨p,hp,a₀,b₀,ha₀,hb₀,hD,hRep⟩ := closedLogGerm_reduces_to_zeroSection (n+1) x a b ha hb hc
  obtain ⟨u,hu,huD⟩ := exists_exteriorDerivativeGerm_of_closed (n+1) x a₀ ha₀
    (Germ.coe_eq.mpr (hD.mono fun _ h => h.1))
  obtain ⟨v,hv,hvD⟩ := exists_exteriorDerivativeGerm_of_closed n x b₀ hb₀
    (Germ.coe_eq.mpr (hD.mono fun _ h => h.2))
  let A (z : E × ℂ) := p z + u z.1
  let B (z : E × ℂ) := -v z.1
  have hA : AnalyticAt ℂ A (x,0) := hp.add (lift_analyticAt hu)
  have hB : AnalyticAt ℂ B (x,0) := (lift_analyticAt hv).neg
  have huD' : ∀ᶠ y in 𝓝 x, extDeriv u y = a₀ y := Germ.coe_eq.mp huD
  have hvD' : ∀ᶠ y in 𝓝 x, extDeriv v y = b₀ y := Germ.coe_eq.mp hvD
  have hProj : Tendsto (Prod.fst : E × ℂ → E) (𝓝 (x,(0 : ℂ))) (𝓝 x) :=
    continuous_fst.continuousAt
  refine ⟨A,B,hA,hB,?_⟩
  filter_upwards [hA.eventually_analyticAt,hB.eventually_analyticAt,hp.eventually_analyticAt,
    hProj.eventually hu.eventually_analyticAt,hProj.eventually huD',hProj.eventually hvD',
    hRep] with z hAz hBz hpz huz huDz hvDz hRepz
  intro hz
  have hLog := logarithmicFormOfCoefficients_extDeriv hz hAz hBz
  apply puncturedNormalCoefficient_ext hz
  · rw [hLog.1,logarithmicFormOfCoefficients_tangential]
    change tangentialExtDeriv A z = a z
    rw [tangentialExtDeriv_add_lift hpz huz,huDz,hRepz.1]
    exact add_comm _ _
  · rw [hLog.2,logarithmicFormOfCoefficients_normal,smul_smul,mul_inv_cancel₀ hz,one_smul]
    change z.2 • fderiv ℂ A z (0,1) - tangentialExtDeriv B z = b z
    rw [normalEuler_add_lift hpz huz,tangentialExtDeriv_neg_lift,hvDz,sub_neg_eq_add,hRepz.2]
    exact add_comm _ _

/-- In degree one the normal logarithmic germ with the literal
residue coefficient represents every class. The remaining term has
an ordinary analytic primitive. -/
theorem logarithmicFormGerm_degreeOne_model (x : E)
    (a : E × ℂ → F E 1) (b : E × ℂ → F E 0)
    (ha : AnalyticAt ℂ a (x,0)) (hb : AnalyticAt ℂ b (x,0))
    (hc : ∀ᶠ z in 𝓝 (x,(0 : ℂ)), tangentialExtDeriv a z = 0 ∧
      z.2 • fderiv ℂ a z (0,1) = tangentialExtDeriv b z) :
    ∃ P : E × ℂ → F E 0, AnalyticAt ℂ P (x,0) ∧
      ∀ᶠ z : E × ℂ in 𝓝 (x,(0 : ℂ)), z.2 ≠ 0 →
        logarithmicFormOfCoefficients a b z =
          extDeriv (fun y => ambientHorizontalExtension (P y)) z +
            logarithmicFormOfCoefficients (0 : E × ℂ → F E 1) (fun _ => b (x,0)) z := by
  obtain ⟨p,hp,a₀,b₀,ha₀,hb₀,hD,hRep⟩ := closedLogGerm_reduces_to_zeroSection 0 x a b ha hb hc
  obtain ⟨u,hu,huD⟩ := exists_exteriorDerivativeGerm_of_closed 0 x a₀ ha₀
    (Germ.coe_eq.mpr (hD.mono fun _ h => h.1))
  have hbVal : b₀ x = b (x,0) := by
    have h := (hRep.self_of_nhds).2
    change b (x,0) = b₀ x + (0 : ℂ) • fderiv ℂ p (x,0) (0,1) at h
    rw [zero_smul ℂ (fderiv ℂ p (x,0) (0,1) : F E 0),add_zero] at h
    exact h.symm
  have hbConst : ∀ᶠ y in 𝓝 x, b₀ y = b (x,0) :=
    (exteriorDerivativeGerm_zeroForm_constant x b₀ hb₀
      (Germ.coe_eq.mpr (hD.mono fun _ h => h.2))).mono fun _ h => h.trans hbVal
  let P (z : E × ℂ) := p z + u z.1
  let H (z : E × ℂ) := ambientHorizontalExtension (P z)
  have hP : AnalyticAt ℂ P (x,0) := hp.add (lift_analyticAt hu)
  have hProj : Tendsto (Prod.fst : E × ℂ → E) (𝓝 (x,(0 : ℂ))) (𝓝 x) :=
    continuous_fst.continuousAt
  have huD' : ∀ᶠ y in 𝓝 x, extDeriv u y = a₀ y := Germ.coe_eq.mp huD
  refine ⟨P,hP,?_⟩
  filter_upwards [hP.eventually_analyticAt,hp.eventually_analyticAt,
    hProj.eventually hu.eventually_analyticAt,hProj.eventually huD',hProj.eventually hbConst,
    hRep] with z hPz hpz huz huDz hbz hRepz
  intro hz
  set L := logarithmicFormOfCoefficients (0 : E × ℂ → F E 1) (fun _ => b (x,0)) z
  have hT : ambientTangentialCoefficient (extDeriv H z + L) =
      ambientTangentialCoefficient (extDeriv H z) + ambientTangentialCoefficient L := by ext v; rfl
  have hN : ambientNormalCoefficient (extDeriv H z + L) =
      ambientNormalCoefficient (extDeriv H z) + ambientNormalCoefficient L := by ext v; rfl
  apply puncturedNormalCoefficient_ext hz
  · rw [hT,logarithmicFormOfCoefficients_tangential]
    change a z = ambientTangentialCoefficient (extDeriv H z) + ambientTangentialCoefficient L
    rw [show ambientTangentialCoefficient L = 0 from logarithmicFormOfCoefficients_tangential _ _ _,
      add_zero,ambientTangentialCoefficient_extDeriv H z
        (ambientHorizontalExtension_analyticAt hPz).differentiableAt]
    simp only [H,ambientTangentialCoefficient_horizontalExtension]
    change a z = tangentialExtDeriv P z
    rw [tangentialExtDeriv_add_lift hpz huz,huDz,hRepz.1]
    exact add_comm _ _
  · rw [hN,smul_add,logarithmicFormOfCoefficients_normal,smul_smul,mul_inv_cancel₀ hz,one_smul,
      show ambientNormalCoefficient L = z.2⁻¹ • b (x,0) from logarithmicFormOfCoefficients_normal _ _ _,
      smul_smul,mul_inv_cancel₀ hz,one_smul,
      ambientNormalCoefficient_extDeriv_horizontal hPz,normalEuler_add_lift hpz huz,hRepz.2,hbz]
    exact add_comm _ _

#print axioms exists_logarithmicFormLocalPrimitive
#print axioms logarithmicFormGerm_degreeOne_model

end
end MumfordUpstream.LogarithmicMeridian
