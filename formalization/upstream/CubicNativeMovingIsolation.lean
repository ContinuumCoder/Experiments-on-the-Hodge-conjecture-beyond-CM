import Mumford.CubicMovingIsolation
import Mumford.AnalyticCriticalPullback
import MumfordUpstream.CubicNativeMovingGerm

/-! Critical-point isolation in the original moving finite equations. -/

namespace MumfordUpstream.CubicAnalyticJets

open Filter MvPolynomial
open Mumford.Cubic Mumford.CubicPlaneConfiguration Mumford.CubicDivisorTransition
open OAI.AlgebraicGeometry.Comparison.Betti
open scoped Topology

noncomputable section

set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

/-- The order of the five Newton coordinates in the native finite frame. -/
def newtonAnalyticIndex : NewtonVariable ≃ Fin 5 where
  toFun
    | .p => 0
    | .q => 1
    | .r => 2
    | .t => 3
    | .z => 4
  invFun i := ![.p,.q,.r,.t,.z] i
  left_inv a := by cases a <;> rfl
  right_inv i := by fin_cases i <;> rfl

theorem newtonAnalyticIndex_comp : newtonAnalyticIndex ∘ branchToNewton = Fin.castSucc := by
  funext i
  fin_cases i <;> rfl

private theorem corrected_gradient_rename (E : MvPolynomial NewtonVariable ℂ)
    (h : ∀ᶠ x in 𝓝 (0 : NewtonVariable → ℂ), (∀ i, eval x (pderiv i E) = 0) → x = 0) :
    ∀ᶠ y in 𝓝 (0 : Coordinates 5), (∀ i, eval y (pderiv i (rename newtonAnalyticIndex E)) = 0) → y = 0 := by
  let f (y : Coordinates 5) := y ∘ newtonAnalyticIndex
  have hf : Continuous f := continuous_pi fun i => continuous_apply (newtonAnalyticIndex i)
  have hT : Tendsto f (𝓝 (0 : Coordinates 5)) (𝓝 (0 : NewtonVariable → ℂ)) := hf.tendsto 0
  filter_upwards [hT.eventually h] with y hy hgrad
  have hz : f y = 0 := hy fun i => by
    have h := hgrad (newtonAnalyticIndex i)
    rw [pderiv_rename newtonAnalyticIndex.injective, eval_rename] at h
    exact h
  funext i
  obtain ⟨j,rfl⟩ := newtonAnalyticIndex.surjective i
  exact congrFun hz j

/-- Evaluating the corrected polynomial applies the actual quadratic map. -/
theorem correctionFive_eval_eq (D : Fin 4 → BranchPolynomial ℂ) (Q : BranchPolynomial ℂ) (x : Coordinates 5) :
    eval (correctionFive D x) (X (Fin.last 4) ^ 2 + rename Fin.castSucc Q) =
      eval x (X (Fin.last 4) ^ 2 + rename Fin.castSucc (branchCorrection D Q)) := by
  simp only [map_add, map_pow, eval_X, correctionFive_last, eval_rename]
  rw [eval_branchCorrection]
  have h : correctionFive D x ∘ Fin.castSucc = analyticCorrection D (x ∘ Fin.castSucc) := by
    funext i
    exact correctionFive_castSucc D x i
  rw [h]

variable (P : PlaneRows ℂ) (lambdaValue : ℂ)
  (h₀ : P.entries 0 2 ≠ 0) (h₁ : P.entries 1 2 ≠ 0)
  (hA : (coefficients P lambdaValue).a5Base ≠ 0)
  (hdet : sectionChartEvaluation P lambdaValue h₀ h₁ hA sectionFrameDeterminant ≠ 0)

private theorem original_eval_eventually_eq_frame (j : Fin 2) :
    (fun x => eval (movingFrameEquiv P lambdaValue h₀ h₁ hA hdet j x) (unframedMovingEquation P lambdaValue j))
      =ᶠ[𝓝 (0 : Coordinates 5)] (fun x => eval x (X (Fin.last 4) ^ 2 + rename Fin.castSucc
        (actualFramedBranchEquation P lambdaValue h₀ h₁ hA hdet j))) := by
  have h := congrArg (fun a : OriginGerm 5 => a.val)
    (unframedMovingChartGerm_pullback P lambdaValue h₀ h₁ hA hdet j)
  change (movingFrameGermPullback P lambdaValue h₀ h₁ hA hdet j (unframedMovingChartGerm P lambdaValue j)).val =
    (framedChartGerm P lambdaValue h₀ h₁ hA hdet j).val at h
  rw [movingFrameGermPullback, GermCoordinateEquiv.AnalyticLocal.holomorphicGermEquivAt_symm_val,
    unframedMovingChartGerm, framedChartGerm, polynomialGerm_germ, polynomialGerm_germ] at h
  exact Germ.coe_eq.mp h

/-- Both prescribed sections solve the original translated value and gradient equations. -/
theorem original_gradient_zero_at_origin (h₀' : P.entries 0 2 ≠ 0)
    (hA' : (coefficients P lambdaValue).a5Base ≠ 0) (j : Fin 2) :
    (eval (0 : Coordinates 5) (unframedMovingEquation P lambdaValue j) = 0) ∧
      ∀ i, eval (0 : Coordinates 5) (pderiv i (unframedMovingEquation P lambdaValue j)) = 0 := by
  let p := actualFramedCenter P lambdaValue j
  have hp : p ∈ ({0, secondSectionCoordinates (-(coefficients P lambdaValue).a5 / (coefficients P lambdaValue).a5Base)} : Set (Coordinates 5)) := by
    by_cases h : j = 0 <;> simp [p,actualFramedCenter,framedSecondSectionRoot,h]
  have h := prescribedMovingPoints_jacobian P lambdaValue h₀' hA' p hp
  have hpz : p 4 = 0 := by
    by_cases h : j = 0 <;> simp [p,actualFramedCenter,h,secondSectionCoordinates]
  have hEq : translatedFiniteEquation (coefficients P lambdaValue) p = unframedMovingEquation P lambdaValue j := by
    simp only [translatedFiniteEquation,unframedMovingEquation,hpz,map_zero,zero_add]
    rfl
  rw [hEq] at h
  exact h

/-- The two prescribed sections are isolated critical points in the
actual finite equations before either analytic coordinate change. -/
theorem unframedMovingEquation_isolated_on_open
    (hOpen : NewtonFaceFamily.fieldPoint (framedConfigurationPoint P lambdaValue h₀ h₁ hA hdet) ∈
      configurationNewtonFaces.principalOpen) (j : Fin 2) :
    ∀ᶠ x in 𝓝 (0 : Coordinates 5),
      (∀ i, eval x (pderiv i (unframedMovingEquation P lambdaValue j)) = 0) ↔ x = 0 := by
  obtain ⟨D,-,hD,hE⟩ := actualFramedEquation_isolated_on_open P lambdaValue h₀ h₁ hA hdet hOpen j
  let Q := actualFramedBranchEquation P lambdaValue h₀ h₁ hA hdet j
  let E := X .z ^ 2 + rename branchToNewton (branchCorrection D Q)
  let f : MvPolynomial (Fin 5) ℂ := X (Fin.last 4) ^ 2 + rename Fin.castSucc Q
  let g : MvPolynomial (Fin 5) ℂ := X (Fin.last 4) ^ 2 + rename Fin.castSucc (branchCorrection D Q)
  have hren : rename newtonAnalyticIndex E = g := by
    simp only [E,g,map_add,map_pow,rename_X,rename_rename,newtonAnalyticIndex_comp]
    rfl
  have hg := corrected_gradient_rename E (hE.mono fun _ h => h.mp)
  rw [hren] at hg
  obtain ⟨U,hU₀,-,hU,-⟩ := correctionFive_localEquiv D hD
  have hf := eventually_only_origin_critical_of_pullback f g U hU₀
    (hU ▸ correctionFive_zero D hD)
    (hU ▸ (fun x => (analyticAt_correctionFive D x).differentiableAt : Differentiable ℂ (correctionFive D)))
    (hU ▸ Eventually.of_forall (correctionFive_eval_eq D Q)) hg
  let e := movingFrameEquiv P lambdaValue h₀ h₁ hA hdet j
  let V := e.toHomeomorph.toOpenPartialHomeomorph
  have hfin := eventually_only_origin_critical_of_pullback (unframedMovingEquation P lambdaValue j) f V
    (Set.mem_univ 0) (map_zero e) e.differentiable
    (original_eval_eventually_eq_frame P lambdaValue h₀ h₁ hA hdet j) hf
  filter_upwards [hfin] with x hx
  exact ⟨hx, fun ex => ex.symm ▸ (original_gradient_zero_at_origin P lambdaValue h₀ hA j).2⟩

/-- At every parameter on the certificate open, the two sections have
disjoint neighborhoods in the original finite chart. The actual chart
hypersurface has exactly its prescribed singular point in each. -/
theorem unframedMovingEquation_disjoint_section_neighborhoods
    (hOpen : NewtonFaceFamily.fieldPoint (framedConfigurationPoint P lambdaValue h₀ h₁ hA hdet) ∈
      configurationNewtonFaces.principalOpen) :
    ∃ O : Fin 2 → Set (Coordinates 5), (∀ j, IsOpen (O j) ∧ (0 : Coordinates 5) ∈ O j) ∧
      (∀ j x, x ∈ O j → (
        (eval x (unframedMovingEquation P lambdaValue j) = 0 ∧
          ∀ i, eval x (pderiv i (unframedMovingEquation P lambdaValue j)) = 0) ↔ x = 0)) ∧
      Disjoint ((fun x => x + actualFramedCenter P lambdaValue 0) '' O 0)
        ((fun x => x + actualFramedCenter P lambdaValue 1) '' O 1) := by
  have h (j : Fin 2) := eventually_nhds_iff.mp
    (unframedMovingEquation_isolated_on_open P lambdaValue h₀ h₁ hA hdet hOpen j)
  choose U hU hopen hzero using h
  let S : Set (Coordinates 5) := {x | ‖x 3‖ < (1 / 3 : ℝ)}
  let O (j : Fin 2) := U j ∩ S
  have hS : IsOpen S := isOpen_lt (continuous_apply (3 : Fin 5)).norm continuous_const
  have hS₀ : (0 : Coordinates 5) ∈ S := by norm_num [S]
  refine ⟨O,fun j => ⟨(hopen j).inter hS, hzero j,hS₀⟩, ?_, ?_⟩
  · intro j x hx
    exact ⟨fun h => (hU j x hx.1).mp h.2,
      fun hz => hz.symm ▸ original_gradient_zero_at_origin P lambdaValue h₀ hA j⟩
  · apply Set.disjoint_left.mpr
    rintro y ⟨u,hu,rfl⟩ ⟨v,hv,he⟩
    have he' : v 3 + 1 = u 3 := by
      simpa [actualFramedCenter, secondSectionCoordinates, Pi.add_apply] using congrFun he (3 : Fin 5)
    have e₀ : u 3 - v 3 = 1 := by linear_combination -he'
    have hu' : ‖u 3‖ < (1 / 3 : ℝ) := hu.2
    have hv' : ‖v 3‖ < (1 / 3 : ℝ) := hv.2
    have hnorm := norm_sub_le (u 3) (v 3)
    rw [e₀, norm_one] at hnorm
    linarith

#print axioms unframedMovingEquation_isolated_on_open
#print axioms unframedMovingEquation_disjoint_section_neighborhoods

end

end MumfordUpstream.CubicAnalyticJets
