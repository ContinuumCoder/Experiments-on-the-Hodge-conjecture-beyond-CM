import MumfordUpstream.CubicCompactPivotJacobian
import Mumford.AnalyticCriticalPullback
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! The ordinary analytic coordinate that replaces a pivot variable
with the actual divisor equation, including its volume Jacobian. -/

namespace MumfordUpstream.CubicCompactPivotChart

open Matrix Set MvPolynomial Filter TopologicalSpace
open Mumford.Cubic
open Mumford.CubicDivisorTransition (CubicCoefficients)
open MumfordUpstream.CubicAmbientTopology (cubicAnalyticChartPolynomial)
open scoped ContDiff Topology

noncomputable section

set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Replace one ordinary complex coordinate by the actual equation. -/
def normalPivot (P : MvPolynomial ι ℂ) (j : ι) (x : ι → ℂ) : ι → ℂ :=
  Function.update x j (eval x P)

private def normalPivotDerivative (P : MvPolynomial ι ℂ) (j : ι) (x : ι → ℂ) :
    (ι → ℂ) →L[ℂ] (ι → ℂ) :=
  ContinuousLinearMap.pi fun k =>
    if k = j then fderiv ℂ (fun y => eval y P) x else ContinuousLinearMap.proj k

omit [DecidableEq ι] in
private theorem analyticAt_eval (P : MvPolynomial ι ℂ) (x : ι → ℂ) :
    AnalyticAt ℂ (fun y => eval y P) x := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa only [eval_C] using (analyticAt_const : AnalyticAt ℂ (fun _ : ι → ℂ => c) x)
  | add p q hp hq => simpa only [map_add, Pi.add_def] using hp.add hq
  | mul_X p i hp =>
    have h : AnalyticAt ℂ (fun y : ι → ℂ => y i) x :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) i).analyticAt x
    simpa only [map_mul, eval_X, Pi.mul_def] using hp.mul h

theorem analyticAt_normalPivot (P : MvPolynomial ι ℂ) (j : ι) (x : ι → ℂ) :
    AnalyticAt ℂ (normalPivot P j) x := by
  apply AnalyticAt.pi
  intro k
  by_cases h : k = j
  · subst k
    simp_rw [normalPivot,Function.update_self]
    exact analyticAt_eval P x
  · simp_rw [normalPivot,Function.update_of_ne h]
    exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) k).analyticAt x

private theorem normalPivot_hasFDerivAt (P : MvPolynomial ι ℂ) (j : ι) (x : ι → ℂ) :
    HasFDerivAt (normalPivot P j) (normalPivotDerivative P j x) x := by
  rw [hasFDerivAt_pi']
  intro k
  have hL : (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) k).comp
      (normalPivotDerivative P j x) =
      if k = j then fderiv ℂ (fun y => eval y P) x else ContinuousLinearMap.proj k := by
    ext y
    rfl
  rw [hL]
  by_cases h : k = j
  · subst k
    simp only [normalPivot, Function.update_self, ite_true]
    exact (analyticAt_eval P x).differentiableAt.hasFDerivAt
  · simp_rw [normalPivot, Function.update_of_ne h, ite_eq_right h]
    exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) k).hasFDerivAt

private theorem derivative_eval_expansion (P : MvPolynomial ι ℂ) (x v : ι → ℂ) :
    fderiv ℂ (fun y => eval y P) x v = ∑ k, eval x (pderiv k P) * v k := by
  have hv : v = ∑ k, v k • Pi.single k (1:ℂ) := by
    funext k
    simp [Finset.sum_apply,Pi.smul_apply,Pi.single_apply,smul_eq_mul]
  calc
    _ = fderiv ℂ (fun y => eval y P) x (∑ k, v k • Pi.single k (1:ℂ)) :=
      congrArg (fderiv ℂ (fun y => eval y P) x) hv
    _ = ∑ k, v k * eval x (pderiv k P) := by
      simp only [map_sum,map_smul,smul_eq_mul]
      apply Finset.sum_congr rfl
      intro k hk
      have h : fderiv ℂ (fun y => eval y P) x (Pi.single k 1) = eval x (pderiv k P) := by
        let d := (inferInstance : DecidableEq ι)
        have he : d = Classical.decEq ι := Subsingleton.elim _ _
        change fderiv ℂ (fun y => eval y P) x (@Pi.single ι (fun _ => ℂ) _ d k 1) = _
        rw [he]
        exact Mumford.Cubic.fderiv_eval_apply_single P x k
      exact congrArg (fun w => v k * w) h
    _ = _ := Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

/-- Pullback of the standard coordinate volume by this genuine analytic
normal map multiplies its value by the actual partial of the equation. -/
theorem normalPivot_volume (P : MvPolynomial ι ℂ) (j : ι) (x : ι → ℂ)
    (v : ι → (ι → ℂ)) :
    (Matrix.of (fun i => fderiv ℝ (normalPivot P j) x (v i))).det =
      eval x (pderiv j P) * (Matrix.of v).det := by
  have hd := (normalPivot_hasFDerivAt P j x).restrictScalars ℝ
  rw [hd.fderiv]
  let c (k : ι) := eval x (pderiv k P)
  have hM : Matrix.of (fun i => (normalPivotDerivative P j x) (v i)) =
      (Matrix.of v).updateCol j (fun i => ∑ k, (c k) • (Matrix.of v) i k) := by
    ext i k
    by_cases h : k = j
    · subst k
      rw [Matrix.updateCol_self]
      change (if j = j then fderiv ℂ (fun y => eval y P) x else ContinuousLinearMap.proj j) (v i) = _
      rw [ite_eq_left rfl, derivative_eval_expansion]
      rfl
    · rw [Matrix.updateCol_ne h]
      change (if k = j then fderiv ℂ (fun y => eval y P) x else ContinuousLinearMap.proj k) (v i) = _
      rw [ite_eq_right h]
      rfl
  change (Matrix.of (fun i => (normalPivotDerivative P j x) (v i))).det = _
  rw [hM, Matrix.det_updateCol_sum]
  rfl

private theorem normalPivotDerivative_injective (P : MvPolynomial ι ℂ) (j : ι) (x : ι → ℂ)
    (h : eval x (pderiv j P) ≠ 0) : Function.Injective (normalPivotDerivative P j x) := by
  apply (LinearMap.ker_eq_bot.mp ?_ : Function.Injective (normalPivotDerivative P j x).toLinearMap)
  apply LinearMap.ker_eq_bot'.mpr
  intro v hv
  have hCoords (k : ι) : (if k = j then fderiv ℂ (fun y => eval y P) x else ContinuousLinearMap.proj k) v = 0 :=
    congrFun hv k
  have hOther (k : ι) (hk : k ≠ j) : v k = 0 := by
    have h' := hCoords k
    rw [ite_eq_right hk] at h'
    exact h'
  have hj := hCoords j
  rw [ite_eq_left rfl,derivative_eval_expansion] at hj
  have hh : ∑ k, eval x (pderiv k P) * v k = eval x (pderiv j P) * v j :=
    Finset.sum_eq_single_of_mem j (Finset.mem_univ _) (fun k _ hk => by rw [hOther k hk,mul_zero])
  rw [hh] at hj
  funext k
  by_cases hk : k = j
  · subst k
    exact (mul_eq_zero.mp hj).resolve_left h
  · exact hOther k hk

/-- At a point where the pivot partial is nonzero, the literal normal
map is a holomorphic local coordinate. Its inverse uses the equation
as the pivot coordinate, with no scaling. -/
theorem exists_analytic_normalPivotChart (P : MvPolynomial ι ℂ) (j : ι) (x : ι → ℂ)
    (h : eval x (pderiv j P) ≠ 0) :
    ∃ e : OpenPartialHomeomorph (ι → ℂ) (ι → ℂ), x ∈ e.source ∧ normalPivot P j x ∈ e.target ∧
      (e : (ι → ℂ) → (ι → ℂ)) = normalPivot P j ∧
      AnalyticAt ℂ (e.symm : (ι → ℂ) → (ι → ℂ)) (normalPivot P j x) ∧
      ∀ y ∈ e.target, eval (e.symm y) P = y j := by
  let l := normalPivotDerivative P j x
  have hi := normalPivotDerivative_injective P j x h
  let l' := ContinuousLinearEquiv.ofBijective l (LinearMap.ker_eq_bot.mpr hi)
    (LinearMap.range_eq_top.mpr ((LinearMap.injective_iff_surjective (f := l.toLinearMap)).mp hi))
  let hc : ContDiffAt ℂ ω (normalPivot P j) x := (analyticAt_normalPivot P j x).contDiffAt
  let hd : HasFDerivAt (normalPivot P j) l'.toContinuousLinearMap x := normalPivot_hasFDerivAt P j x
  have hn : (ω : WithTop ℕ∞) ≠ 0 := by decide
  let e := hc.toOpenPartialHomeomorph (normalPivot P j) hd hn
  refine ⟨e,hc.mem_toOpenPartialHomeomorph_source hd hn,
    hc.image_mem_toOpenPartialHomeomorph_target hd hn,rfl,(hc.to_localInverse hd hn).analyticAt,?_⟩
  intro y hy
  have hey := congrFun (e.right_inv hy) j
  change Function.update (e.symm y) j (eval (e.symm y) P) j = y j at hey
  rwa [Function.update_self] at hey

/-- The inverse normal-coordinate volume is divided by the actual
partial of the defining equation evaluated at the inverse image.
This identity holds pointwise, so the Jacobian is allowed to vary. -/
theorem analytic_normalPivot_inverseVolume (P : MvPolynomial ι ℂ) (j : ι)
    (e : OpenPartialHomeomorph (ι → ℂ) (ι → ℂ))
    (he : (e : (ι → ℂ) → (ι → ℂ)) = normalPivot P j)
    (y : ι → ℂ) (hy : y ∈ e.target)
    (hA : AnalyticAt ℂ (e.symm : (ι → ℂ) → (ι → ℂ)) y) :
    eval (e.symm y) (pderiv j P) ≠ 0 ∧
      ∀ v : ι → (ι → ℂ),
        (Matrix.of (fun i => fderiv ℝ (e.symm : (ι → ℂ) → (ι → ℂ)) y (v i))).det =
          (Matrix.of v).det / eval (e.symm y) (pderiv j P) := by
  have hEq : normalPivot P j ∘ (e.symm : (ι → ℂ) → (ι → ℂ)) =ᶠ[𝓝 y] id := by
    filter_upwards [e.open_target.mem_nhds hy] with z hz
    change normalPivot P j (e.symm z) = z
    rw [← he,e.right_inv hz]
  have hF := ((analyticAt_normalPivot P j (e.symm y)).differentiableAt.restrictScalars ℝ).hasFDerivAt
  have hG := (hA.differentiableAt.restrictScalars ℝ).hasFDerivAt
  have hD := (hF.comp y hG).congr_of_eventuallyEq hEq.symm
  have hDer : (fderiv ℝ (normalPivot P j) (e.symm y)).comp
    (fderiv ℝ (e.symm : (ι → ℂ) → (ι → ℂ)) y) = ContinuousLinearMap.id ℝ (ι → ℂ) := by
    exact hD.fderiv.symm.trans fderiv_id
  let J := eval (e.symm y) (pderiv j P)
  have hVol (v : ι → (ι → ℂ)) : (Matrix.of v).det =
      J * (Matrix.of (fun i => fderiv ℝ (e.symm : (ι → ℂ) → (ι → ℂ)) y (v i))).det := by
    let w (i : ι) := fderiv ℝ (e.symm : (ι → ℂ) → (ι → ℂ)) y (v i)
    have hw : (fun i => fderiv ℝ (normalPivot P j) (e.symm y) (w i)) = v := by
      funext i
      exact congrArg (fun l : (ι → ℂ) →L[ℝ] (ι → ℂ) => l (v i)) hDer
    have hh := normalPivot_volume P j (e.symm y) w
    rw [hw] at hh
    exact hh
  have hn : J ≠ 0 := by
    intro hn
    have hh := hVol (fun i => Pi.single i 1)
    have hI : Matrix.of (fun i : ι => Pi.single i (1 : ℂ)) = 1 := by
      ext i k
      simp [Matrix.one_apply,Pi.single_apply,eq_comm]
    rw [hI,Matrix.det_one,hn,zero_mul] at hh
    exact one_ne_zero hh
  refine ⟨hn,fun v => (eq_div_iff hn).mpr ?_⟩
  rw [mul_comm]
  exact (hVol v).symm

/-- At every regular point of the actual compact pivot equation there
is an analytic normal coordinate in which the pulled-back meromorphic
volume has denominator equal to that coordinate. Its holomorphic
numerator includes the inverse, variable transition Jacobian. -/
theorem exists_compactPivot_simplePole_normalVolume
    (A : CubicCoefficients ℂ) (b : Bool) (p : Fin 5) (u : ProjectivePatchIndex p → ℂ)
    (hz : eval (dehomogenizedLift p u) (cubicAnalyticChartPolynomial A b) = 0)
    (hreg : ¬ ∀ i, eval (dehomogenizedLift p u)
      (pderiv i (cubicAnalyticChartPolynomial A b)) = 0)
    (N : MvPolynomial (PivotIndex p) ℂ) :
    let P := pivotPolynomial A b p
    let x := pivotCoordinates p u
    ∃ (j : PivotIndex p) (e : OpenPartialHomeomorph (PivotIndex p → ℂ) (PivotIndex p → ℂ))
      (W : Opens (PivotIndex p → ℂ)) (g : (PivotIndex p → ℂ) → ℂ),
      x ∈ e.source ∧ normalPivot P j x ∈ W ∧ (W : Set (PivotIndex p → ℂ)) ⊆ e.target ∧
      (∀ y ∈ (W : Set (PivotIndex p → ℂ)), ∀ t ∈ Icc (0:ℝ) 1,
        Function.update y j (t • y j) ∈ W) ∧
      (e : (PivotIndex p → ℂ) → (PivotIndex p → ℂ)) = normalPivot P j ∧
      AnalyticOnNhd ℂ g W ∧
      (∀ y ∈ W, eval (e.symm y) P = y j) ∧
      (∀ y ∈ W, ∀ v : PivotIndex p → (PivotIndex p → ℂ),
        (eval (e.symm y) N / eval (e.symm y) P) *
          (Matrix.of (fun i => fderiv ℝ (e.symm : (PivotIndex p → ℂ) → (PivotIndex p → ℂ)) y (v i))).det =
        (g y / y j) * (Matrix.of v).det) := by
  let P := pivotPolynomial A b p
  let x := pivotCoordinates p u
  obtain ⟨j,hj⟩ := exists_pivotPolynomial_partial_ne_zero A b p u hz hreg
  obtain ⟨e,he,hT,hE,hA,hP⟩ := exists_analytic_normalPivotChart P j x hj
  let w := normalPivot P j x
  have hw : w j = 0 := by
    change Function.update x j (eval x P) j = 0
    rw [Function.update_self, eval_pivotPolynomial]
    exact hz
  have hT' : ∀ᶠ y in 𝓝 w, y ∈ e.target := e.open_target.mem_nhds hT
  have hE' : ∀ᶠ y in 𝓝 w,
      y ∈ e.target ∧ AnalyticAt ℂ (e.symm : (PivotIndex p → ℂ) → (PivotIndex p → ℂ)) y :=
    hT'.and hA.eventually_analyticAt
  obtain ⟨r,hr,hW⟩ := Metric.mem_nhds_iff.mp hE'
  let W : Opens (PivotIndex p → ℂ) := ⟨Metric.ball w r,Metric.isOpen_ball⟩
  have hContract (y : PivotIndex p → ℂ) (hy : y ∈ W) (t : ℝ) (ht : t ∈ Icc 0 1) :
      Function.update y j (t • y j) ∈ W := by
    change dist (Function.update y j (t • y j)) w < r
    have hy' : dist y w < r := hy
    rw [dist_pi_lt_iff hr] at hy' ⊢
    intro k
    by_cases hk : k = j
    · subst k
      rw [Function.update_self,hw,dist_zero_right,norm_smul,Real.norm_of_nonneg ht.1]
      have hj' := hy' j
      rw [hw,dist_zero_right] at hj'
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hj'
    · rw [Function.update_of_ne hk]
      exact hy' k
  let g (y : PivotIndex p → ℂ) := eval (e.symm y) N / eval (e.symm y) (pderiv j P)
  refine ⟨j,e,W,g,he,Metric.mem_ball_self hr,fun y hy => (hW hy).1,hContract,hE,?_,
    fun y hy => hP y (hW hy).1,?_⟩
  · intro y hy
    have hLocal := (hW hy).2
    have hN := analytic_normalPivot_inverseVolume P j e hE y (hW hy).1 hLocal
    exact ((analyticAt_eval N (e.symm y)).comp hLocal).div
      ((analyticAt_eval (pderiv j P) (e.symm y)).comp hLocal) hN.1
  · intro y hy v
    have hJ := analytic_normalPivot_inverseVolume P j e hE y (hW hy).1 (hW hy).2
    rw [hP y (hW hy).1,hJ.2 v]
    unfold g
    simp only [div_eq_mul_inv]
    ring

#print axioms normalPivot_volume
#print axioms exists_analytic_normalPivotChart
#print axioms analytic_normalPivot_inverseVolume
#print axioms exists_compactPivot_simplePole_normalVolume

end
end MumfordUpstream.CubicCompactPivotChart
