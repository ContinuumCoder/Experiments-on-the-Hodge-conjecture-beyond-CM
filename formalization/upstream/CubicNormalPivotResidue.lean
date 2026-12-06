import MumfordUpstream.CubicAnalyticNormalPivot
import MumfordUpstream.LogarithmicNormalTopForm

/-! Split the actual analytic pivot coordinate and remove the closed
regular term from the transformed top pole. -/

namespace MumfordUpstream.CubicCompactPivotChart

open Matrix Set TopologicalSpace MvPolynomial
open Mumford.Cubic
open Mumford.CubicDivisorTransition (CubicCoefficients)
open MumfordUpstream.CubicAmbientTopology (cubicAnalyticChartPolynomial)
open MumfordUpstream.LogarithmicMeridian
open OAI.Analysis.DifferentialForms.Manifold
open scoped ContDiff Manifold

noncomputable section

set_option maxHeartbeats 1850000
set_option backward.isDefEq.respectTransparency false

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private def splitPivot (j : ι) :
    (ι → ℂ) ≃L[ℂ] (({k : ι // k ≠ j} → ℂ) × ℂ) where
  toFun x := (fun k => x k.val,x j)
  invFun y k := if h : k = j then y.2 else y.1 ⟨k,h⟩
  left_inv x := by
    funext k
    change (if h : k = j then x j else x k) = x k
    by_cases h : k = j <;> simp [h]
  right_inv y := by
    apply Prod.ext
    · funext k
      change (if h : k.val = j then y.2 else y.1 ⟨k.val,h⟩) = y.1 k
      exact dite_eq_right k.property
    · exact dite_eq_left rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun := (continuous_pi fun k => continuous_apply k.val).prodMk (continuous_apply j)
  continuous_invFun := by
    apply continuous_pi
    intro k
    by_cases h : k = j
    · simpa only [dite_eq_left h] using
        (continuous_snd : Continuous fun y : (({i : ι // i ≠ j} → ℂ) × ℂ) => y.2)
    · simp only [dite_eq_right h]
      exact (continuous_apply (⟨k,h⟩ : {i : ι // i ≠ j})).comp
        (continuous_fst : Continuous fun y : (({i : ι // i ≠ j} → ℂ) × ℂ) => y.1)

omit [Fintype ι] in
private theorem splitPivot_symm_update (j : ι)
    (y : ({k : ι // k ≠ j} → ℂ) × ℂ) (s : ℂ) :
    (splitPivot j).symm (y.1,s) = Function.update ((splitPivot j).symm y) j s := by
  funext k
  by_cases h : k = j
  · subst k
    rw [Function.update_self]
    exact dite_eq_left rfl
  · rw [Function.update_of_ne h]
    change (if hk : k = j then s else y.1 ⟨k,hk⟩) =
      (if hk : k = j then y.2 else y.1 ⟨k,hk⟩)
    rw [dite_eq_right h,dite_eq_right h]

/-- The genuinely holomorphic coefficient in a pivot chart has an
extending regular quotient after subtraction of its normal-section
value. The pivot may be any coordinate. -/
theorem exists_holomorphic_pivotQuotient (j : ι) (W : Opens (ι → ℂ))
    (hW : ∀ y ∈ (W : Set (ι → ℂ)), ∀ t ∈ Icc (0:ℝ) 1, Function.update y j (t • y j) ∈ W)
    (g : (ι → ℂ) → ℂ) (hg : AnalyticOnNhd ℂ g W) :
    ∃ k : (ι → ℂ) → ℂ, ContDiffOn ℝ ∞ k W ∧ DifferentiableOn ℂ k W ∧
      ∀ y ∈ W, g y - g (Function.update y j 0) = y j * k y := by
  let s := splitPivot j
  let U : Opens (({k : ι // k ≠ j} → ℂ) × ℂ) :=
    ⟨s.symm ⁻¹' W,s.symm.continuous.isOpen_preimage _ W.isOpen⟩
  have hU : ∀ z ∈ (U : Set (({k : ι // k ≠ j} → ℂ) × ℂ)), ∀ t ∈ Icc (0:ℝ) 1,
      (z.1,t • z.2) ∈ U := by
    intro z hz t ht
    change s.symm (z.1,t • z.2) ∈ W
    rw [splitPivot_symm_update]
    have he : s.symm z j = z.2 := dite_eq_left rfl
    rw [← he]
    exact hW _ hz t ht
  have hHol : AnalyticOnNhd ℂ (g ∘ s.symm) U := fun z hz =>
    (hg _ hz).comp (s.symm.toContinuousLinearMap.analyticAt z)
  let l := s.toContinuousLinearMap
  obtain ⟨k,hk,hhol,hkSplit⟩ := exists_holomorphic_normalQuotient U hU (g ∘ s.symm) hHol
  have hs : Set.MapsTo s (W : Set (ι → ℂ)) U := by
    intro y hy
    change s.symm (s y) ∈ W
    rwa [s.symm_apply_apply]
  refine ⟨k ∘ s,hk.comp (l.restrictScalars ℝ).contDiff.contDiffOn hs,
    hhol.comp l.differentiable.differentiableOn hs,?_⟩
  intro y hy
  have h := hkSplit (s y) (hs hy)
  change g (s.symm (s y)) - g (s.symm ((s y).1,0)) = y j * k (s y) at h
  have hz : s.symm ((s y).1,0) = Function.update (s.symm (s y)) j 0 :=
    splitPivot_symm_update j (s y) 0
  rw [hz,s.symm_apply_apply] at h
  exact h

/-- Identify the five alternating slots with the five pivot coordinates. -/
def pivotCoordinateOrder (p : Fin 5) : PivotIndex p ≃ Fin 5 :=
  Fintype.equivFinOfCardEq (by fin_cases p <;> decide)

/-- The determinant used in the ordinary Jacobian calculation,
written as the native complex alternating top volume. -/
def pivotCoordinateVolume (p : Fin 5) : (PivotIndex p → ℂ) [⋀^Fin 5]→L[ℂ] ℂ :=
  { (Pi.basisFun ℂ (PivotIndex p)).det.domDomCongr (pivotCoordinateOrder p) with
    cont := by
      change Continuous (fun v : Fin 5 → PivotIndex p → ℂ =>
        (Pi.basisFun ℂ (PivotIndex p)).det (v ∘ pivotCoordinateOrder p))
      simp only [Pi.basisFun_det_apply]
      simp_rw [Matrix.det_apply']
      exact continuous_finsetSum _ (fun σ _ => continuous_const.mul
        (continuous_finsetProd _ (fun i _ =>
          (continuous_apply i).comp (continuous_apply (pivotCoordinateOrder p (σ i)))))) }

theorem pivotCoordinateVolume_apply (p : Fin 5) (v : PivotIndex p → (PivotIndex p → ℂ)) :
    pivotCoordinateVolume p (v ∘ (pivotCoordinateOrder p).symm) = (Matrix.of v).det := by
  change (Pi.basisFun ℂ (PivotIndex p)).det ((v ∘ (pivotCoordinateOrder p).symm) ∘
    pivotCoordinateOrder p) = _
  have h : (v ∘ (pivotCoordinateOrder p).symm) ∘ pivotCoordinateOrder p = v := by
    funext i
    simp
  rw [h,Pi.basisFun_det_apply]

/-- An actual scalar simple-pole top volume in the compact pivot chart
has a holomorphic numerator in normal coordinates and a closed
extending correction. -/
theorem exists_compactPivot_simplePole_residueVolume
    (A : CubicCoefficients ℂ) (b : Bool) (p : Fin 5) (u : ProjectivePatchIndex p → ℂ)
    (hz : eval (dehomogenizedLift p u) (cubicAnalyticChartPolynomial A b) = 0)
    (hreg : ¬ ∀ i, eval (dehomogenizedLift p u) (pderiv i (cubicAnalyticChartPolynomial A b)) = 0)
    (N : MvPolynomial (PivotIndex p) ℂ) :
    let P := pivotPolynomial A b p
    let x := pivotCoordinates p u
    ∃ (j : PivotIndex p) (e : OpenPartialHomeomorph (PivotIndex p → ℂ) (PivotIndex p → ℂ))
      (W : Opens (PivotIndex p → ℂ)) (g k : (PivotIndex p → ℂ) → ℂ) (hk : ContDiffOn ℝ ∞ k W),
      x ∈ e.source ∧ normalPivot P j x ∈ W ∧
      (∀ y ∈ (W : Set (PivotIndex p → ℂ)), ∀ t ∈ Icc (0:ℝ) 1,
        Function.update y j (t • y j) ∈ W) ∧
      AnalyticOnNhd ℂ g W ∧
      Algebra.SmoothManifoldForm.d (scalarTopForm W (pivotCoordinateVolume p) k hk) = 0 ∧
      (∀ y ∈ W, eval (e.symm y) P = y j) ∧
      (∀ y ∈ W, y j ≠ 0 → ∀ v : PivotIndex p → (PivotIndex p → ℂ),
        (eval (e.symm y) N / eval (e.symm y) P) *
          (Matrix.of (fun i => fderiv ℝ (e.symm : (PivotIndex p → ℂ) → (PivotIndex p → ℂ)) y (v i))).det =
        (g (Function.update y j 0) / y j + k y) * (Matrix.of v).det) := by
  obtain ⟨j,e,W,g,hx,hy,_,hW,_,hg,hNormal,hVolume⟩ :=
    exists_compactPivot_simplePole_normalVolume A b p u hz hreg N
  obtain ⟨k,hk,hh,hSplit⟩ := exists_holomorphic_pivotQuotient j W hW g hg
  have hDim : Module.finrank ℂ (PivotIndex p → ℂ) < 5 + 1 := by
    rw [Module.finrank_fintype_fun_eq_card]
    fin_cases p <;> decide
  refine ⟨j,e,W,g,k,hk,hx,hy,hW,hg,scalarTopForm_closed W (pivotCoordinateVolume p) k hk hh hDim,hNormal,?_⟩
  intro y hzy hn v
  rw [hVolume y hzy v]
  have he : g y = g (Function.update y j 0) + y j * k y := by
    have h := hSplit y hzy
    linear_combination h
  rw [he,add_div,mul_comm (y j),mul_div_cancel_right₀ _ hn]

#print axioms exists_holomorphic_pivotQuotient
#print axioms pivotCoordinateVolume_apply
#print axioms exists_compactPivot_simplePole_residueVolume

end
end MumfordUpstream.CubicCompactPivotChart
