import Mumford.CyclicPeriodMovingRootDerivative
import Mathlib.Analysis.Analytic.Linear

/-! The genuine reciprocal Kummer coordinate has the branch-weighted
Fréchet differential in all tangent directions at once. -/

namespace Mumford.CyclicPeriodField

open Polynomial Mumford.Cubic Filter Topology Set

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A nearby configuration obtained by an affine linear variation of the
ordered branch points. In a fixed-three slice `L` vanishes at the three
fixed indices. -/
def affineBranchConfiguration (p : IncidenceIndex → ℂ)
    (L : E →L[ℂ] (IncidenceIndex → ℂ)) (x : E) (i : IncidenceIndex) : ℂ :=
  p i + L x i

theorem affineBranchConfiguration_analytic (p : IncidenceIndex → ℂ)
    (L : E →L[ℂ] (IncidenceIndex → ℂ)) (x : E) (i : IncidenceIndex) :
    AnalyticAt ℂ (fun z => affineBranchConfiguration p L z i) x :=
  analyticAt_const.add (((ContinuousLinearMap.proj i).comp L).analyticAt x)

@[simp] theorem affineBranchConfiguration_zero (p : IncidenceIndex → ℂ)
    (L : E →L[ℂ] (IncidenceIndex → ℂ)) : affineBranchConfiguration p L 0 = p := by
  funext i
  simp [affineBranchConfiguration]

/-- The continuous linear operator obtained by varying the branch points
in the reciprocal covering coordinate at `(t,y)`. -/
def reciprocalBranchDifferential (b : CoverType) (p : IncidenceIndex → ℂ)
    (L : E →L[ℂ] (IncidenceIndex → ℂ)) (t y : ℂ) : E →L[ℂ] ℂ :=
  y⁻¹ • ∑ i : IncidenceIndex,
    (periodWeight b i / (t-p i)) • ((ContinuousLinearMap.proj i).comp L)

theorem reciprocalBranchDifferential_apply (b : CoverType) (p : IncidenceIndex → ℂ)
    (L : E →L[ℂ] (IncidenceIndex → ℂ)) (t y : ℂ) (v : E) :
    reciprocalBranchDifferential b p L t y v =
      (∑ i : IncidenceIndex, periodWeight b i * L v i / (t-p i)) / y := by
  simp only [reciprocalBranchDifferential,smul_apply,
    sum_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.proj_apply,
    smul_eq_mul]
  rw [div_eq_mul_inv,mul_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [div_eq_mul_inv,div_eq_mul_inv]
  ring

/-- The branch equation forces the Fréchet differential of the actual
analytic reciprocal coordinate. The one-variable calculation is applied
on every affine line through the parameter. -/
theorem hasFDerivAt_reciprocalCoveringCoordinate (b : CoverType) (p : IncidenceIndex → ℂ)
    (L : E →L[ℂ] (IncidenceIndex → ℂ)) (x : E) (t : ℂ) (Y : E → ℂ)
    (hY : AnalyticAt ℂ Y x) (hY₀ : Y x ≠ 0)
    (hEq : (fun z => (Y z)^b.coverDegree) =ᶠ[𝓝 x]
      (fun z => (coverBranchPolynomial b (affineBranchConfiguration p L z)).eval t)) :
    HasFDerivAt (fun z => (Y z)⁻¹)
      (reciprocalBranchDifferential b (affineBranchConfiguration p L x) L t (Y x)) x := by
  let P := affineBranchConfiguration p L x
  let f (z : E) := (Y z)⁻¹
  have hf : AnalyticAt ℂ f x := hY.inv hY₀
  let D := fderiv ℂ f x
  have hD : HasFDerivAt f D x := hf.differentiableAt.hasFDerivAt
  have ht : t ∉ Set.range P := by
    have hh : (Y x)^b.coverDegree = (coverBranchPolynomial b (fun i => P i+0*0)).eval t := by
      simpa only [zero_mul,add_zero] using hEq.self_of_nhds
    simpa only [zero_mul,add_zero] using unbranched_at_parameter b P (fun _ => 0) 0 t (Y x) hY₀ hh
  suffices h : D = reciprocalBranchDifferential b P L t (Y x) by rw [← h]; exact hD
  ext v
  let line (z : ℂ) := x + z • v
  have hl₀ : line 0 = x := by simp [line]
  have hl : AnalyticAt ℂ line 0 := analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have hld : HasDerivAt line v 0 := by
    simpa only [line,id_eq,one_smul] using
      (((hasDerivAt_id (0:ℂ)).smul_const v).const_add x)
  let y := Y ∘ line
  have hy : AnalyticAt ℂ y 0 := hY.comp_of_eq hl hl₀
  have hy₀ : y 0 ≠ 0 := by simpa only [y,Function.comp_apply,hl₀] using hY₀
  have he : (fun z => (y z)^b.coverDegree) =ᶠ[𝓝 (0:ℂ)]
      (fun z => (coverBranchPolynomial b (fun i => P i+z*L v i)).eval t) := by
    have hLineTendsto : Tendsto line (𝓝 (0:ℂ)) (𝓝 x) := hl₀ ▸ hl.continuousAt.tendsto
    have hPull' : ∀ᶠ z in 𝓝 (0:ℂ),
        (Y (line z))^b.coverDegree =
          (coverBranchPolynomial b (affineBranchConfiguration p L (line z))).eval t :=
      hLineTendsto.eventually hEq
    filter_upwards [hPull'] with z hz
    change (Y (line z))^b.coverDegree = _
    rw [hz]
    congr 2
    funext i
    simp [P,line,affineBranchConfiguration,map_add,map_smul,Pi.add_apply,Pi.smul_apply,
      smul_eq_mul,add_assoc]
  have hDirection := hasDerivAt_reciprocal_of_varying_cover b P (L v) t ht y hy hy₀ he
  rw [periodVelocityPolynomial_eval_divisor b P (L v) t ht] at hDirection
  have hLine := hD.comp_hasDerivAt_of_eq 0 hld hl₀.symm
  have hFormula : reciprocalBranchDifferential b P L t (Y x) v =
      (∑ i : IncidenceIndex, periodWeight b i * L v i / (t-P i)) / Y x :=
    reciprocalBranchDifferential_apply b P L t (Y x) v
  rw [hFormula]
  apply hLine.unique
  simpa only [Function.comp_def,f,y,hl₀] using hDirection

#print axioms hasFDerivAt_reciprocalCoveringCoordinate

end

end Mumford.CyclicPeriodField
