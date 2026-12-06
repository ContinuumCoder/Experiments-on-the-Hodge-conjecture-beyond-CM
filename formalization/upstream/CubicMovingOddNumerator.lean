import MumfordUpstream.CubicTopNumeratorHomogeneity
import MumfordUpstream.CubicHomogeneousSign

/-! The actual covering involution forces the numerator of an odd
moving double pole to be even in the covering coordinate. -/

namespace MumfordUpstream.CubicAmbientTopology

open CategoryTheory TopologicalSpace Set
open Mumford.Cubic Mumford.CubicPlaneConfiguration Mumford.Cubic.HolomorphicPoleCharts
open MumfordUpstream.CubicProjectiveTopology MumfordUpstream.ProjectiveHypersurfaceFilteredPoles
open OAI.AlgebraicGeometry.Comparison.Betti
open scoped ContDiff Manifold

noncomputable section

set_option maxHeartbeats 3700000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private abbrev A (q : CubicPlaneParameter) := movingCubicDivisorAtlas q
private abbrev O (q : CubicPlaneParameter) := (⊤ : Opens ambientTop) ⊓ movingCubicComplement q
private abbrev a : AmbientChartIndex := finiteEChart
private abbrev V (q : CubicPlaneParameter) := divisorChartPreimage (A q) a ⊤
private abbrev T (q : CubicPlaneParameter) := V q ⊓ divisorChartComplement (A q) a

def movingSignOnWholeComplement (q : CubicPlaneParameter) : O q → O q := fun x =>
  ⟨ambientSignHomeomorphism x.val,trivial,fun h =>
    x.property.2 ((ambientSign_mem_cubicAnalyticLocus_iff _ x.val).mp h)⟩

theorem movingSignOnWholeComplement_holomorphic (q : CubicPlaneParameter) :
    ContMDiff 𝓘(ℂ, AmbientModel) 𝓘(ℂ, AmbientModel) ∞ (movingSignOnWholeComplement q) := by
  rw [← ContMDiff.subtypeVal_comp_iff]
  exact (ambientSignHomeomorphism_contMDiff ∞).comp contMDiff_subtype_val

def movingGlobalComplementSign (q : CubicPlaneParameter) (p : ℕ) :
    Holomorphic.DeRhamComplex.forms AmbientModel (O q) p →ₗ[ℂ]
      Holomorphic.DeRhamComplex.forms AmbientModel (O q) p :=
  Holomorphic.HolomorphicPullback.pullback (movingSignOnWholeComplement q)
    (movingSignOnWholeComplement_holomorphic q) p

private def movingSignOnChart (q : CubicPlaneParameter) : V q → V q :=
  fun x => ⟨modelSign a x.val,trivial⟩

private theorem movingSignOnChart_holomorphic (q : CubicPlaneParameter) :
    ContMDiff 𝓘(ℂ, AmbientModel) 𝓘(ℂ, AmbientModel) ∞ (movingSignOnChart q) := by
  rw [← ContMDiff.subtypeVal_comp_iff]
  exact (modelSign_contDiff a ∞).contMDiff.comp contMDiff_subtype_val

private def movingSignOnChartComplement (q : CubicPlaneParameter) : T q → T q := fun x =>
  ⟨modelSign a x.val,trivial,by
    change cubicAnalyticEquation (coefficients q.rows q.2) a (modelSign a x.val) ≠ 0
    rw [cubicAnalyticEquation_modelSign]
    exact mul_ne_zero (pow_ne_zero _ (fibreSignCoefficient_ne_zero a.2)) x.property.2⟩

private theorem movingSignOnChartComplement_holomorphic (q : CubicPlaneParameter) :
    ContMDiff 𝓘(ℂ, AmbientModel) 𝓘(ℂ, AmbientModel) ∞ (movingSignOnChartComplement q) := by
  rw [← ContMDiff.subtypeVal_comp_iff]
  exact (modelSign_contDiff a ∞).contMDiff.comp contMDiff_subtype_val

private theorem movingDivisorChartPullback_sign (q : CubicPlaneParameter) (p : ℕ)
    (form : Holomorphic.DeRhamComplex.forms AmbientModel (O q) p) :
    divisorChartPullback (A q) a ⊤ (V q) le_rfl p (movingGlobalComplementSign q p form) =
      Holomorphic.HolomorphicPullback.pullback (movingSignOnChartComplement q)
        (movingSignOnChartComplement_holomorphic q) p (divisorChartPullback (A q) a ⊤ (V q) le_rfl p form) := by
  unfold divisorChartPullback movingGlobalComplementSign
  rw [← Holomorphic.HolomorphicPullback.pullback_comp,← Holomorphic.HolomorphicPullback.pullback_comp]
  have hSame (f f' : T q → O q)
      (hf : ContMDiff 𝓘(ℂ, AmbientModel) 𝓘(ℂ, AmbientModel) ∞ f)
      (hf' : ContMDiff 𝓘(ℂ, AmbientModel) 𝓘(ℂ, AmbientModel) ∞ f') (he : f = f') :
      Holomorphic.HolomorphicPullback.pullback f hf p form = Holomorphic.HolomorphicPullback.pullback f' hf' p form := by
    subst f'
    rfl
  exact hSame _ _ _ _ (funext fun x => Subtype.ext (ambientSignHomeomorphism_chart a x.val))

private theorem movingChartPole_sign (q : CubicPlaneParameter) (p k : ℕ)
    (η : Holomorphic.DeRhamComplex.forms AmbientModel (V q) p) :
    divisorChartPole (A q) a p k (V q)
      (Holomorphic.HolomorphicPullback.pullback (movingSignOnChart q) (movingSignOnChart_holomorphic q) p η) =
    Holomorphic.HolomorphicPullback.pullback (movingSignOnChartComplement q)
      (movingSignOnChartComplement_holomorphic q) p (divisorChartPole (A q) a p k (V q) η) := by
  let F := (A q).equation a
  let hF := (A q).equationHolomorphic a
  let j : T q → V q := Opens.inclusion inf_le_left
  let g := movingSignOnChart q
  let g' := movingSignOnChartComplement q
  let hg := movingSignOnChart_holomorphic q
  let hg' := movingSignOnChartComplement_holomorphic q
  let one : C^∞⟮𝓘(ℂ, AmbientModel), V q; 𝓘(ℂ), ℂ⟯ := 1
  have hOne (x : V q) : one x ≠ 0 := one_ne_zero
  have he (x : V q) : F (g x).val = one x * F x.val := by
    change cubicAnalyticEquation (coefficients q.rows q.2) a (modelSign a x.val) =
      (1 : ℂ) * cubicAnalyticEquation (coefficients q.rows q.2) a x.val
    rw [cubicAnalyticEquation_modelSign]
    norm_num [a,finiteEChart,fibreSignCoefficient]
  rw [divisorChartPole_eq_divideHolomorphicForm]
  have hp := divideHolomorphicForm_pullback_of_factor F hF (show T q ≤ V q from inf_le_left) (fun _ x => x.2)
    F hF (show T q ≤ V q from inf_le_left) (fun _ x => x.2) g g' hg hg' rfl one hOne he p k η
  have hFactor : (one ^ k).comp ⟨j,contMDiff_inclusion inf_le_left⟩ = 1 := by
    apply ContMDiffMap.ext
    intro x
    change (1 : ℂ)^k = 1
    simp
  rw [hFactor,one_smul] at hp
  exact hp

private theorem movingFirstChartNumerator_odd (q : CubicPlaneParameter) (S : Set CompactAmbient)
    (form : Holomorphic.DeRhamComplex.forms AmbientModel (O q) 5)
    (h : PoleTest (A q) 5 2 S ⊤ form) (hOdd : movingGlobalComplementSign q 5 form = -form) :
    Holomorphic.HolomorphicPullback.pullback (movingSignOnChart q) (movingSignOnChart_holomorphic q) 5
      (movingTopChartNumerators q S form h a) = -(movingTopChartNumerators q S form h a) := by
  change Holomorphic.HolomorphicPullback.pullback (movingSignOnChart q) (movingSignOnChart_holomorphic q) 5
    (movingGlobalChartNumerator q a 5 2 S form h) = -(movingGlobalChartNumerator q a 5 2 S form h)
  apply divisorChartPole_injective (A q) a (movingCubic_chartComplement_dense q a) 5 2 (V q)
  rw [movingChartPole_sign,map_neg,← movingGlobalChartNumerator_fraction q a 5 2 S form h,
    ← movingDivisorChartPullback_sign,hOdd,map_neg]

abbrev movingDoublePoleCharts (q : CubicPlaneParameter) (S : Set CompactAmbient)
    (form : Holomorphic.DeRhamComplex.forms AmbientModel (O q) 5)
    (h : PoleTest (A q) 5 2 S ⊤ form) :=
  topPoleNumeratorCharts (movingTopChartNumerators q S form h) (movingTopChartNumerators_transition q S form h)

private theorem movingFiniteNumerator_sign_on_first_chart (q : CubicPlaneParameter) (S : Set CompactAmbient)
    (form : Holomorphic.DeRhamComplex.forms AmbientModel (O q) 5)
    (h : PoleTest (A q) 5 2 S ⊤ form) (hOdd : movingGlobalComplementSign q 5 form = -form)
    (t : ℂ) (w : Fibre) (hw : w 0 ≠ 0) :
    (movingDoublePoleCharts q S form h).finite (t,coverSign w) = (movingDoublePoleCharts q S form h).finite (t,w) := by
  let F := movingTopChartNumerators q S form h
  let hT := movingTopChartNumerators_transition q S form h
  let x := homogeneousChartLift 0 (t,w)
  let e := normalizedPatchFrame 0
  let y : V q := ⟨x,trivial⟩
  have hd : DifferentiableAt ℂ (modelSign a) x := ((modelSign_contDiff a 1).differentiable (by norm_num)) x
  have he := congrArg (fun η : Holomorphic.DeRhamComplex.forms AmbientModel (V q) 5 =>
    (holomorphicChartCoefficients (V q) 5 η).val y e) (movingFirstChartNumerator_odd q S form h hOdd)
  rw [holomorphicChartCoefficients_pullback (movingSignOnChart q) (movingSignOnChart_holomorphic q)
    (modelSign a) (fun _ => rfl) 5 _ y hd e, (hd.hasFDerivAt.restrictScalars ℝ).fderiv] at he
  have hneg : (holomorphicChartCoefficients (V q) 5 (-F a)).val y e =
      -(holomorphicChartCoefficients (V q) 5 (F a)).val y e := by
    change (Holomorphic.CoefficientMem.formToHolomorphicCoefficients (V q) 5 (-F a)).val y e =
      -(Holomorphic.CoefficientMem.formToHolomorphicCoefficients (V q) 5 (F a)).val y e
    rw [map_neg]
    rfl
  rw [hneg] at he
  change chartTopNumeratorValue F a (fun i => fderiv ℂ (modelSign a) x (e i)) (modelSign a x) =
    -chartTopNumeratorValue F a e x at he
  rw [chartTopNumeratorValue_top_of_basis F a e,
    show e.det (fun i => fderiv ℂ (modelSign a) x (e i)) = -1 from determinant_fderiv_modelSign_zero false x,
    mul_neg_one] at he
  have hcoef := neg_injective he
  have hzero : coverSign w 0 = w 0 := by simp [coverSign]
  have hw' : (t,coverSign w).2 0 ≠ 0 := fun h => hw (hzero.symm.trans h)
  change gluedTopNumerator F false (t,coverSign w) = gluedTopNumerator F false (t,w)
  rw [gluedTopNumerator_eq_chart F hT false (t,coverSign w) 0 hw',
    gluedTopNumerator_eq_chart F hT false (t,w) 0 hw]
  unfold topNumeratorOnHomogeneousChart
  change ((-1 : ℂ)^(0 : ℕ) * coverSign w 0) *
      chartTopNumeratorValue F a e (homogeneousChartLift 0 (t,coverSign w)) =
    ((-1 : ℂ)^(0 : ℕ) * w 0) * chartTopNumeratorValue F a e x
  rw [hzero,← homogeneousChartLift_sign_zero false t w]
  exact congrArg (fun v : ℂ => ((-1 : ℂ)^(0 : ℕ) * w 0) * v) hcoef

theorem movingDoublePoleNumerator_finite_sign_invariant (q : CubicPlaneParameter) (S : Set CompactAmbient)
    (form : Holomorphic.DeRhamComplex.forms AmbientModel (O q) 5)
    (h : PoleTest (A q) 5 2 S ⊤ form) (hOdd : movingGlobalComplementSign q 5 form = -form) (t : ℂ) (w : Fibre) :
    (movingDoublePoleCharts q S form h).finite (t,coverSign w) = (movingDoublePoleCharts q S form h).finite (t,w) := by
  obtain ⟨p,_,he⟩ := (movingDoublePoleCharts q S form h).exists_polynomial_coefficients
  let test : Fibre := ![1,0,0,0,1]
  have hTest : (movingDoublePoleCharts q S form h).finite (t,coverSign test) =
      (movingDoublePoleCharts q S form h).finite (t,test) :=
    movingFiniteNumerator_sign_on_first_chart q S form h hOdd t test one_ne_zero
  rw [he,he] at hTest
  have hCover : (p 4).eval t = 0 := by
    simp [test,coverSign,Fin.sum_univ_succ] at hTest
    linear_combination (-1 / 2 : ℂ) * hTest
  rw [he,he]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i = 4
  · subst i
    rw [hCover,mul_zero,mul_zero]
  · simp [coverSign,hi]

/-- An odd actual global moving double-pole form has precisely the
four-coefficient polynomial numerator of the moving jet calculation. -/
theorem movingOddDoublePoleNumerator_exists (q : CubicPlaneParameter) (S : Set CompactAmbient)
    (form : Holomorphic.DeRhamComplex.forms AmbientModel (O q) 5)
    (h : PoleTest (A q) 5 2 S ⊤ form) (hOdd : movingGlobalComplementSign q 5 form = -form) :
    ∃ N : OddNumerator ℂ, ∀ t : ℂ, ∀ w : Fibre,
      (movingDoublePoleCharts q S form h).finite (t,w) =
        w 0 * N.A.eval t + w 3 * N.B.eval t + w 1 * N.C.eval t + w 2 * N.D.eval t :=
  (movingDoublePoleCharts q S form h).exists_oddNumerator
    (movingDoublePoleNumerator_finite_sign_invariant q S form h hOdd)

#print axioms movingOddDoublePoleNumerator_exists

end
end MumfordUpstream.CubicAmbientTopology
