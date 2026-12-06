import MumfordUpstream.CubicMovingOddNumerator
import MumfordUpstream.CubicMovingLocalPoleJets

/-! The polynomial numerator of a global odd moving pole is the
actual numerator in the finite chart, including at both moving marks. -/

namespace MumfordUpstream.CubicAmbientTopology

open CategoryTheory TopologicalSpace Set MvPolynomial
open Mumford.Cubic Mumford.CubicPlaneConfiguration
open MumfordUpstream.CubicProjectiveTopology MumfordUpstream.CubicAnalyticJets
open MumfordUpstream.ProjectiveHypersurfaceFilteredPoles
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.Analysis.DifferentialForms.Manifold
open scoped ContDiff Manifold

noncomputable section

set_option maxHeartbeats 3800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] ComplexCharts.complexManifold_isRealSmooth

private abbrev A (q : CubicPlaneParameter) := movingCubicDivisorAtlas q
private abbrev O (q : CubicPlaneParameter) := (⊤ : Opens ambientTop) ⊓ movingCubicComplement q
private abbrev V (q : CubicPlaneParameter) (a : AmbientChartIndex) := divisorChartPreimage (A q) a ⊤
private abbrev T (q : CubicPlaneParameter) := divisorChartComplement (A q) finiteEChart
private abbrev Vol := normalizedPatchFrame 0

private def finiteHomogeneousCoordinates (x : WitnessAffineCoordinates) : ℂ × Fibre :=
  (x 0,![1,x 1,x 2,x 3,x 4])

private theorem finiteHomogeneousCoordinates_lift (x : WitnessAffineCoordinates) :
    homogeneousChartLift 0 (finiteHomogeneousCoordinates x) = witnessAffineToAmbientModel x := by
  unfold homogeneousChartLift witnessAffineToAmbientModel
  apply congrArg (modelToPatch 0).symm
  funext j
  obtain ⟨j,hj⟩ := j
  fin_cases j
  · rfl
  · exact False.elim (hj rfl)
  · change x 1 / 1 = x 1
    exact div_one _
  · change x 2 / 1 = x 2
    exact div_one _
  · change x 3 / 1 = x 3
    exact div_one _
  · change x 4 / 1 = x 4
    exact div_one _

variable (q : CubicPlaneParameter) (S : Set CompactAmbient)
  (form : Holomorphic.DeRhamComplex.forms AmbientModel (O q) 5)
  (h : PoleTest (A q) 5 2 S ⊤ form)
  (N : OddNumerator ℂ)
  (hN : ∀ t w, (movingDoublePoleCharts q S form h).finite (t,w) =
    w 0 * N.A.eval t + w 3 * N.B.eval t + w 1 * N.C.eval t + w 2 * N.D.eval t)

private abbrev Q := movingTopChartNumerators q S form h

include hN in
theorem movingOddNumeratorValue_eq (u : WitnessAffineCoordinates) :
    chartTopNumeratorValue (Q q S form h) finiteEChart Vol (witnessAffineToAmbientModel u) =
      (N.numerator (u 3) (u 1) (u 2)).eval (u 0) := by
  let Q := Q q S form h
  let p := finiteHomogeneousCoordinates u
  have he := gluedTopNumerator_eq_chart Q (movingTopChartNumerators_transition q S form h) false p 0 (one_ne_zero : (1 : ℂ) ≠ 0)
  change (movingDoublePoleCharts q S form h).finite (u 0,p.2) = _ at he
  rw [hN,topNumeratorOnHomogeneousChart,finiteHomogeneousCoordinates_lift] at he
  simpa [p,finiteHomogeneousCoordinates,OddNumerator.numerator,finiteEChart] using he.symm

/-- Pullback of the entire moving pole to an actual open part of the
common finite chart. -/
def movingFinitePoleChartForm (W : Opens AmbientModel) :
    Holomorphic.DeRhamComplex.forms AmbientModel (↥(W ⊓ T q)) 5 :=
  divisorChartPullback (A q) finiteEChart ⊤ W (fun _ _ => trivial) 5 form

include hN in
theorem movingFinitePoleChart_coefficients (W : Opens AmbientModel) (j : Fin 2)
    (x : ↥(W ⊓ T q)) (v : Fin 5 → AmbientModel) :
    (holomorphicChartCoefficients (W ⊓ T q) 5 (movingFinitePoleChartForm q form W)).val x v =
      (eval ((witnessAffineToAmbientModel.symm x.val) - actualFramedCenter q.rows q.2 j)
        (witnessOddAffineNumerator N (actualFramedCenter q.rows q.2 j)) /
        (cubicAnalyticEquation (coefficients q.rows q.2) finiteEChart x.val)^2) * Vol.det v := by
  let V := V q finiteEChart
  let hW : W ≤ V := fun _ _ => trivial
  let η := movingGlobalChartNumerator q finiteEChart 5 2 S form h
  let F := (A q).equation finiteEChart
  have he : movingFinitePoleChartForm q form W =
      divisorChartPole (A q) finiteEChart 5 2 W (holomorphicOpenRestriction hW 5 η) := by
    have hR := divisorChartPullback_restrict (A q) finiteEChart 5 (le_rfl : (⊤ : Opens ambientTop) ≤ ⊤)
      hW le_rfl hW form
    have hId : holomorphicOpenRestriction (inf_le_inf_right (movingCubicComplement q)
        (le_rfl : (⊤ : Opens ambientTop) ≤ ⊤)) 5 form = form :=
      Holomorphic.HolomorphicPullback.pullback_id 5 form
    rw [hId,movingGlobalChartNumerator_fraction q finiteEChart 5 2 S form h,divisorChartPole_restrict] at hR
    exact hR
  rw [he,divisorChartPole_eq_divideHolomorphicForm]
  rw [divideHolomorphicForm_coefficientValue,holomorphicChartCoefficients_restrict]
  change (F x.val)⁻¹ ^ 2 * chartTopNumeratorValue (Q q S form h) finiteEChart v x.val = _
  rw [chartTopNumeratorValue_top_of_basis _ _ Vol]
  let u := witnessAffineToAmbientModel.symm x.val
  have hv : u = actualFramedCenter q.rows q.2 j + (u - actualFramedCenter q.rows q.2 j) := by abel
  have hvalue := movingOddNumeratorValue_eq q S form h N hN u
  rw [ContinuousLinearEquiv.apply_symm_apply] at hvalue
  rw [hvalue,witnessOddAffineNumerator_eval,← hv]
  change (F x.val)⁻¹ ^ 2 * ((N.numerator (u 3) (u 1) (u 2)).eval (u 0) * Vol.det v) =
    ((N.numerator (u 3) (u 1) (u 2)).eval (u 0) / (F x.val)^2) * Vol.det v
  rw [div_eq_mul_inv,inv_pow]
  ring

include hN in
theorem movingOddAffineNumerator_value_zero (j : Fin 2)
    (hj : movingSectionAmbientPoint q.rows q.2 j ∈ S) :
    eval (0 : Coordinates 5) (witnessOddAffineNumerator N (actualFramedCenter q.rows q.2 j)) = 0 := by
  let v := actualFramedCenter q.rows q.2 j
  let y : V q finiteEChart := ⟨witnessAffineToAmbientModel v,trivial⟩
  have hY : (A q).chart finiteEChart y.val ∈ S := by
    change ambientChartParametrization finiteEChart (witnessAffineToAmbientModel v) ∈ S
    simpa [movingSectionAmbientPoint,movingSectionChart,v] using hj
  have hZ := movingGlobalChartNumerator_vanishes q finiteEChart 5 2 S form h y hY
  have he : chartTopNumeratorValue (Q q S form h) finiteEChart Vol y.val = 0 := by
    let U := V q finiteEChart
    let η := movingGlobalChartNumerator q finiteEChart 5 2 S form h
    change (OpenEquivalence.smoothOpenManifoldEquiv U 5).symm
      (Holomorphic.DeRhamComplex.inclusion AmbientModel U 5 η) y Vol = 0
    rw [OpenEquivalence.smoothOpenManifoldEquiv_symm_apply,hZ]
    rfl
  rw [witnessOddAffineNumerator_eval,add_zero,← movingOddNumeratorValue_eq q S form h N hN v]
  exact he

#print axioms movingFinitePoleChart_coefficients
#print axioms movingOddAffineNumerator_value_zero

end
end MumfordUpstream.CubicAmbientTopology
