import MumfordUpstream.CubicAnalyticPoleProjectiveVelocity

/-! # Holomorphic velocity coefficients of a global simple-pole form -/

namespace MumfordUpstream.CubicAmbientTopology

open Set TopologicalSpace
open MumfordUpstream.CubicProjectiveTopology
open OAI.AlgebraicGeometry.Comparison.Betti
open scoped ContDiff Manifold

noncomputable section

private abbrev chartWhole (a : AmbientChartIndex) := chartPreimageOpen a ⊤

private theorem globalChartFourCoefficient_pullback (a b : AmbientChartIndex)
    (z : GloballyRepresentedPoleForms 4 1 ∅) (x : transitionOpen a b) (v : Fin 4 → AmbientModel) :
    globalChartNumeratorValue b 4 1 ∅ z
      (fun i => fderiv ℂ (chartTransition a b) x.val (v i)) (chartTransition a b x.val) =
      ambientDefiningFactor a b x.val * globalChartNumeratorValue a 4 1 ∅ z v x.val := by
  let U := transitionOpen a b
  let h : U ≤ chartWhole a := fun _ _ => trivial
  have hd : DifferentiableAt ℂ (chartTransition a b) x.val := by
    exact ((ambientAnalyticChart_transition_contDiffOn a b 1 x.val x.property).contDiffAt
      (U.isOpen.mem_nhds x.property)).differentiableAt (by norm_num)
  have he := congrArg (fun f : Holomorphic.DeRhamComplex.forms AmbientModel U 4 =>
    (holomorphicChartCoefficients U 4 f).val x v) (globalChartNumerator_overlap a b 4 1 ∅ z)
  rw [holomorphicChartCoefficients_pullback (transitionOnOpen a b) (transitionOnOpen_contMDiff a b)
    (chartTransition a b) (fun _ => rfl) 4 _ x hd v, holomorphicChartCoefficients_function_smul,
    holomorphicChartCoefficients_restrict h] at he
  change globalChartNumeratorValue b 4 1 ∅ z
    (fun i => fderiv ℝ (chartTransition a b) x.val (v i)) (chartTransition a b x.val) =
      (ambientDefiningFactor a b x.val) ^ (1 : ℕ) * globalChartNumeratorValue a 4 1 ∅ z v x.val at he
  rw [(hd.hasFDerivAt.restrictScalars ℝ).fderiv, pow_one] at he
  exact he

def globalSimplePoleVelocity (b : Bool) (p : Fin 5) (z : GloballyRepresentedPoleForms 4 1 ∅) :
    Holomorphic.CoefficientMem.holomorphicSections (chartWhole (b, p)) AmbientModel :=
  volumeDualSection (normalizedPatchFrame p) (chartWhole (b, p)) (globalChartNumerator (b, p) 4 1 ∅ z).val

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1700000 in
/-- The two projective coordinates for the actual global simple-pole
numerator agree on the base and up to the radial relation in the fibre. -/
theorem globalSimplePoleVelocity_overlap (b : Bool) (p q : Fin 5) (x : ℂ × Fibre)
    (hp : x.2 p ≠ 0) (hq : x.2 q ≠ 0) (z : GloballyRepresentedPoleForms 4 1 ∅) :
    let vp := (globalSimplePoleVelocity b p z).val ⟨homogeneousChartLift p x, trivial⟩
    let vq := (globalSimplePoleVelocity b q z).val ⟨homogeneousChartLift q x, trivial⟩
    simplePoleBaseCoefficient q x vq = simplePoleBaseCoefficient p x vp ∧
      simplePoleFibreCoefficient q x vq =
        simplePoleFibreCoefficient p x vp - (simplePoleFibreCoefficient p x vp q / x.2 q) • x.2 := by
  let yp : chartWhole (b, p) := ⟨homogeneousChartLift p x, trivial⟩
  let yq : chartWhole (b, q) := ⟨homogeneousChartLift q x, trivial⟩
  let T := chartTransitionDerivativeEquiv b p q x hp hq
  let F := ambientDefiningFactor (b, p) (b, q) yp.val
  have hdet : (normalizedPatchFrame q).det (fun j => T (normalizedPatchFrame p j)) ≠ 0 := by
    change (normalizedPatchFrame q).det
      (fun j => chartTransitionDerivativeEquiv b p q x hp hq (normalizedPatchFrame p j)) ≠ 0
    rw [chartTransitionDerivativeEquiv_det b p q x hp hq]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))) (pow_ne_zero _ (mul_ne_zero (inv_ne_zero hq) hp))
  have hcoeff (t : Fin 4 → AmbientModel) :
      globalChartNumeratorValue (b, q) 4 1 ∅ z (fun j => T (t j)) yq.val =
        F * globalChartNumeratorValue (b, p) 4 1 ∅ z t yp.val := by
    have he := globalChartFourCoefficient_pullback (b, p) (b, q) z
      ⟨yp.val, (homogeneousChartLift_sameBase b p q x hp hq).1⟩ t
    have ht : chartTransition (b, p) (b, q) yp.val = yq.val :=
      (homogeneousChartLift_sameBase b p q x hp hq).2
    exact (congrArg (globalChartNumeratorValue (b, q) 4 1 ∅ z (fun j => T (t j))) ht).symm.trans he
  have hv : (globalSimplePoleVelocity b q z).val yq =
      (F / (normalizedPatchFrame q).det (fun j => T (normalizedPatchFrame p j))) •
        T ((globalSimplePoleVelocity b p z).val yp) :=
    volumeDualSection_change (normalizedPatchFrame p) (normalizedPatchFrame q) (chartWhole (b, p)) (chartWhole (b, q))
      (globalChartNumerator (b, p) 4 1 ∅ z).val (globalChartNumerator (b, q) 4 1 ∅ z).val yp yq T F hcoeff hdet
  exact simplePoleVelocity_overlap b p q x hp hq _ _ hv

#print axioms globalSimplePoleVelocity_overlap

end

end MumfordUpstream.CubicAmbientTopology
