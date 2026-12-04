import MumfordUpstream.CubicAmbientAnalyticAtlas
import Mumford.CubicLocalNormalForm
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

/-! # The two singular points in the common analytic chart -/

namespace MumfordUpstream.CubicAmbientTopology

open CategoryTheory MvPolynomial
open Filter Set Topology
open Mumford.Cubic MumfordUpstream.CubicProjectiveTopology MumfordUpstream.CubicRelativePurity
open Mumford.CubicDivisorTransition (CubicCoefficients)
open scoped ContDiff

noncomputable section

def finiteEChart : AmbientChartIndex := (false, 0)

private def witnessToPatchIndex (j : Fin 5) : ProjectivePatchIndex 0 :=
  ⟨![0, 2, 3, 4, 5] j, by fin_cases j <;> decide⟩

private def patchToWitnessIndex (j : ProjectivePatchIndex 0) : Fin 5 :=
  ![0, 0, 1, 2, 3, 4] j.val

def witnessToFinitePatch : WitnessAffineCoordinates ≃L[ℂ] (ProjectivePatchIndex 0 → ℂ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun x j := x (patchToWitnessIndex j)
      invFun x j := x (witnessToPatchIndex j)
      left_inv x := by funext j; fin_cases j <;> rfl
      right_inv x := by
        funext j
        obtain ⟨j, hj⟩ := j
        fin_cases j <;> try rfl
        exact False.elim (hj rfl)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }

/-- The chart coordinates in the order `h,b,f,X,z`, expressed in the common analytic model. -/
def witnessAffineToAmbientModel : WitnessAffineCoordinates ≃L[ℂ] AmbientModel :=
  witnessToFinitePatch.trans (modelToPatch 0).symm

theorem witness_dehomogenizedLift (x : WitnessAffineCoordinates) :
    dehomogenizedLift 0 (witnessToFinitePatch x) = ![x 0, 1, x 1, x 2, x 3, x 4] := by
  funext i
  fin_cases i <;> rfl

theorem ambientDefiningFunction_on_witnessAffine (x : WitnessAffineCoordinates) :
    ambientDefiningFunction finiteEChart (witnessAffineToAmbientModel x) = witnessAffineEquation x := by
  rw [ambientDefiningFunction, finiteEChart]
  change eval (dehomogenizedLift 0 ((modelToPatch 0) ((modelToPatch 0).symm (witnessToFinitePatch x))))
    (chartPolynomial false) = _
  rw [ContinuousLinearEquiv.apply_symm_apply, witness_dehomogenizedLift]
  simp [chartPolynomial, witnessAffineEquation, scaledCubicEquation, MvPolynomial.eval_X, map_ofNat]

/-- In the chart `e = 1`, the global analytic equation for any member of
the family is the finite equation in the ordered local coordinates. -/
theorem cubicAnalyticEquation_on_finiteEChart (A : CubicCoefficients ℂ) (x : WitnessAffineCoordinates) :
    cubicAnalyticEquation A finiteEChart (witnessAffineToAmbientModel x) =
      Mumford.CubicDivisorTransition.finiteEquation A (x 0) 1 (x 1) (x 2) (x 3) (x 4) := by
  rw [cubicAnalyticEquation, finiteEChart]
  change eval (dehomogenizedLift 0 ((modelToPatch 0) ((modelToPatch 0).symm (witnessToFinitePatch x))))
    (cubicAnalyticChartPolynomial A false) = _
  rw [ContinuousLinearEquiv.apply_symm_apply, witness_dehomogenizedLift]
  change eval ![x 0, 1, x 1, x 2, x 3, x 4]
    (Mumford.CubicDivisorTransition.finiteEquation (A.map C) (X 0) (X 1) (X 2) (X 3) (X 4) (X 5)) = _
  rw [Mumford.CubicDivisorTransition.map_finiteEquation]
  have h : (A.map C).map (eval ![x 0, 1, x 1, x 2, x 3, x 4]) = A := by
    cases A
    simp [CubicCoefficients.map, Mumford.CubicDivisorTransition.LinearCoefficients.map]
  rw [h]
  simp

theorem witnessAffine_chart_matches_embedding (a : WitnessAffine) :
    ambientChartParametrization finiteEChart (witnessAffineToAmbientModel a.val) =
      witnessInclusion (finiteChartInclusion (affineWitnessToFiniteChart a)) := by
  rw [witnessInclusion_finite, ambientChartParametrization, finiteEChart]
  change projectivePatchMap false 0 ((modelToPatch 0) ((modelToPatch 0).symm (witnessToFinitePatch a.val))) = _
  rw [ContinuousLinearEquiv.apply_symm_apply]
  apply congrArg finiteAmbientInclusion
  apply Prod.ext
  · rfl
  · apply congrArg (Projectivization.mk' ℂ)
    apply Subtype.ext
    change (fun j => dehomogenizedLift 0 (witnessToFinitePatch a.val) j.succ) =
      ![1, a.val 1, a.val 2, a.val 3, a.val 4]
    rw [witness_dehomogenizedLift]
    funext j
    fin_cases j <;> rfl

theorem ambientDefiningFunction_at_singular_witness (a : WitnessAffine)
    (ha : a ∈ witnessAffineSingularPoints) :
    ambientDefiningFunction finiteEChart (witnessAffineToAmbientModel a.val) = 0 ∧
      fderiv ℝ (ambientDefiningFunction finiteEChart) (witnessAffineToAmbientModel a.val) = 0 := by
  refine ⟨(ambientDefiningFunction_on_witnessAffine a.val).trans a.property, ?_⟩
  let E := witnessAffineToAmbientModel
  have hf : ambientDefiningFunction finiteEChart = witnessAffineEquation ∘ E.symm := by
    funext z
    have h := ambientDefiningFunction_on_witnessAffine (E.symm z)
    rwa [ContinuousLinearEquiv.apply_symm_apply] at h
  have he : HasFDerivAt (ambientDefiningFunction finiteEChart) (0 : AmbientModel →L[ℂ] ℂ) (E a.val) := by
    rw [hf]
    have ha' : HasFDerivAt witnessAffineEquation (0 : WitnessAffineCoordinates →L[ℂ] ℂ) (E.symm (E a.val)) := by
      rw [ContinuousLinearEquiv.symm_apply_apply]
      exact witnessAffine_hasFDerivAt_zero a ha
    have h := ha'.comp (E a.val) E.symm.toContinuousLinearMap.hasFDerivAt
    simpa only [ContinuousLinearMap.zero_comp] using h
  simpa using (he.restrictScalars ℝ).fderiv

private theorem singularPoint_has_finite_chart (w : CompactWitness) (hw : w ∈ compactWitnessPoints) :
    ∃ t : WitnessAffine, t ∈ witnessAffineSingularPoints ∧
      w = finiteChartInclusion (affineWitnessToFiniteChart t) := by
  rcases (show w = compactWitnessPoint0 ∨ w = compactWitnessPoint1 by
    simpa only [compactWitnessPoints, mem_insert_iff, mem_singleton_iff] using hw) with h | h
  · exact ⟨witnessAffinePoint0, by simp [witnessAffineSingularPoints], h⟩
  · exact ⟨witnessAffinePoint1, by simp [witnessAffineSingularPoints], h⟩

/-- The defining equation and its real derivative vanish at both singular points
in every affine chart containing them. -/
theorem ambientDefiningFunction_at_singular (a : AmbientChartIndex) (x : AmbientModel)
    (hx : ambientChartParametrization a x ∈ witnessInclusion '' compactWitnessPoints) :
    ambientDefiningFunction a x = 0 ∧ fderiv ℝ (ambientDefiningFunction a) x = 0 := by
  obtain ⟨w, hw, he⟩ := hx
  obtain ⟨t, ht, rfl⟩ := singularPoint_has_finite_chart w hw
  let b := finiteEChart
  let y := witnessAffineToAmbientModel t.val
  let τ := (ambientAnalyticChart a).symm.trans (ambientAnalyticChart b)
  have hEq : ambientChartParametrization a x = ambientChartParametrization b y :=
    he.symm.trans (witnessAffine_chart_matches_embedding t).symm
  have hxD : x ∈ τ.source := by
    change x ∈ ((ambientAnalyticChart a).symm.trans (ambientAnalyticChart b)).source
    rw [OpenPartialHomeomorph.trans_source]
    constructor
    · rw [OpenPartialHomeomorph.symm_source, ambientAnalyticChart_target]
      exact mem_univ _
    · rw [mem_preimage, ambientAnalyticChart_symm_apply, hEq, ambientAnalyticChart_source]
      exact mem_range_self _
  have hτ : τ x = y := by
    change (ambientAnalyticChart a).symm.trans (ambientAnalyticChart b) x = y
    rw [OpenPartialHomeomorph.trans_apply, ambientAnalyticChart_symm_apply, hEq,
      ← ambientAnalyticChart_symm_apply b]
    apply (ambientAnalyticChart b).right_inv
    rw [ambientAnalyticChart_target]
    exact mem_univ _
  obtain ⟨h₀, h₁⟩ := ambientDefiningFunction_at_singular_witness t ht
  change ambientDefiningFunction b y = 0 at h₀
  change fderiv ℝ (ambientDefiningFunction b) y = 0 at h₁
  refine ⟨(ambientDefiningFunction_zero_iff a x).mpr ⟨_, he⟩, ?_⟩
  have hτD : DifferentiableAt ℝ (fun z => τ z) x := by
    have hD := ((ambientAnalyticChart_transition_contDiffOn a b 1 x hxD).contDiffAt
      (τ.open_source.mem_nhds hxD)).differentiableAt (by norm_num)
    exact hD.restrictScalars ℝ
  have hf₁' : HasFDerivAt (ambientDefiningFunction b) (0 : AmbientModel →L[ℝ] ℂ) (τ x) := by
    rw [hτ, ← h₁]
    exact ((ambientDefiningFunction_contDiff b 1).differentiable (by norm_num) y).restrictScalars ℝ |>.hasFDerivAt
  have hg : HasFDerivAt (fun z => ambientDefiningFunction b (τ z)) (0 : AmbientModel →L[ℝ] ℂ) x := by
    have h := hf₁'.comp x hτD.hasFDerivAt
    rw [ContinuousLinearMap.zero_comp] at h
    exact h
  have hInv : DifferentiableAt ℝ (fun z => (ambientDefiningFactor a b z)⁻¹) x := by
    have hr := ((ambientDefiningFactor_contDiffOn a b 1 x hxD).contDiffAt
      (τ.open_source.mem_nhds hxD)).differentiableAt (by norm_num)
    exact (hr.inv (ambientDefiningFactor_ne_zero a b x hxD)).restrictScalars ℝ
  have hprod : HasFDerivAt (fun z => (ambientDefiningFactor a b z)⁻¹ * ambientDefiningFunction b (τ z))
      (0 : AmbientModel →L[ℝ] ℂ) x := by
    have h := hInv.hasFDerivAt.mul hg
    rw [hτ, h₀] at h
    convert h using 1
    ext z
    change (0 : ℂ) = (ambientDefiningFactor a b x)⁻¹ * 0 +
      0 * fderiv ℝ (fun y => (ambientDefiningFactor a b y)⁻¹) x z
    rw [mul_zero, zero_mul, add_zero]
  have hlocal : (fun z => ambientDefiningFunction a z) =ᶠ[𝓝 x]
      (fun z => (ambientDefiningFactor a b z)⁻¹ * ambientDefiningFunction b (τ z)) := by
    filter_upwards [τ.open_source.mem_nhds hxD] with z hz
    rw [ambientDefiningFunction_eq_mul_factor a b z hz, ← mul_assoc,
      inv_mul_cancel₀ (ambientDefiningFactor_ne_zero a b z hz), one_mul]
  exact (hprod.congr_of_eventuallyEq hlocal).fderiv

#print axioms witnessAffine_chart_matches_embedding
#print axioms ambientDefiningFunction_at_singular_witness
#print axioms ambientDefiningFunction_at_singular

end

end MumfordUpstream.CubicAmbientTopology
