import MumfordUpstream.CubicAmbientAnalyticAtlas

/-! # The holomorphic covering sign on the compact ambient witness -/

namespace MumfordUpstream.CubicAmbientTopology

open Set TopologicalSpace
open Mumford.Cubic
open MumfordUpstream.CubicProjectiveTopology MumfordUpstream.CubicRelativePurity
open scoped ContDiff Manifold

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- The diagonal sign in each homogeneous fibre coordinate. -/
def fibreSignCoefficient (j : Fin 5) : ℂ := if j = 4 then -1 else 1

private theorem fibreSignCoefficient_mul_self (j : Fin 5) : fibreSignCoefficient j * fibreSignCoefficient j = 1 := by
  unfold fibreSignCoefficient
  split <;> norm_num

private theorem signVector_apply (x : Fibre) (j : Fin 5) : signVector x j = fibreSignCoefficient j * x j := by
  fin_cases j <;> simp [signVector, fibreSignCoefficient]

/-- Coordinates of the covering sign when the selected projective coordinate is normalized to one. -/
def patchSign (p : Fin 5) (x : ProjectivePatchIndex p → ℂ) : ProjectivePatchIndex p → ℂ := fun j =>
  (Fin.cases 1 (fun k => fibreSignCoefficient p * fibreSignCoefficient k) j.val) * x j

theorem patchSign_base (p : Fin 5) (x : ProjectivePatchIndex p → ℂ) :
    patchSign p x (baseCoord p) = x (baseCoord p) := by
  change 1 * x (baseCoord p) = _
  rw [one_mul]

theorem patchSign_normalized (p : Fin 5) (x : ProjectivePatchIndex p → ℂ) :
    (fibreNormalized p (patchSign p x)).val = fibreSignCoefficient p • signVector (fibreNormalized p x).val := by
  funext j
  rw [Pi.smul_apply, smul_eq_mul, signVector_apply]
  by_cases h : j = p
  · subst j
    simpa [fibreNormalized, dehomogenizedLift] using (fibreSignCoefficient_mul_self p).symm
  · have hn : j.succ ≠ p.succ := fun h' => h (Fin.succ_injective _ h')
    simp only [fibreNormalized, dehomogenizedLift, hn, dite_false, Ne] at *
    simp only [patchSign, Fin.cases_succ, mul_assoc]

private theorem patchSign_contDiff (p : Fin 5) (n : ℕ∞ω) : ContDiff ℂ n (patchSign p) := by
  apply contDiff_pi.mpr
  intro j
  have hj : ContDiff ℂ n (fun x : ProjectivePatchIndex p → ℂ => x j) := by
    first
    | exact contDiff_apply ℂ (fun _ : ProjectivePatchIndex p => ℂ) j
    | exact contDiff_apply ℂ ℂ j
  exact contDiff_const.mul hj

def modelSign (a : AmbientChartIndex) (x : AmbientModel) : AmbientModel :=
  (modelToPatch a.2).symm (patchSign a.2 (modelToPatch a.2 x))

theorem modelSign_contDiff (a : AmbientChartIndex) (n : ℕ∞ω) : ContDiff ℂ n (modelSign a) :=
  (modelToPatch a.2).symm.contDiff.comp ((patchSign_contDiff a.2 n).comp (modelToPatch a.2).contDiff)

private theorem ambientSignHomeomorphism_chartInclusion (b : Bool) (h : ℂ) (w : ProjectiveFibre) :
    ambientSignHomeomorphism (chartInclusion b (h, w)) = chartInclusion b (h, projectiveSign w) := by
  cases b <;> rfl

/-- The actual covering involution is represented by the signed diagonal chart map. -/
theorem ambientSignHomeomorphism_chart (a : AmbientChartIndex) (x : AmbientModel) :
    ambientSignHomeomorphism (ambientChartParametrization a x) = ambientChartParametrization a (modelSign a x) := by
  unfold modelSign ambientChartParametrization
  rw [ContinuousLinearEquiv.apply_symm_apply]
  unfold projectivePatchMap
  rw [ambientSignHomeomorphism_chartInclusion, patchSign_base]
  exact congrArg (fun w => chartInclusion a.1 ((modelToPatch a.2 x) (baseCoord a.2), w))
    (projectiveSign_mk_eq _ _ (patchSign_normalized a.2 (modelToPatch a.2 x)))

theorem fibreSignCoefficient_ne_zero (p : Fin 5) : fibreSignCoefficient p ≠ 0 := by
  unfold fibreSignCoefficient
  split <;> norm_num

private theorem homogeneousEquation_sign (b : Bool) (h : ℂ) (v : Fibre) :
    homogeneousEquation b h (signVector v) = homogeneousEquation b h v := by
  cases b
  · simp [homogeneousEquation, finiteEquation, scaledCubicEquation, signVector]
  · simp [homogeneousEquation, infinityEquation, scaledCubicInfinity, signVector]

/-- On a normalized affine chart the sign acts on the cubic equation by the
cube of the sign of the projective pivot. -/
theorem ambientDefiningFunction_modelSign (a : AmbientChartIndex) (x : AmbientModel) :
    ambientDefiningFunction a (modelSign a x) = fibreSignCoefficient a.2 ^ 3 * ambientDefiningFunction a x := by
  unfold ambientDefiningFunction modelSign
  rw [ContinuousLinearEquiv.apply_symm_apply, eval_chartPolynomial, eval_chartPolynomial,
    patchSign_base, patchSign_normalized, homogeneousEquation_smul, homogeneousEquation_sign]

theorem ambientSignHomeomorphism_mem_chart (a : AmbientChartIndex) {x : CompactAmbient}
    (hx : x ∈ (ambientAnalyticChart a).source) :
    ambientSignHomeomorphism x ∈ (ambientAnalyticChart a).source := by
  rw [ambientAnalyticChart_source] at hx ⊢
  obtain ⟨v, rfl⟩ := hx
  exact ⟨modelSign a v, (ambientSignHomeomorphism_chart a v).symm⟩

theorem ambientAnalyticChart_sign (a : AmbientChartIndex) {x : CompactAmbient}
    (hx : x ∈ (ambientAnalyticChart a).source) :
    ambientAnalyticChart a (ambientSignHomeomorphism x) = modelSign a (ambientAnalyticChart a x) := by
  let e := ambientAnalyticChart a
  have h : ambientChartParametrization a (e x) = x :=
    (ambientAnalyticChart_symm_apply a (e x)).symm.trans (e.left_inv hx)
  have ht : modelSign a (e x) ∈ e.target := by
    rw [show e.target = _ from ambientAnalyticChart_target a]
    exact mem_univ _
  calc
    e (ambientSignHomeomorphism x) = e (ambientSignHomeomorphism (ambientChartParametrization a (e x))) :=
      congrArg (fun y => e (ambientSignHomeomorphism y)) h.symm
    _ = e (ambientChartParametrization a (modelSign a (e x))) := congrArg e (ambientSignHomeomorphism_chart a (e x))
    _ = modelSign a (e x) := (congrArg e (ambientAnalyticChart_symm_apply a _).symm).trans (e.right_inv ht)

theorem ambientSignHomeomorphism_contMDiff (n : ℕ∞ω) :
    ContMDiff 𝓘(ℂ, AmbientModel) 𝓘(ℂ, AmbientModel) n (ambientSignHomeomorphism : CompactAmbient → CompactAmbient) := by
  intro x
  obtain ⟨a, ha⟩ := ambientAnalyticCharts_cover x
  let e := ambientAnalyticChart a
  have he := IsManifold.subset_maximalAtlas (I := 𝓘(ℂ, AmbientModel)) (n := n)
    (show e ∈ atlas AmbientModel CompactAmbient from ⟨a, rfl⟩)
  obtain ⟨y, hy⟩ : x ∈ range (ambientChartParametrization a) := by
    rw [← ambientAnalyticChart_source]
    exact ha
  have hs : ambientSignHomeomorphism x ∈ e.source := by
    rw [← hy, ambientSignHomeomorphism_chart, show e.source = _ from ambientAnalyticChart_source a]
    exact mem_range_self _
  apply (contMDiffAt_iff_of_mem_maximalAtlas he he ha hs).mpr
  refine ⟨ambientSignHomeomorphism.continuous.continuousAt, ?_⟩
  have hcoord (y : AmbientModel) : e (ambientSignHomeomorphism (e.symm y)) = modelSign a y := by
    rw [show e.symm y = ambientChartParametrization a y from ambientAnalyticChart_symm_apply a y,
      ambientSignHomeomorphism_chart,
      ← ambientAnalyticChart_symm_apply a (modelSign a y)]
    apply e.right_inv
    rw [show e.target = _ from ambientAnalyticChart_target a]
    exact mem_univ _
  change ContDiffWithinAt ℂ n (fun y => e (ambientSignHomeomorphism (e.symm y)))
    (range (id : AmbientModel → AmbientModel)) (e x)
  simp_rw [hcoord]
  exact ((modelSign_contDiff a n).contDiffAt (x := e x)).contDiffWithinAt

/-- The covering involution is holomorphic also on the actual divisor complement. -/
theorem ambientComplementSignHomeomorphism_contMDiff :
    ContMDiff 𝓘(ℂ, AmbientModel) 𝓘(ℂ, AmbientModel) ∞
      (ambientComplementSignHomeomorphism : ambientComplement → ambientComplement) := by
  rw [← ContMDiff.subtypeVal_comp_iff]
  exact (ambientSignHomeomorphism_contMDiff ∞).comp contMDiff_subtype_val

#print axioms ambientSignHomeomorphism_contMDiff
#print axioms ambientComplementSignHomeomorphism_contMDiff
#print axioms ambientDefiningFunction_modelSign

end

end MumfordUpstream.CubicAmbientTopology
