import Mumford.CubicConfigurationFrames
import Mumford.CubicLineHomogeneity
import Mumford.CubicNewtonOpenness

/-! # The Newton-face coefficients on the actual configuration chart -/

namespace Mumford.CubicPlaneConfiguration

open Polynomial Matrix Mumford.Cubic Mumford.CubicDivisorTransition

noncomputable section

def framedCoefficients : CubicCoefficients FrameChart :=
  secondSectionChartCoefficients.map frameChartMap

def framedCentre (j : Fin 2) : Fin 5 → FrameChart :=
  if j = 0 then 0 else ![frameChartMap universalSecondSectionRoot, 0, -1, 1, 0]

def axisFrameIndex : NewtonAxis → Fin 4
  | .p => 0
  | .q => 1
  | .r => 2

def framedDirection (j : Fin 2) (w : Fin 4 → FrameChart) : Fin 5 → FrameChart :=
  let v := (chartFrameInverse j).mulVec w
  ![v 0, v 1, v 2, v 3, 0]

def framedAxis (j : Fin 2) (i : Fin 4) : Fin 5 → FrameChart :=
  framedDirection j (Pi.single i 1)

def chartRational (q : ℚ) : FrameChart :=
  frameChartMap (algebraMap ConfigurationChart SecondSectionChart
    (algebraMap ConfigurationRing ConfigurationChart (MvPolynomial.C q)))

def framedCubic (j : Fin 2) : FrameChart :=
  if j = 0 then chartRational (-1 / 6) * framedCoefficients.a5
  else chartRational (-1 / 30) * framedCoefficients.lambda * frameChartMap universalSecondSectionRoot

def configurationNewtonFaces : NewtonFaceFamily FrameChart where
  cubic := framedCubic
  constant j := (linePolynomial framedCoefficients (framedCentre j) (framedAxis j 3)).coeff 4
  quartic j a := nonconstantAxisQuartic framedCoefficients (framedCentre j) (framedAxis j (axisFrameIndex a)) (framedAxis j 3)
  degree_le _ _ := nonconstantAxisQuartic_natDegree_le _ _ _ _
  constant_zero _ _ := nonconstantAxisQuartic_coeff_zero _ _ _ _

theorem witnessFrameEvaluation_coefficients :
    framedCoefficients.map witnessFrameEvaluation = coefficients (witnessRows ℚ) 8 := by
  have h (x : SecondSectionChart) : witnessFrameEvaluation (frameChartMap x) = witnessSectionEvaluation x :=
    frameChartEvaluation_map witnessSectionEvaluation witnessSectionEvaluation_det_ne_zero x
  have he : (fun x => witnessFrameEvaluation (frameChartMap x)) = witnessSectionEvaluation := funext h
  change secondSectionChartCoefficients.map (fun x => witnessFrameEvaluation (frameChartMap x)) = _
  rw [he, witnessSectionEvaluation_coefficients]

theorem witnessFrameEvaluation_centre (j : Fin 2) :
    witnessFrameEvaluation ∘ framedCentre j = if j = 0 then 0 else secondSectionCoordinates (-5 : ℚ) := by
  have h : witnessFrameEvaluation (frameChartMap universalSecondSectionRoot) = -5 :=
    (frameChartEvaluation_map witnessSectionEvaluation witnessSectionEvaluation_det_ne_zero _).trans
      witnessSectionEvaluation_root
  by_cases hj : j = 0
  · funext i
    simp [framedCentre, hj]
  · funext i
    fin_cases i <;> simp [framedCentre, secondSectionCoordinates, hj, h]

theorem witnessFrameEvaluation_chartFrame (j : Fin 2) :
    (chartFrame j).map witnessFrameEvaluation = sectionFrame (coefficients (witnessRows ℚ) 8) (-5) j := by
  have h (x : SecondSectionChart) : witnessFrameEvaluation (frameChartMap x) = witnessSectionEvaluation x :=
    frameChartEvaluation_map witnessSectionEvaluation witnessSectionEvaluation_det_ne_zero x
  have hm : (chartFrame j).map witnessFrameEvaluation =
      (sectionFrame secondSectionChartCoefficients universalSecondSectionRoot j).map witnessSectionEvaluation := by
    ext a b
    exact h _
  rw [hm, sectionFrame_map, witnessSectionEvaluation_coefficients, witnessSectionEvaluation_root]

private def dirVec {R : Type*} (d : Direction R) : Fin 4 → R := ![d.h, d.b, d.f, d.x]

private def newtonVec {R : Type*} (w : NewtonCoordinates R) : Fin 4 → R := ![w.p, w.q, w.r, w.t]

private def witnessInverseDirection (j : Fin 2) (w : NewtonCoordinates ℚ) : Direction ℚ :=
  if j = 0 then scaleDirection (35 : ℚ)⁻¹ (inverseNumerator0 w)
  else scaleDirection (25 : ℚ)⁻¹ (inverseNumerator1 w)

private theorem witnessFrame_mulVec_inverseDirection (j : Fin 2) (w : NewtonCoordinates ℚ) :
    (sectionFrame (coefficients (witnessRows ℚ) 8) (-5) j).mulVec
      (dirVec (witnessInverseDirection j w)) = newtonVec w := by
  rw [sectionFrame_mulVec]
  by_cases hj : j = 0
  · let d := scaleDirection (35 : ℚ)⁻¹ (inverseNumerator0 w)
    have hd : localForms0 d = w := by
      dsimp only [d]
      rw [localForms0_inverseNumerator, mul_inv_cancel₀ (by norm_num : (35 : ℚ) ≠ 0)]
      apply NewtonCoordinates.ext <;> simp [scaleForms]
    subst j
    change newtonVec (firstSectionFrame (witnessRows ℚ) d) = _
    rw [firstSectionFrame_witness, hd]
  · have hj' : j = 1 := by omega
    let d := scaleDirection (25 : ℚ)⁻¹ (inverseNumerator1 w)
    have hd : localForms1 d = w := by
      dsimp only [d]
      rw [localForms1_inverseNumerator, mul_inv_cancel₀ (by norm_num : (25 : ℚ) ≠ 0)]
      apply NewtonCoordinates.ext <;> simp [scaleForms]
    subst j
    change newtonVec (secondSectionFrame (witnessRows ℚ) (-5) d) = _
    rw [secondSectionFrame_witness, hd]

theorem witnessFrameInverse_mulVec (j : Fin 2) (w : NewtonCoordinates ℚ) :
    ((chartFrameInverse j).map witnessFrameEvaluation).mulVec (newtonVec w) =
      dirVec (witnessInverseDirection j w) := by
  have hm :
      (chartFrameInverse j).map witnessFrameEvaluation * sectionFrame (coefficients (witnessRows ℚ) 8) (-5) j = 1 := by
    rw [← witnessFrameEvaluation_chartFrame, ← Matrix.map_mul, chartFrameInverse_mul]
    simp
  rw [← witnessFrame_mulVec_inverseDirection j w, Matrix.mulVec_mulVec, hm, Matrix.one_mulVec]

private def liftBranch {R : Type*} [Semiring R] (v : Fin 4 → R) : Fin 5 → R :=
  ![v 0, v 1, v 2, v 3, 0]

private theorem witnessedDirection_map (j : Fin 2) (w : Fin 4 → FrameChart) :
    witnessFrameEvaluation ∘ framedDirection j w =
      liftBranch (((chartFrameInverse j).map witnessFrameEvaluation).mulVec (witnessFrameEvaluation ∘ w)) := by
  have h (l : Fin 4) : witnessFrameEvaluation ((chartFrameInverse j).mulVec w l) =
      ((chartFrameInverse j).map witnessFrameEvaluation).mulVec (witnessFrameEvaluation ∘ w) l := by
    simp [Matrix.mulVec, dotProduct, map_sum, Matrix.map_apply]
  funext l
  fin_cases l <;> simp [framedDirection, liftBranch, h]

private def witnessFrameLinear (j : Fin 2) : (Fin 4 → ℚ) →ₗ[ℚ] (Fin 5 → ℚ) where
  toFun w := liftBranch (((chartFrameInverse j).map witnessFrameEvaluation).mulVec w)
  map_add' a b := by
    funext l
    fin_cases l <;> simp [liftBranch, Matrix.mulVec_add]
  map_smul' s w := by
    funext l
    fin_cases l <;> simp [liftBranch, Matrix.mulVec_smul]

private theorem witnessedAxis_map (j : Fin 2) (k : Fin 4) :
    witnessFrameEvaluation ∘ framedAxis j k = witnessFrameLinear j (Pi.single k 1) := by
  rw [framedAxis, witnessedDirection_map]
  have he : witnessFrameEvaluation ∘ Pi.single k (1 : FrameChart) = Pi.single k (1 : ℚ) := by
    funext l
    by_cases hl : l = k <;> simp [hl]
  rw [he]
  rfl

private theorem caseAxisVector (a : NewtonAxis) (s : ℚ) :
    s • Pi.single (axisFrameIndex a) (1 : ℚ) + Pi.single 3 (1 : ℚ) = newtonVec (a.slice s) := by
  funext l
  cases a <;> fin_cases l <;> simp [axisFrameIndex, NewtonAxis.slice, newtonVec, Pi.single_apply]

private theorem witnessFrameLinear_newtonVec (j : Fin 2) (w : NewtonCoordinates ℚ) :
    witnessFrameLinear j (newtonVec w) = branchDirection (witnessInverseDirection j w) := by
  change liftBranch (((chartFrameInverse j).map witnessFrameEvaluation).mulVec _) = _
  rw [witnessFrameInverse_mulVec]
  rfl

theorem witnessedAxisQuartic_eval (j : Fin 2) (a : NewtonAxis) (s : ℚ) :
    ((axisLineCoefficient framedCoefficients (framedCentre j) (framedAxis j (axisFrameIndex a))
      (framedAxis j 3) 4).map witnessFrameEvaluation).eval s =
      (linePolynomial (coefficients (witnessRows ℚ) 8)
        (if j = 0 then 0 else secondSectionCoordinates (-5))
        (branchDirection (witnessInverseDirection j (a.slice s)))).coeff 4 := by
  rw [axisLineCoefficient_map, witnessFrameEvaluation_coefficients, witnessFrameEvaluation_centre,
    witnessedAxis_map, witnessedAxis_map, axisLineCoefficient_eval_frame,
    caseAxisVector, witnessFrameLinear_newtonVec]

private def witnessNewtonValue (j : Fin 2) (w : NewtonCoordinates ℚ) : ℚ :=
  if j = 0 then newtonQuartic0 (150 : ℚ)⁻¹ (35 : ℚ)⁻¹ w
  else newtonQuartic1 (150 : ℚ)⁻¹ (25 : ℚ)⁻¹ w

private theorem witnessNewtonValue_eq_line (j : Fin 2) (w : NewtonCoordinates ℚ) :
    (linePolynomial (coefficients (witnessRows ℚ) 8)
      (if j = 0 then 0 else secondSectionCoordinates (-5))
      (branchDirection (witnessInverseDirection j w))).coeff 4 = witnessNewtonValue j w := by
  by_cases hj : j = 0
  · let d := scaleDirection (35 : ℚ)⁻¹ (inverseNumerator0 w)
    simp only [hj, ite_true, witnessInverseDirection, witnessNewtonValue, newtonQuartic0]
    change firstSectionQuartic (witnessRows ℚ) 8 d = (150 : ℚ)⁻¹ * scaledQuartic0 d
    linear_combination (1 / 150 : ℚ) * firstSectionQuartic_witness d
  · let d := scaleDirection (25 : ℚ)⁻¹ (inverseNumerator1 w)
    simp only [hj, ite_false, witnessInverseDirection, witnessNewtonValue, newtonQuartic1]
    change secondSectionQuartic (witnessRows ℚ) 8 (-5) d = (150 : ℚ)⁻¹ * scaledQuartic1 d
    linear_combination (1 / 150 : ℚ) * secondSectionQuartic_witness d

theorem configurationNewtonFaces_witness_constant (j : Fin 2) :
    witnessFrameEvaluation (configurationNewtonFaces.constant j) =
      if j = 0 then delta0 ℚ else delta1 ℚ := by
  have h := witnessedAxisQuartic_eval j .p 0
  rw [← coeff_zero_eq_eval_zero, coeff_map, axisLineCoefficient_coeff_zero, witnessNewtonValue_eq_line] at h
  change witnessFrameEvaluation (configurationNewtonFaces.constant j) = _
  exact h

theorem configurationNewtonFaces_witness_quartic (j : Fin 2) (a : NewtonAxis) :
    (configurationNewtonFaces.quartic j a).map witnessFrameEvaluation =
      if j = 0 then edge0 ℚ a else edge1 ℚ a := by
  apply Polynomial.funext
  intro s
  change ((axisLineCoefficient framedCoefficients (framedCentre j) (framedAxis j (axisFrameIndex a))
    (framedAxis j 3) 4 - C (configurationNewtonFaces.constant j)).map witnessFrameEvaluation).eval s = _
  rw [Polynomial.map_sub, map_C, eval_sub, eval_C, witnessedAxisQuartic_eval, witnessNewtonValue_eq_line,
    configurationNewtonFaces_witness_constant]
  by_cases hj : j = 0
  · simp only [hj, ite_true, witnessNewtonValue, edge0, eval_sub, eval_C]
    change _ = evalRingHom s (newtonQuartic0 (C (150 : ℚ)⁻¹) (C (35 : ℚ)⁻¹) (a.slice X)) - _
    rw [map_newtonQuartic0, mapNewtonCoordinates_slice]
    simp
  · simp only [hj, ite_false, witnessNewtonValue, edge1, eval_sub, eval_C]
    change _ = evalRingHom s (newtonQuartic1 (C (150 : ℚ)⁻¹) (C (25 : ℚ)⁻¹) (a.slice X)) - _
    rw [map_newtonQuartic1, mapNewtonCoordinates_slice]
    simp

def chartRationalHom : ℚ →+* FrameChart :=
  frameChartMap.comp ((algebraMap ConfigurationChart SecondSectionChart).comp
    ((algebraMap ConfigurationRing ConfigurationChart).comp MvPolynomial.C))

theorem configurationNewtonFaces_witness_cubic (j : Fin 2) :
    witnessFrameEvaluation (configurationNewtonFaces.cubic j) = if j = 0 then -1 / 6 else 4 / 3 := by
  have hc (q : ℚ) : witnessFrameEvaluation (chartRational q) = q :=
    DFunLike.congr_fun (Subsingleton.elim (witnessFrameEvaluation.comp chartRationalHom) (RingHom.id ℚ)) q
  have ha : witnessFrameEvaluation framedCoefficients.a5 = 1 := by
    have h := congrArg CubicCoefficients.a5 witnessFrameEvaluation_coefficients
    exact h.trans (by norm_num [coefficients, witnessRows, uCoefficients])
  have hl : witnessFrameEvaluation framedCoefficients.lambda = 8 :=
    congrArg CubicCoefficients.lambda witnessFrameEvaluation_coefficients
  have hr : witnessFrameEvaluation (frameChartMap universalSecondSectionRoot) = -5 :=
    (frameChartEvaluation_map witnessSectionEvaluation witnessSectionEvaluation_det_ne_zero _).trans
      witnessSectionEvaluation_root
  by_cases hj : j = 0
  · simp [configurationNewtonFaces, framedCubic, hj, hc, ha]
  · simp only [configurationNewtonFaces, framedCubic, hj, ite_false, map_mul, hc, hl, hr]
    norm_num

private theorem newtonFaceFamily_eq {R : Type*} [CommRing R] (F G : NewtonFaceFamily R)
    (h₀ : F.cubic = G.cubic) (h₁ : F.constant = G.constant) (h₂ : F.quartic = G.quartic) : F = G := by
  cases F
  cases G
  cases h₀
  cases h₁
  cases h₂
  rfl

theorem configurationNewtonFaces_specialize_witness :
    configurationNewtonFaces.map witnessFrameEvaluation = checkedFaceCoefficients ℚ := by
  apply newtonFaceFamily_eq
  · funext j
    exact configurationNewtonFaces_witness_cubic j
  · funext j
    exact configurationNewtonFaces_witness_constant j
  · funext j a
    exact configurationNewtonFaces_witness_quartic j a

/-- The principal open on the actual localized configuration chart
contains the explicit eight-point witness of the manuscript. -/
theorem witness_mem_configurationNewtonOpen :
    NewtonFaceFamily.fieldPoint witnessFrameEvaluation ∈ configurationNewtonFaces.principalOpen :=
  checkedSpecialization_mem_principalOpen ℚ configurationNewtonFaces witnessFrameEvaluation
    configurationNewtonFaces_specialize_witness

#print axioms configurationNewtonFaces
#print axioms witnessFrameEvaluation_coefficients
#print axioms witnessFrameEvaluation_centre
#print axioms witnessFrameInverse_mulVec
#print axioms witnessedAxisQuartic_eval
#print axioms configurationNewtonFaces_witness_constant
#print axioms configurationNewtonFaces_witness_quartic
#print axioms configurationNewtonFaces_witness_cubic
#print axioms witness_mem_configurationNewtonOpen

end

end Mumford.CubicPlaneConfiguration
