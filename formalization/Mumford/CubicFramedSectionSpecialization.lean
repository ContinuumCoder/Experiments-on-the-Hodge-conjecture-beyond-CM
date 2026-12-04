import Mumford.CubicConfigurationNewton

/-! # The leading terms at the actual moving points of the cubic -/

namespace Mumford.CubicPlaneConfiguration

open Polynomial Matrix Mumford.Cubic Mumford.CubicDivisorTransition

noncomputable section

variable {K : Type*} [Field K] [CharZero K]
  (P : PlaneRows K) (lambdaValue : K)
  (h₀ : P.entries 0 2 ≠ 0) (h₁ : P.entries 1 2 ≠ 0)
  (hA : (coefficients P lambdaValue).a5Base ≠ 0)
  (hdet : sectionChartEvaluation P lambdaValue h₀ h₁ hA sectionFrameDeterminant ≠ 0)

def framedConfigurationPoint : FrameChart →+* K :=
  frameChartEvaluation (sectionChartEvaluation P lambdaValue h₀ h₁ hA) hdet

def framedSecondSectionRoot := -(coefficients P lambdaValue).a5 / (coefficients P lambdaValue).a5Base

theorem framedConfigurationPoint_coefficients :
    framedCoefficients.map (framedConfigurationPoint P lambdaValue h₀ h₁ hA hdet) = coefficients P lambdaValue := by
  let i := framedConfigurationPoint P lambdaValue h₀ h₁ hA hdet
  have he : (fun x => i (frameChartMap x)) = sectionChartEvaluation P lambdaValue h₀ h₁ hA :=
    funext (frameChartEvaluation_map _ hdet)
  change secondSectionChartCoefficients.map (fun x => i (frameChartMap x)) = _
  rw [he, secondSectionChartCoefficients_specialize]

theorem framedConfigurationPoint_root :
    framedConfigurationPoint P lambdaValue h₀ h₁ hA hdet (frameChartMap universalSecondSectionRoot) = framedSecondSectionRoot P lambdaValue :=
  (frameChartEvaluation_map _ hdet _).trans (universalSecondSectionRoot_specialize P lambdaValue h₀ h₁ hA)

private theorem frame_specializes (j : Fin 2) :
    (chartFrame j).map (framedConfigurationPoint P lambdaValue h₀ h₁ hA hdet) =
      sectionFrame (coefficients P lambdaValue) (framedSecondSectionRoot P lambdaValue) j := by
  let e := framedConfigurationPoint P lambdaValue h₀ h₁ hA hdet
  have he : (chartFrame j).map e =
      (sectionFrame secondSectionChartCoefficients universalSecondSectionRoot j).map
        (sectionChartEvaluation P lambdaValue h₀ h₁ hA) := by
    ext a b
    exact frameChartEvaluation_map _ hdet _
  rw [he, sectionFrame_map, secondSectionChartCoefficients_specialize, universalSecondSectionRoot_specialize]
  rfl

/-- The direction in the original local coordinates corresponding to a
specified direction in the moving Newton frame. -/
def branchTangentInFrame (j : Fin 2) (w : Fin 4 → K) : Direction K :=
  let v := ((chartFrameInverse j).map (framedConfigurationPoint P lambdaValue h₀ h₁ hA hdet)).mulVec w
  ⟨v 0, v 1, v 2, v 3⟩

private theorem sectionFrame_recovery (j : Fin 2) (w : Fin 4 → K) :
    (sectionFrame (coefficients P lambdaValue) (framedSecondSectionRoot P lambdaValue) j).mulVec
      (let d := branchTangentInFrame P lambdaValue h₀ h₁ hA hdet j w; ![d.h, d.b, d.f, d.x]) = w := by
  let e := framedConfigurationPoint P lambdaValue h₀ h₁ hA hdet
  let v := ((chartFrameInverse j).map e).mulVec w
  have hv : (![v 0, v 1, v 2, v 3] : Fin 4 → K) = v := by
    funext l
    fin_cases l <;> rfl
  have hm : sectionFrame (coefficients P lambdaValue) (framedSecondSectionRoot P lambdaValue) j * (chartFrameInverse j).map e = 1 := by
    rw [← frame_specializes P lambdaValue h₀ h₁ hA hdet, ← Matrix.map_mul, chartFrame_mul_inverse]
    simp
  change (sectionFrame (coefficients P lambdaValue) (framedSecondSectionRoot P lambdaValue) j).mulVec ![v 0, v 1, v 2, v 3] = _
  rw [hv, show v = ((chartFrameInverse j).map e).mulVec w from rfl,
    Matrix.mulVec_mulVec, hm, Matrix.one_mulVec]

private theorem sectionFrame_recovery_first (w : Fin 4 → K) :
    firstSectionFrame P (branchTangentInFrame P lambdaValue h₀ h₁ hA hdet 0 w) = ⟨w 0, w 1, w 2, w 3⟩ := by
  have h := sectionFrame_recovery P lambdaValue h₀ h₁ hA hdet 0 w
  rw [sectionFrame_mulVec] at h
  let z := firstSectionFrame P (branchTangentInFrame P lambdaValue h₀ h₁ hA hdet 0 w)
  change (![z.p, z.q, z.r, z.t] : Fin 4 → K) = w at h
  apply NewtonCoordinates.ext
  · exact congrFun h 0
  · exact congrFun h 1
  · exact congrFun h 2
  · exact congrFun h 3

private theorem sectionFrame_recovery_second (w : Fin 4 → K) :
    secondSectionFrame P (framedSecondSectionRoot P lambdaValue) (branchTangentInFrame P lambdaValue h₀ h₁ hA hdet 1 w) =
      ⟨w 0, w 1, w 2, w 3⟩ := by
  have h := sectionFrame_recovery P lambdaValue h₀ h₁ hA hdet 1 w
  rw [sectionFrame_mulVec] at h
  let z := secondSectionFrame P (framedSecondSectionRoot P lambdaValue) (branchTangentInFrame P lambdaValue h₀ h₁ hA hdet 1 w)
  change (![z.p, z.q, z.r, z.t] : Fin 4 → K) = w at h
  apply NewtonCoordinates.ext
  · exact congrFun h 0
  · exact congrFun h 1
  · exact congrFun h 2
  · exact congrFun h 3

/-- The actual moving first equation has cubic part equal to the product
of the three Newton coordinates with the prescribed coefficient. -/
theorem framed_firstSection_leading_cubic (w : Fin 4 → K) :
    X ^ 4 ∣ linePolynomial (coefficients P lambdaValue) 0
      (branchDirection (branchTangentInFrame P lambdaValue h₀ h₁ hA hdet 0 w)) -
      X ^ 3 * C (-(coefficients P lambdaValue).a5 / 6 * w 0 * w 1 * w 2) := by
  have h := firstSection_branch_initialCubic_in_frame P lambdaValue (branchTangentInFrame P lambdaValue h₀ h₁ hA hdet 0 w)
  dsimp only at h
  rw [sectionFrame_recovery_first P lambdaValue h₀ h₁ hA hdet w] at h
  exact h

/-- The actual moving second equation has cubic part equal to the product
of the three Newton coordinates with the prescribed coefficient. -/
theorem framed_secondSection_leading_cubic (w : Fin 4 → K) :
    X ^ 4 ∣ linePolynomial (coefficients P lambdaValue) (secondSectionCoordinates (framedSecondSectionRoot P lambdaValue))
      (branchDirection (branchTangentInFrame P lambdaValue h₀ h₁ hA hdet 1 w)) -
      X ^ 3 * C (-lambdaValue * framedSecondSectionRoot P lambdaValue / 30 * w 0 * w 1 * w 2) := by
  have hr : (coefficients P lambdaValue).a5 + (coefficients P lambdaValue).a5Base * framedSecondSectionRoot P lambdaValue = 0 := by
    unfold framedSecondSectionRoot
    rw [mul_comm (coefficients P lambdaValue).a5Base, div_mul_cancel₀ _ hA, add_neg_cancel]
  have h := secondSection_branch_initialCubic_in_frame P lambdaValue (framedSecondSectionRoot P lambdaValue)
    (branchTangentInFrame P lambdaValue h₀ h₁ hA hdet 1 w) h₀ h₁ hr
  dsimp only at h
  rw [sectionFrame_recovery_second P lambdaValue h₀ h₁ hA hdet w] at h
  exact h

theorem framedCentre_atPoint (j : Fin 2) :
    framedConfigurationPoint P lambdaValue h₀ h₁ hA hdet ∘ framedCentre j =
      if j = 0 then 0 else secondSectionCoordinates (framedSecondSectionRoot P lambdaValue) := by
  by_cases hj : j = 0
  · funext l
    simp [framedCentre, hj]
  · funext l
    fin_cases l <;>
      simp [framedCentre, secondSectionCoordinates, hj, framedConfigurationPoint_root P lambdaValue h₀ h₁ hA hdet]

theorem framedAxis_atPoint (j : Fin 2) (k : Fin 4) :
    framedConfigurationPoint P lambdaValue h₀ h₁ hA hdet ∘ framedAxis j k =
      branchDirection (branchTangentInFrame P lambdaValue h₀ h₁ hA hdet j (Pi.single k 1)) := by
  let e := framedConfigurationPoint P lambdaValue h₀ h₁ hA hdet
  have he : e ∘ Pi.single k (1 : FrameChart) = Pi.single k (1 : K) := by
    funext l
    by_cases hl : l = k <;> simp [hl]
  have hm (l : Fin 4) : e ((chartFrameInverse j).mulVec (Pi.single k 1) l) =
      ((chartFrameInverse j).map e).mulVec (Pi.single k 1) l := by
    rw [← he]
    simp [Matrix.mulVec, dotProduct, map_sum, Matrix.map_apply]
  funext l
  fin_cases l <;> simp [framedAxis, framedDirection, branchDirection, branchTangentInFrame, e, hm]

def configurationNewtonAtPoint : NewtonFaceFamily K :=
  configurationNewtonFaces.map (framedConfigurationPoint P lambdaValue h₀ h₁ hA hdet)

theorem configurationNewtonFaces_atPoint_cubic (j : Fin 2) :
    (configurationNewtonAtPoint P lambdaValue h₀ h₁ hA hdet).cubic j =
      if j = 0 then -(coefficients P lambdaValue).a5 / 6
      else -lambdaValue * framedSecondSectionRoot P lambdaValue / 30 := by
  let e := framedConfigurationPoint P lambdaValue h₀ h₁ hA hdet
  have hR (q : ℚ) : e (chartRational q) = (q : K) :=
    DFunLike.congr_fun (Subsingleton.elim (e.comp chartRationalHom) (Rat.castHom K)) q
  have hA' := congrArg CubicCoefficients.a5
    (framedConfigurationPoint_coefficients P lambdaValue h₀ h₁ hA hdet)
  have hl := congrArg CubicCoefficients.lambda
    (framedConfigurationPoint_coefficients P lambdaValue h₀ h₁ hA hdet)
  have hr := framedConfigurationPoint_root P lambdaValue h₀ h₁ hA hdet
  change e framedCoefficients.a5 = (coefficients P lambdaValue).a5 at hA'
  change e framedCoefficients.lambda = lambdaValue at hl
  change e (frameChartMap universalSecondSectionRoot) = framedSecondSectionRoot P lambdaValue at hr
  change e (framedCubic j) = _
  by_cases hj : j = 0
  · rw [framedCubic, if_pos hj, if_pos hj, map_mul, hR, hA']
    norm_num <;> ring
  · rw [framedCubic, if_neg hj, if_neg hj, map_mul, map_mul, hR, hl, hr]
    norm_num <;> ring

theorem configurationNewtonFaces_atPoint_constant (j : Fin 2) :
    (configurationNewtonAtPoint P lambdaValue h₀ h₁ hA hdet).constant j =
      (linePolynomial (coefficients P lambdaValue)
        (if j = 0 then 0 else secondSectionCoordinates (framedSecondSectionRoot P lambdaValue))
        (branchDirection (branchTangentInFrame P lambdaValue h₀ h₁ hA hdet j (Pi.single 3 1)))).coeff 4 := by
  change framedConfigurationPoint P lambdaValue h₀ h₁ hA hdet
    ((linePolynomial framedCoefficients (framedCentre j) (framedAxis j 3)).coeff 4) = _
  rw [lineCoefficient_map, framedConfigurationPoint_coefficients, framedCentre_atPoint, framedAxis_atPoint]

theorem configurationNewtonFaces_atPoint_quartic (j : Fin 2) (a : NewtonAxis) :
    (configurationNewtonAtPoint P lambdaValue h₀ h₁ hA hdet).quartic j a =
      nonconstantAxisQuartic (coefficients P lambdaValue)
        (if j = 0 then 0 else secondSectionCoordinates (framedSecondSectionRoot P lambdaValue))
        (branchDirection (branchTangentInFrame P lambdaValue h₀ h₁ hA hdet j (Pi.single (axisFrameIndex a) 1)))
        (branchDirection (branchTangentInFrame P lambdaValue h₀ h₁ hA hdet j (Pi.single 3 1))) := by
  change (nonconstantAxisQuartic framedCoefficients (framedCentre j)
    (framedAxis j (axisFrameIndex a)) (framedAxis j 3)).map (framedConfigurationPoint P lambdaValue h₀ h₁ hA hdet) = _
  rw [nonconstantAxisQuartic_map, framedConfigurationPoint_coefficients, framedCentre_atPoint,
    framedAxis_atPoint, framedAxis_atPoint]

#print axioms framedConfigurationPoint_coefficients
#print axioms framed_firstSection_leading_cubic
#print axioms framed_secondSection_leading_cubic
#print axioms configurationNewtonFaces_atPoint_cubic
#print axioms configurationNewtonFaces_atPoint_constant
#print axioms configurationNewtonFaces_atPoint_quartic

end

end Mumford.CubicPlaneConfiguration
