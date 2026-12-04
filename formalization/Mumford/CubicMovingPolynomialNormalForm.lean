import Mumford.CubicDirectionLeading
import Mumford.CubicFramedSectionSpecialization

/-! The actual moving finite charts have the certified compact initial
polynomials on the configuration open. -/

namespace Mumford.CubicPlaneConfiguration

open Matrix Mumford.Cubic Mumford.CubicDivisorTransition

noncomputable section

set_option maxHeartbeats 700000

variable {K : Type*} [Field K] [CharZero K]
  (P : PlaneRows K) (lambdaValue : K)
  (h₀ : P.entries 0 2 ≠ 0) (h₁ : P.entries 1 2 ≠ 0)
  (hA : (coefficients P lambdaValue).a5Base ≠ 0)
  (hdet : sectionChartEvaluation P lambdaValue h₀ h₁ hA sectionFrameDeterminant ≠ 0)

/-- The two actual centers and the four inverse-frame columns in the
original five finite-chart coordinates. -/
def actualFramedCenter (j : Fin 2) : Fin 5 → K :=
  if j = 0 then 0 else secondSectionCoordinates (framedSecondSectionRoot P lambdaValue)

def actualFramedAxis (j : Fin 2) (i : Fin 4) : Fin 5 → K :=
  branchDirection (branchTangentInFrame P lambdaValue h₀ h₁ hA hdet j (Pi.single i 1))

/-- The inverse-frame columns recover the actual original tangent direction. -/
theorem actualFramedAxis_sum (j : Fin 2) (w : Fin 4 → K) :
    (fun k => ∑ i, actualFramedAxis P lambdaValue h₀ h₁ hA hdet j i k * w i) =
      branchDirection (branchTangentInFrame P lambdaValue h₀ h₁ hA hdet j w) := by
  let M := (chartFrameInverse j).map (framedConfigurationPoint P lambdaValue h₀ h₁ hA hdet)
  change (fun k => ∑ i, (![M.mulVec (Pi.single i 1) 0, M.mulVec (Pi.single i 1) 1,
    M.mulVec (Pi.single i 1) 2, M.mulVec (Pi.single i 1) 3, 0] : Fin 5 → K) k * w i) =
    ![M.mulVec w 0, M.mulVec w 1, M.mulVec w 2, M.mulVec w 3, 0]
  funext k
  fin_cases k <;> simp [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite]

/-- The cubic coefficient prescribed by the chart equation itself. -/
def actualFramedCubic (j : Fin 2) : K :=
  if j = 0 then -(coefficients P lambdaValue).a5 / 6 else -lambdaValue * framedSecondSectionRoot P lambdaValue / 30

theorem actualFramedTaylor_leading (j : Fin 2) :
    (∀ n < 3, frameLineCoefficient (coefficients P lambdaValue) (actualFramedCenter P lambdaValue j)
      (actualFramedAxis P lambdaValue h₀ h₁ hA hdet j) n = 0) ∧
    frameLineCoefficient (coefficients P lambdaValue) (actualFramedCenter P lambdaValue j)
        (actualFramedAxis P lambdaValue h₀ h₁ hA hdet j) 3 =
      MvPolynomial.C (actualFramedCubic P lambdaValue j) * MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 := by
  apply frameLineCoefficient_from_leading
  intro w
  rw [actualFramedAxis_sum]
  fin_cases j
  · simpa [actualFramedCenter, actualFramedCubic] using
      framed_firstSection_leading_cubic P lambdaValue h₀ h₁ hA hdet w
  · simpa [actualFramedCenter, actualFramedCubic] using
      framed_secondSection_leading_cubic P lambdaValue h₀ h₁ hA hdet w

/-- The translated polynomial in the actual inverse frame used at a
field-valued point of the ordered configuration chart. -/
def actualFramedBranchEquation (j : Fin 2) : BranchPolynomial K :=
  equationInFrame (coefficients P lambdaValue) (actualFramedCenter P lambdaValue j) (actualFramedAxis P lambdaValue h₀ h₁ hA hdet j)

/-- The actual two framed chart polynomials have the asserted normal form
and a remainder of degree at least five in the branch variables. -/
theorem actualFramedEquation_normalForm_on_open
    (hOpen : NewtonFaceFamily.fieldPoint (framedConfigurationPoint P lambdaValue h₀ h₁ hA hdet) ∈
      configurationNewtonFaces.principalOpen) (j : Fin 2) :
    ∃ (D : Fin 4 → BranchPolynomial K) (G : MvPolynomial NewtonVariable K),
      D 3 = 0 ∧ (∀ i, (D i).IsHomogeneous 2) ∧
      (∀ d ∈ G.support, d .z = 0 ∧ 5 ≤ ∑ i, d i) ∧
      let F := configurationNewtonAtPoint P lambdaValue h₀ h₁ hA hdet
      MvPolynomial.X .z ^ 2 + MvPolynomial.rename branchToNewton
          (branchCorrection D (actualFramedBranchEquation P lambdaValue h₀ h₁ hA hdet j)) =
        normalizedLocalPolynomial (F.cubic j) (F.constant j) (F.quartic j) + G := by
  let e := framedConfigurationPoint P lambdaValue h₀ h₁ hA hdet
  let F := configurationNewtonAtPoint P lambdaValue h₀ h₁ hA hdet
  have hCertificate : F.certificate ≠ 0 :=
    (configurationNewtonFaces.fieldPoint_mem_principalOpen e).mp hOpen
  have hTests : F.cubic j ≠ 0 ∧ QuarticFaceTests (F.constant j) (F.quartic j) :=
    F.quarticFaceTests_of_certificate_ne_zero hCertificate j
  have hκ : F.cubic j = actualFramedCubic P lambdaValue j :=
    configurationNewtonFaces_atPoint_cubic P lambdaValue h₀ h₁ hA hdet j
  have hκ' : actualFramedCubic P lambdaValue j ≠ 0 := by rw [← hκ]; exact hTests.1
  let κ : Kˣ := Units.mk0 (actualFramedCubic P lambdaValue j) hκ'
  let p := actualFramedCenter P lambdaValue j
  let v := actualFramedAxis P lambdaValue h₀ h₁ hA hdet j
  have hδ : F.constant j = (linePolynomial (coefficients P lambdaValue) p (v 3)).coeff 4 :=
    configurationNewtonFaces_atPoint_constant P lambdaValue h₀ h₁ hA hdet j
  have hf : F.quartic j = fun a => nonconstantAxisQuartic (coefficients P lambdaValue) p (v (branchAxisIndex a).castSucc) (v 3) := by
    funext a
    rw [configurationNewtonFaces_atPoint_quartic P lambdaValue h₀ h₁ hA hdet j a]
    cases a <;> rfl
  have hc := actualFramedTaylor_leading P lambdaValue h₀ h₁ hA hdet j
  obtain ⟨D, G, hT, hD, hG, hForm⟩ := correctedEquationInFrame_normalForm (coefficients P lambdaValue) p v κ hc.1 hc.2
  refine ⟨D, G, hT, hD, hG, ?_⟩
  have hk : (κ : K) = F.cubic j := hκ.symm
  rw [hk, ← hδ, ← hf] at hForm
  exact hForm

/-- On the certified open, simultaneous quadratic substitutions in the
actual two finite charts give the prescribed compact Newton polynomials.
Every such polynomial has nonzero gradient at each torus point. -/
theorem actualFramedEquation_newton_on_open
    (hOpen : NewtonFaceFamily.fieldPoint (framedConfigurationPoint P lambdaValue h₀ h₁ hA hdet) ∈
      configurationNewtonFaces.principalOpen) (j : Fin 2) :
    ∃ D : Fin 4 → BranchPolynomial K, D 3 = 0 ∧ (∀ i, (D i).IsHomogeneous 2) ∧
      ∀ {w : NewtonVariable → ℝ} {m : ℝ}, NewtonSupportingWeight w m →
        let g := MvPolynomial.weightedHomogeneousComponent w m
          (MvPolynomial.X .z ^ 2 + MvPolynomial.rename branchToNewton
            (branchCorrection D (actualFramedBranchEquation P lambdaValue h₀ h₁ hA hdet j)))
        let F := configurationNewtonAtPoint P lambdaValue h₀ h₁ hA hdet
        g = compactInitialFace (F.cubic j) (F.constant j) (F.quartic j) w m ∧
          ∀ x : NewtonVariable → K, (∀ l, x l ≠ 0) →
            ∃ l, MvPolynomial.eval x (MvPolynomial.pderiv l g) ≠ 0 := by
  let e := framedConfigurationPoint P lambdaValue h₀ h₁ hA hdet
  let F := configurationNewtonAtPoint P lambdaValue h₀ h₁ hA hdet
  have hCertificate : F.certificate ≠ 0 :=
    (configurationNewtonFaces.fieldPoint_mem_principalOpen e).mp hOpen
  have hTests : F.cubic j ≠ 0 ∧ QuarticFaceTests (F.constant j) (F.quartic j) :=
    F.quarticFaceTests_of_certificate_ne_zero hCertificate j
  obtain ⟨D, G, hT, hD, hG, hForm⟩ := actualFramedEquation_normalForm_on_open P lambdaValue h₀ h₁ hA hdet hOpen j
  refine ⟨D, hT, hD, ?_⟩
  intro w m hw
  let g := MvPolynomial.weightedHomogeneousComponent w m
    (MvPolynomial.X .z ^ 2 + MvPolynomial.rename branchToNewton
      (branchCorrection D (actualFramedBranchEquation P lambdaValue h₀ h₁ hA hdet j)))
  have hInitial : g = compactInitialFace (F.cubic j) (F.constant j) (F.quartic j) w m := by
    dsimp only [g]
    rw [hForm]
    exact initial_normalizedLocalPolynomial_add_high_degree hw _ _ _ _ hG
  change g = compactInitialFace (F.cubic j) (F.constant j) (F.quartic j) w m ∧ _
  refine ⟨hInitial, ?_⟩
  intro x hx
  change ∃ l, MvPolynomial.eval x (MvPolynomial.pderiv l g) ≠ 0
  rw [hInitial]
  exact compactInitialFace_has_nonzero_partial hTests.1 hTests.2 hw x hx

#print axioms actualFramedTaylor_leading
#print axioms actualFramedEquation_normalForm_on_open
#print axioms actualFramedEquation_newton_on_open

end

end Mumford.CubicPlaneConfiguration
