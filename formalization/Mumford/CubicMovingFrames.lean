import Mumford.CubicMovingInitialForms
import Mumford.CubicCharts

/-! # Moving linear coordinates for the actual two singular sections -/

namespace Mumford.CubicPlaneConfiguration

open Polynomial Mumford.Cubic Mumford.CubicDivisorTransition

noncomputable section

variable {K : Type*} [Field K] [CharZero K]

/-- Include a direction in the plane of the branch equation, with zero covering direction. -/
def branchDirection (d : Direction K) : Fin 5 → K := ![d.h, d.b, d.f, d.x, 0]

/-- The three linear factors of the first tangent cubic and the fourth Newton coordinate. -/
def firstSectionFrame (C₀ : PlaneRows K) (d : Direction K) : NewtonCoordinates K :=
  let A := coefficients C₀ 0
  let v := branchDirection d
  let p := 3 * finiteLinearDirection A.a6 0 v
  let q := 2 * finiteLinearDirection A.j7 0 v
  let r := finiteLinearDirection A.j8 0 v
  ⟨p, q, r, d.h + p + q + r⟩

/-- The three linear factors of the second tangent cubic and the fourth Newton coordinate. -/
def secondSectionFrame (C₀ : PlaneRows K) (h : K) (d : Direction K) : NewtonCoordinates K :=
  let A := coefficients C₀ 0
  let v := branchDirection d
  let y := secondSectionCoordinates h
  let p := finiteLinearDirection A.v y v
  let q := d.b
  let r := 30 * finiteLinearDirection A.u y v
  ⟨p, q, r, d.h + p + q + r⟩

theorem firstSection_branch_initialCubic_in_frame (C₀ : PlaneRows K) (lambdaValue : K) (d : Direction K) :
    let A := coefficients C₀ lambdaValue
    let w := firstSectionFrame C₀ d
    X ^ 4 ∣ equationAlongLine A 0 (branchDirection d) -
      X ^ 3 * C (-A.a5 / 6 * w.p * w.q * w.r) := by
  have h := firstSection_initialCubic C₀ lambdaValue (branchDirection d)
  dsimp only at h ⊢
  have hzero : branchDirection d 4 = 0 := rfl
  rw [hzero, map_zero, mul_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero] at h
  convert h using 3
  simp only [firstSectionFrame, coefficients]
  ring

theorem secondSection_branch_initialCubic_in_frame (C₀ : PlaneRows K) (lambdaValue h : K) (d : Direction K)
    (hc₀ : C₀.entries 0 2 ≠ 0) (hc₁ : C₀.entries 1 2 ≠ 0)
    (hroot : (coefficients C₀ lambdaValue).a5 + (coefficients C₀ lambdaValue).a5Base * h = 0) :
    let w := secondSectionFrame C₀ h d
    X ^ 4 ∣ equationAlongLine (coefficients C₀ lambdaValue) (secondSectionCoordinates h) (branchDirection d) -
      X ^ 3 * C (-lambdaValue * h / 30 * w.p * w.q * w.r) := by
  have h₀ := secondSection_initialCubic C₀ lambdaValue h (branchDirection d) hc₀ hc₁ hroot
  dsimp only at h₀ ⊢
  have hzero : branchDirection d 4 = 0 := rfl
  rw [hzero, map_zero, mul_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero] at h₀
  convert h₀ using 3
  have hb : branchDirection d 1 = d.b := rfl
  rw [hb]
  simp only [secondSectionFrame, coefficients]
  congr 1
  ring

/-- The four plane rows of the configuration used for the compact witness. -/
def witnessRows (K : Type*) [Field K] : PlaneRows K :=
  ⟨![![-1, 4, -6, 4], ![-4, 15, -20, 10], ![-10, 36, -45, 20], ![-20, 70, -84, 35]]⟩

theorem firstSectionFrame_witness (d : Direction K) :
    firstSectionFrame (witnessRows K) d = localForms0 d := by
  apply NewtonCoordinates.ext <;>
    norm_num [firstSectionFrame, localForms0, witnessRows, coefficients, a6Coefficients,
      jCoefficients, uCoefficients, branchDirection, finiteLinearDirection] <;> ring

theorem secondSectionFrame_witness (d : Direction K) :
    secondSectionFrame (witnessRows K) (-5) d = localForms1 d := by
  apply NewtonCoordinates.ext <;>
    norm_num [secondSectionFrame, localForms1, witnessRows, coefficients, vCoefficients,
      uCoefficients, branchDirection, finiteLinearDirection, secondSectionCoordinates] <;> ring

theorem sectionFrames_witness_surjective :
    Function.Surjective (firstSectionFrame (witnessRows K)) ∧
      Function.Surjective (secondSectionFrame (witnessRows K) (-5)) := by
  constructor
  · intro w
    refine ⟨scaleDirection (35 : K)⁻¹ (inverseNumerator0 w), ?_⟩
    rw [firstSectionFrame_witness, localForms0_inverseNumerator, mul_inv_cancel₀ (by norm_num : (35 : K) ≠ 0)]
    apply NewtonCoordinates.ext <;> simp [scaleForms]
  · intro w
    refine ⟨scaleDirection (25 : K)⁻¹ (inverseNumerator1 w), ?_⟩
    rw [secondSectionFrame_witness, localForms1_inverseNumerator, mul_inv_cancel₀ (by norm_num : (25 : K) ≠ 0)]
    apply NewtonCoordinates.ext <;> simp [scaleForms]

#print axioms firstSection_branch_initialCubic_in_frame
#print axioms secondSection_branch_initialCubic_in_frame
#print axioms sectionFrames_witness_surjective

end

end Mumford.CubicPlaneConfiguration
