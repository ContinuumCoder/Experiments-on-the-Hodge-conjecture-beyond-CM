import MumfordUpstream.NormalChartAnalyticResidue

/-! Inverse interpretation of logarithmic coefficient functions as
actual forms on the punctured product chart. -/

namespace MumfordUpstream.LogarithmicMeridian

open Filter ContinuousAlternatingMap
open scoped Topology

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

private abbrev Tangential (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (n : ℕ) :=
  E [⋀^Fin n]→L[ℂ] ℂ

private abbrev Ambient (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (n : ℕ) :=
  (E × ℂ) [⋀^Fin n]→L[ℂ] ℂ

/-- The punctured-chart form represented by the horizontal coefficient
and the coefficient of the logarithmic normal covector. -/
def logarithmicFormOfCoefficients {n : ℕ}
    (a : E × ℂ → Tangential E (n+1)) (b : E × ℂ → Tangential E n)
    (z : E × ℂ) : Ambient E (n+1) :=
  ambientHorizontalExtension (a z) + z.2⁻¹ • ambientVerticalExtension (b z)

theorem logarithmicFormOfCoefficients_tangential {n : ℕ}
    (a : E × ℂ → Tangential E (n+1)) (b : E × ℂ → Tangential E n)
    (z : E × ℂ) :
    ambientTangentialCoefficient (logarithmicFormOfCoefficients a b z) = a z := by
  have h v : ambientTangentialCoefficient
      (ambientHorizontalExtension (a z) + z.2⁻¹ • ambientVerticalExtension (b z)) v =
      ambientTangentialCoefficient (ambientHorizontalExtension (a z)) v +
        z.2⁻¹ • ambientTangentialCoefficient (ambientVerticalExtension (b z)) v := rfl
  ext v
  rw [logarithmicFormOfCoefficients,h,ambientTangentialCoefficient_horizontalExtension,
    ambientTangentialCoefficient_verticalExtension]
  simp

theorem logarithmicFormOfCoefficients_normal {n : ℕ}
    (a : E × ℂ → Tangential E (n+1)) (b : E × ℂ → Tangential E n)
    (z : E × ℂ) :
    ambientNormalCoefficient (logarithmicFormOfCoefficients a b z) = z.2⁻¹ • b z := by
  have h v : ambientNormalCoefficient
      (ambientHorizontalExtension (a z) + z.2⁻¹ • ambientVerticalExtension (b z)) v =
      ambientNormalCoefficient (ambientHorizontalExtension (a z)) v +
        z.2⁻¹ • ambientNormalCoefficient (ambientVerticalExtension (b z)) v := rfl
  ext v
  rw [logarithmicFormOfCoefficients,h,ambientNormalCoefficient_horizontalExtension,
    ambientNormalCoefficient_verticalExtension]
  simp

theorem logarithmicFormOfCoefficients_analyticAt {n : ℕ}
    {a : E × ℂ → Tangential E (n+1)} {b : E × ℂ → Tangential E n}
    {z : E × ℂ} (hz : z.2 ≠ 0) (ha : AnalyticAt ℂ a z) (hb : AnalyticAt ℂ b z) :
    AnalyticAt ℂ (logarithmicFormOfCoefficients a b) z := by
  exact (ambientHorizontalExtension_analyticAt ha).add
    ((analyticAt_snd.inv hz).smul (ambientVerticalExtension_analyticAt hb))

/-- The actual exterior differential of the punctured-chart form
has tangential coefficient (d_D a) and logarithmic normal
coefficient (z,partial_z a - d_D b). -/
theorem logarithmicFormOfCoefficients_extDeriv {n : ℕ}
    {a : E × ℂ → Tangential E (n+1)} {b : E × ℂ → Tangential E n}
    {z : E × ℂ} (hz : z.2 ≠ 0) (ha : AnalyticAt ℂ a z) (hb : AnalyticAt ℂ b z) :
    let dform := extDeriv (logarithmicFormOfCoefficients a b) z
    ambientTangentialCoefficient dform = extDeriv (fun x : E => a (x,z.2)) z.1 ∧
      z.2 • ambientNormalCoefficient dform = z.2 • fderiv ℂ a z (0,1) -
        extDeriv (fun x : E => b (x,z.2)) z.1 := by
  have h := (logarithmicFormOfCoefficients_analyticAt hz ha hb).differentiableAt
  dsimp only
  constructor
  · rw [ambientTangentialCoefficient_extDeriv _ _ h]
    simp_rw [logarithmicFormOfCoefficients_tangential]
  · rw [ambientLogNormalCoefficient_extDeriv _ _ h]
    simp_rw [logarithmicFormOfCoefficients_tangential,logarithmicFormOfCoefficients_normal,
      smul_smul,mul_inv_cancel₀ hz,one_smul]

/-- Once the chosen additional boundary equation is invertible, the
normal logarithmic coefficient of a numerator divided by both
equations continues over the normal divisor by canceling the actual
normal coordinate. -/
theorem logarithmicNormalCoefficient_cancel_equation {n : ℕ}
    (W : E × ℂ → Ambient E (n+1)) (t : E × ℂ → ℂ) {z : E × ℂ}
    (hz : z.2 ≠ 0) :
    z.2 • ambientNormalCoefficient ((z.2 * t z)⁻¹ • W z) =
      (t z)⁻¹ • ambientNormalCoefficient (W z) := by
  have h (a : ℂ) (w : Ambient E (n+1)) :
      ambientNormalCoefficient (a • w) = a • ambientNormalCoefficient w := by
    ext v
    rfl
  rw [h,smul_smul,mul_inv_rev,← mul_assoc,mul_comm z.2,mul_assoc,
    mul_inv_cancel₀ hz,mul_one]

#print axioms logarithmicFormOfCoefficients_analyticAt
#print axioms logarithmicFormOfCoefficients_extDeriv
#print axioms logarithmicNormalCoefficient_cancel_equation

end
end MumfordUpstream.LogarithmicMeridian
