import Mumford.CubicQuarticCorrection

/-!
# Expansion of the actual chart after the quadratic changes

The parameter `X` scales a formal direction. The two formulas identify
the complete degree-three and degree-four terms after substitution of
the quadratic corrections. The remainder is explicitly divisible by
the fifth power of the parameter.
-/

namespace Mumford.Cubic

open Polynomial

noncomputable section

variable {K : Type*} [Field K] [CharZero K]

private def localLine (c d : NewtonCoordinates K) : NewtonCoordinates K[X] :=
  ⟨C c.p + X * C d.p, C c.q + X * C d.q, C c.r + X * C d.r, C c.t + X * C d.t⟩

omit [CharZero K] in
private theorem localLine_eval_zero (c d : NewtonCoordinates K) :
    mapNewtonCoordinates (evalRingHom 0) (localLine c d) = c := by
  apply NewtonCoordinates.ext <;> simp [localLine, mapNewtonCoordinates]

private def localQuarticPolynomial0 (c : NewtonCoordinates K[X]) : K[X] :=
  newtonQuartic0 (C (150 : K)⁻¹) (C (35 : K)⁻¹) c

private def localQuarticPolynomial1 (c : NewtonCoordinates K[X]) : K[X] :=
  newtonQuartic1 (C (150 : K)⁻¹) (C (25 : K)⁻¹) c

private def chartAlong0 (c : NewtonCoordinates K[X]) : K[X] :=
  let d := scaleDirection (C (35 : K)⁻¹) (inverseNumerator0 c)
  C (150 : K)⁻¹ * scaledCubicEquation (X * d.h) 1 (X * d.b) (X * d.f) (X * d.x) 0

private def chartAlong1 (c : NewtonCoordinates K[X]) : K[X] :=
  let d := scaleDirection (C (25 : K)⁻¹) (inverseNumerator1 c)
  C (150 : K)⁻¹ * scaledCubicEquation (-5 + X * d.h) 1 (X * d.b) (-1 + X * d.f) (1 + X * d.x) 0

private theorem chartAlong0_expansion (c : NewtonCoordinates K[X]) :
    ∃ g : K[X], chartAlong0 c =
      X ^ 3 * (C (-1 / 6 : K) * c.p * c.q * c.r) +
        X ^ 4 * localQuarticPolynomial0 c + X ^ 5 * g := by
  let d := scaleDirection (C (35 : K)⁻¹) (inverseNumerator0 c)
  have h_inv : (35 : K[X]) * C (35 : K)⁻¹ = 1 := by
    change C (35 : K) * C (35 : K)⁻¹ = C 1
    rw [← map_mul, mul_inv_cancel₀ (by norm_num : (35 : K) ≠ 0)]
  have hcoord : localForms0 d = c := by
    dsimp only [d]
    rw [localForms0_inverseNumerator, h_inv]
    apply NewtonCoordinates.ext <;> simp [scaleForms]
  have h_exp : ∃ a : K[X],
      scaledCubicEquation (X * d.h) 1 (X * d.b) (X * d.f) (X * d.x) 0 =
        X ^ 3 * (-25 * (localForms0 d).p * (localForms0 d).q * (localForms0 d).r) +
          X ^ 4 * scaledQuartic0 d + X ^ 5 * a :=
    ⟨_, expansion_at_o0 X d⟩
  obtain ⟨a, ha⟩ := h_exp
  have h_cubic : C (150 : K)⁻¹ * (-25 : K[X]) = C (-1 / 6 : K) := by
    rw [show (-25 : K[X]) = C (-25 : K) by simp [C_ofNat], ← map_mul]
    congr 1
    norm_num
  refine ⟨C (150 : K)⁻¹ * a, ?_⟩
  change C (150 : K)⁻¹ * scaledCubicEquation (X * d.h) 1 (X * d.b) (X * d.f) (X * d.x) 0 = _
  rw [ha, hcoord, ← h_cubic]
  change _ = X ^ 3 * _ + X ^ 4 * (C (150 : K)⁻¹ * scaledQuartic0 d) + X ^ 5 * _
  ring

private theorem chartAlong1_expansion (c : NewtonCoordinates K[X]) :
    ∃ g : K[X], chartAlong1 c =
      X ^ 3 * (C (4 / 3 : K) * c.p * c.q * c.r) +
        X ^ 4 * localQuarticPolynomial1 c + X ^ 5 * g := by
  let d := scaleDirection (C (25 : K)⁻¹) (inverseNumerator1 c)
  have h_inv : (25 : K[X]) * C (25 : K)⁻¹ = 1 := by
    change C (25 : K) * C (25 : K)⁻¹ = C 1
    rw [← map_mul, mul_inv_cancel₀ (by norm_num : (25 : K) ≠ 0)]
  have hcoord : localForms1 d = c := by
    dsimp only [d]
    rw [localForms1_inverseNumerator, h_inv]
    apply NewtonCoordinates.ext <;> simp [scaleForms]
  have h_exp : ∃ a : K[X],
      scaledCubicEquation (-5 + X * d.h) 1 (X * d.b) (-1 + X * d.f) (1 + X * d.x) 0 =
        X ^ 3 * (200 * (localForms1 d).p * (localForms1 d).q * (localForms1 d).r) +
          X ^ 4 * scaledQuartic1 d + X ^ 5 * a :=
    ⟨_, expansion_at_o1 X d⟩
  obtain ⟨a, ha⟩ := h_exp
  have h_cubic : C (150 : K)⁻¹ * (200 : K[X]) = C (4 / 3 : K) := by
    change C (150 : K)⁻¹ * C (200 : K) = _
    rw [← map_mul]
    congr 1
    norm_num
  refine ⟨C (150 : K)⁻¹ * a, ?_⟩
  change C (150 : K)⁻¹ *
    scaledCubicEquation (-5 + X * d.h) 1 (X * d.b) (-1 + X * d.f) (1 + X * d.x) 0 = _
  rw [ha, hcoord, ← h_cubic]
  change _ = X ^ 3 * _ + X ^ 4 * (C (150 : K)⁻¹ * scaledQuartic1 d) + X ^ 5 * _
  ring

omit [CharZero K] in
private theorem cancel_mixed_along_line (c d : NewtonCoordinates K) (κ Q₄ : K) (Q : K[X])
    (hQ : Q.eval 0 + κ * (d.p * c.q * c.r + c.p * d.q * c.r + c.p * c.q * d.r) = Q₄) :
    ∃ g : K[X], X ^ 3 * (C κ * (localLine c d).p * (localLine c d).q * (localLine c d).r) +
        X ^ 4 * Q =
      X ^ 3 * C (κ * c.p * c.q * c.r) + X ^ 4 * C Q₄ + X ^ 5 * g := by
  have hx : X ∣ Q - C (Q.eval 0) := by
    rw [X_dvd_iff, coeff_zero_eq_eval_zero]
    simp
  obtain ⟨a, ha⟩ := hx
  have he : Q = C (Q.eval 0) + X * a := by
    linear_combination ha
  refine ⟨a + C κ * (C d.p * C d.q * C c.r + C d.p * C c.q * C d.r +
    C c.p * C d.q * C d.r + X * C d.p * C d.q * C d.r), ?_⟩
  rw [he, ← hQ]
  simp only [localLine, map_add, map_mul]
  ring

/-- The nonmixed quartic part for either chart. -/
def axisQuarticValue (δ : K) (f : NewtonAxis → K[X]) (c : NewtonCoordinates K) : K :=
  δ * c.t ^ 4 +
    MvPolynomial.eval (fun | .p => c.p | .q => c.q | .r => c.r | .t => c.t | .z => 0)
      (axisQuartic .p (f .p) + axisQuartic .q (f .q) + axisQuartic .r (f .r))

/-- The equation of the finite chart at `o₀` on a corrected formal direction. -/
def correctedChart0 (c : NewtonCoordinates K) : K[X] :=
  chartAlong0 (localLine c (correction0 c))

/-- The equation of the finite chart at `o₁` on a corrected formal direction. -/
def correctedChart1 (c : NewtonCoordinates K) : K[X] :=
  chartAlong1 (localLine c (correction1 c))

theorem correctedChart0_mod_fifth_power (c : NewtonCoordinates K) :
    ∃ g : K[X], correctedChart0 c = X ^ 3 * C ((-1 / 6) * c.p * c.q * c.r) +
      X ^ 4 * C (axisQuarticValue (delta0 K) (edge0 K) c) + X ^ 5 * g := by
  let d := correction0 c
  let line := localLine c d
  let Q := localQuarticPolynomial0 line
  have hQ : Q.eval 0 = newtonQuartic0 (150 : K)⁻¹ (35 : K)⁻¹ c := by
    have hm := map_newtonQuartic0 (evalRingHom (0 : K))
      (C (150 : K)⁻¹) (C (35 : K)⁻¹) (localLine c d)
    rw [localLine_eval_zero] at hm
    simpa only [Q, localQuarticPolynomial0, line, coe_evalRingHom, eval_C] using hm
  obtain ⟨u, hu⟩ := chartAlong0_expansion line
  have hs : Q.eval 0 + (-1 / 6) * (d.p * c.q * c.r + c.p * d.q * c.r + c.p * c.q * d.r) =
      axisQuarticValue (delta0 K) (edge0 K) c := by
    rw [hQ]
    exact quartic_after_correction0 c.p c.q c.r c.t
  obtain ⟨v, hv⟩ := cancel_mixed_along_line c d (-1 / 6) _ Q hs
  refine ⟨v + u, ?_⟩
  change chartAlong0 line = _
  rw [hu, hv]
  ring

theorem correctedChart1_mod_fifth_power (c : NewtonCoordinates K) :
    ∃ g : K[X], correctedChart1 c = X ^ 3 * C ((4 / 3) * c.p * c.q * c.r) +
      X ^ 4 * C (axisQuarticValue (delta1 K) (edge1 K) c) + X ^ 5 * g := by
  let d := correction1 c
  let line := localLine c d
  let Q := localQuarticPolynomial1 line
  have hQ : Q.eval 0 = newtonQuartic1 (150 : K)⁻¹ (25 : K)⁻¹ c := by
    have hm := map_newtonQuartic1 (evalRingHom (0 : K))
      (C (150 : K)⁻¹) (C (25 : K)⁻¹) (localLine c d)
    rw [localLine_eval_zero] at hm
    simpa only [Q, localQuarticPolynomial1, line, coe_evalRingHom, eval_C] using hm
  obtain ⟨u, hu⟩ := chartAlong1_expansion line
  have hs : Q.eval 0 + (4 / 3) * (d.p * c.q * c.r + c.p * d.q * c.r + c.p * c.q * d.r) =
      axisQuarticValue (delta1 K) (edge1 K) c := by
    rw [hQ]
    exact quartic_after_correction1 c.p c.q c.r c.t
  obtain ⟨v, hv⟩ := cancel_mixed_along_line c d (4 / 3) _ Q hs
  refine ⟨v + u, ?_⟩
  change chartAlong1 line = _
  rw [hu, hv]
  ring

end

end Mumford.Cubic
