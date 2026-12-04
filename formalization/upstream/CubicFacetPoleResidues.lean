import Mumford.CubicWeightedInitial
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! The meromorphic primitive on the two-axis complement in a
weighted Newton chart and its coefficients along the two axes. -/

namespace MumfordUpstream.CubicFacetPoleResidues

open Polynomial

noncomputable section

/-- The chart for the facet on which the (p) coordinate has weight two.
The chart variable of weight one in the denominator has been set to one. -/
def facetEquation (κ δ : ℂ) (φ ψ : ℂ[X]) (z p q r : ℂ) : ℂ :=
  z ^ 2 + κ * p * q * r + φ.eval q + ψ.eval r + δ

theorem facetEquation_axisRestriction (κ δ : ℂ) (φ ψ : ℂ[X]) (hψ : ψ.eval 0 = 0)
    (z p q : ℂ) :
    facetEquation κ δ φ ψ z p q 0 = z ^ 2 + φ.eval q + δ := by
  simp [facetEquation, hψ]

/-- Away from both axes, replacing (p) by the equation gives the
round-trip coordinate change used to compare the two puncture tubes. -/
theorem facetEquation_solve (κ δ : ℂ) (φ ψ : ℂ[X]) (z q r : ℂ)
    (hc : κ * q * r ≠ 0) :
    Function.Bijective (fun p => facetEquation κ δ φ ψ z p q r) := by
  refine ⟨?_, fun u => ⟨(u - z ^ 2 - φ.eval q - ψ.eval r - δ) / (κ * q * r), ?_⟩⟩
  · intro p p' h
    apply mul_left_cancel₀ hc
    change facetEquation κ δ φ ψ z p q r = facetEquation κ δ φ ψ z p' q r at h
    unfold facetEquation at h
    linear_combination h
  · unfold facetEquation
    linear_combination div_mul_cancel₀ (u - z ^ 2 - φ.eval q - ψ.eval r - δ) hc

/-- The coefficient of the primitive in the remaining three
coordinate differentials. Its (p)-derivative gives the double pole. -/
def primitiveCoefficient (κ δ : ℂ) (φ ψ : ℂ[X])
    (l : ℂ → ℂ → ℂ) (z p q r : ℂ) : ℂ :=
  -(l q r) / (κ * q * r * facetEquation κ δ φ ψ z p q r)

theorem primitiveCoefficient_hasDerivAt (κ δ : ℂ) (φ ψ : ℂ[X])
    (l : ℂ → ℂ → ℂ) (z p q r : ℂ) (hc : κ * q * r ≠ 0)
    (hu : facetEquation κ δ φ ψ z p q r ≠ 0) :
    HasDerivAt (fun x => primitiveCoefficient κ δ φ ψ l z x q r)
      (l q r / (facetEquation κ δ φ ψ z p q r) ^ 2) p := by
  have hL : HasDerivAt (fun x => facetEquation κ δ φ ψ z x q r) (κ * q * r) p := by
    unfold facetEquation
    simpa only [id_eq, mul_one, mul_assoc, mul_comm, mul_left_comm] using
      (((((hasDerivAt_id p).const_mul (κ * q * r)).const_add (z ^ 2)).add_const
        (φ.eval q)).add_const (ψ.eval r)).add_const δ
  have hD := (hasDerivAt_const p (-(l q r))).div (hL.const_mul (κ * q * r)) (mul_ne_zero hc hu)
  convert hD using 1
  · rfl
  · have hq : q ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hc)
    have hr : r ≠ 0 := right_ne_zero_of_mul hc
    have hκ : κ ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hc)
    field_simp [hκ, hq, hr, hu] <;> ring

/-- Multiplication by the axis parameter removes the logarithmic
denominator of the primitive before taking its (r=0) value. -/
def axisRegularCoefficient (κ δ : ℂ) (φ ψ : ℂ[X])
    (l : ℂ → ℂ → ℂ) (z p q r : ℂ) : ℂ :=
  -(l q r) / (κ * q * facetEquation κ δ φ ψ z p q r)

theorem axisRegularCoefficient_eq (κ δ : ℂ) (φ ψ : ℂ[X])
    (l : ℂ → ℂ → ℂ) (z p q r : ℂ) (hc : κ * q * r ≠ 0)
    (hu : facetEquation κ δ φ ψ z p q r ≠ 0) :
    r * primitiveCoefficient κ δ φ ψ l z p q r =
      axisRegularCoefficient κ δ φ ψ l z p q r := by
  have h₁ : r ≠ 0 := right_ne_zero_of_mul hc
  have h₂ : κ * q ≠ 0 := left_ne_zero_of_mul hc
  unfold primitiveCoefficient axisRegularCoefficient
  field_simp

theorem axisRegularCoefficient_at_zero (κ δ : ℂ) (φ ψ : ℂ[X]) (hψ : ψ.eval 0 = 0)
    (a c z p q : ℂ) :
    axisRegularCoefficient κ δ φ ψ (fun x _ => a * x + c) z p q 0 =
      -(a * q + c) / (κ * q * (z ^ 2 + φ.eval q + δ)) := by
  rw [axisRegularCoefficient, facetEquation_axisRestriction κ δ φ ψ hψ]

/-- The numerator of the simple residue at the zero of the
quadratic factor in (z), read in the (q) coordinate. -/
def ellipticResidueCoefficient (κ a c z q : ℂ) : ℂ :=
  -(a * q + c) / (κ * q * (2 * z))

theorem ellipticResidueCoefficient_odd (κ a c z q : ℂ) :
    ellipticResidueCoefficient κ a c (-z) q = -ellipticResidueCoefficient κ a c z q := by
  rw [ellipticResidueCoefficient, ellipticResidueCoefficient, mul_neg, mul_neg, div_neg]

theorem ellipticResidueCoefficient_remove_puncture (κ a c z q : ℂ) (hκ : κ ≠ 0)
    (hq : q ≠ 0) (hz : z ≠ 0) :
    q * ellipticResidueCoefficient κ a c z q = -(a * q + c) / (κ * (2 * z)) := by
  unfold ellipticResidueCoefficient
  field_simp

#print axioms primitiveCoefficient_hasDerivAt
#print axioms axisRegularCoefficient_at_zero
#print axioms ellipticResidueCoefficient_remove_puncture

end

end MumfordUpstream.CubicFacetPoleResidues
