import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-! The signed local crossing of an outward ray with a
counterclockwise circle in the complex branch coordinate. -/

namespace MumfordUpstream

noncomputable section

/-- The unit complex number of the specified unwrapped angle. -/
def unitDirection (t : ℝ) : ℂ := Complex.exp ((t : ℂ) * Complex.I)

theorem rotationCircle_hasDerivAt (r t : ℝ) :
    HasDerivAt (fun s : ℝ => (r : ℂ) * unitDirection s)
      ((r : ℂ) * unitDirection t * Complex.I) t := by
  have hI (v : ℂ) : HasDerivAt (fun s : ℂ => s * Complex.I) Complex.I v := by
    simpa only [id_eq, one_mul] using (hasDerivAt_id v).mul_const Complex.I
  have h := ((Complex.hasDerivAt_exp ((t : ℂ) * Complex.I)).comp (t : ℂ) (hI t)).comp_ofReal
  simpa only [Function.comp_apply,unitDirection,mul_assoc] using h.const_mul (r : ℂ)

theorem outwardRay_hasDerivAt (r t : ℝ) :
    HasDerivAt (fun s : ℝ => (s : ℂ) * unitDirection t) (unitDirection t) r := by
  have h : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 r := by
    simpa using ((hasDerivAt_id (r : ℂ)).comp_ofReal)
  simpa only [one_mul] using h.mul_const (unitDirection t)

def orderedComplexArea (x y : ℂ) : ℝ := x.re*y.im - x.im*y.re

/-- The ordered real tangent vectors have determinant equal to the
radius at every ray of the genuine complex uniformizer. -/
theorem outwardRay_circle_area (r t : ℝ) :
    orderedComplexArea (unitDirection t) ((r : ℂ) * unitDirection t * Complex.I) = r := by
  have hNorm : ‖unitDirection t‖ = 1 := Complex.norm_exp_ofReal_mul_I t
  have hSq : (unitDirection t).re^2 + (unitDirection t).im^2 = 1 := by
    have h := Complex.sq_norm (unitDirection t)
    rw [hNorm, one_pow, Complex.normSq_apply] at h
    nlinarith only [h]
  simp only [orderedComplexArea, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, mul_one, add_zero, zero_add, sub_zero]
  linear_combination r * hSq

theorem outwardRay_circle_positive (r t : ℝ) (hr : 0 < r) :
    0 < orderedComplexArea (unitDirection t) ((r : ℂ) * unitDirection t * Complex.I) := by
  rw [outwardRay_circle_area]
  exact hr

/-- The holomorphic local coordinate in which the outward ray and
counterclockwise circle are respectively the real and imaginary axes. -/
def rayCircleCrossingChart (r θ : ℝ) (hr : 0 < r) : OpenPartialHomeomorph ℂ ℂ :=
  Complex.expOpenPartialHomeomorph.transHomeomorph
    (Homeomorph.mulLeft₀ ((r : ℂ) * unitDirection θ)
      (mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (Complex.exp_ne_zero _)))

theorem rayCircleCrossingChart_apply (r θ : ℝ) (hr : 0 < r) (z : ℂ) :
    rayCircleCrossingChart r θ hr z = ((r : ℂ) * unitDirection θ) * Complex.exp z := rfl

theorem rayCircleCrossingChart_zero_source (r θ : ℝ) (hr : 0 < r) :
    0 ∈ (rayCircleCrossingChart r θ hr).source := by
  change -Real.pi < (0 : ℂ).im ∧ (0 : ℂ).im < Real.pi
  simpa only [Complex.zero_im] using And.intro (neg_lt_zero.mpr Real.pi_pos) Real.pi_pos

theorem rayCircleCrossingChart_real_source (r θ x : ℝ) (hr : 0 < r) :
    (x : ℂ) ∈ (rayCircleCrossingChart r θ hr).source := by
  change -Real.pi < (x : ℂ).im ∧ (x : ℂ).im < Real.pi
  simpa only [Complex.ofReal_im] using And.intro (neg_lt_zero.mpr Real.pi_pos) Real.pi_pos

theorem rayCircleCrossingChart_real (r θ x : ℝ) (hr : 0 < r) :
    rayCircleCrossingChart r θ hr (x : ℂ) = ((r * Real.exp x : ℝ) : ℂ) * unitDirection θ := by
  rw [rayCircleCrossingChart_apply, Complex.ofReal_mul, Complex.ofReal_exp]
  ring

theorem rayCircleCrossingChart_imaginary (r θ y : ℝ) (hr : 0 < r) :
    rayCircleCrossingChart r θ hr ((y : ℂ) * Complex.I) = (r : ℂ) * unitDirection (θ + y) := by
  simp only [rayCircleCrossingChart_apply, unitDirection, Complex.ofReal_add, add_mul, Complex.exp_add, mul_assoc]

theorem rayCircleCrossingChart_derivative (r θ : ℝ) (hr : 0 < r) :
    HasDerivAt (rayCircleCrossingChart r θ hr) ((r : ℂ) * unitDirection θ) 0 ∧
      (r : ℂ) * unitDirection θ ≠ 0 := by
  refine ⟨?_,mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (Complex.exp_ne_zero _)⟩
  change HasDerivAt (fun z => ((r : ℂ) * unitDirection θ) * Complex.exp z) _ 0
  simpa only [Complex.exp_zero, mul_one] using
    (Complex.hasDerivAt_exp (0 : ℂ)).const_mul ((r : ℂ) * unitDirection θ)

/-- A point of the same positive ray has the exact real logarithmic
coordinate in the polar crossing chart. -/
theorem rayCircleCrossingChart_ray_inverse (r θ ρ : ℝ) (hr : 0 < r) (hρ : 0 < ρ)
    (z : ℂ) (hz : z ∈ (rayCircleCrossingChart r θ hr).source)
    (h : rayCircleCrossingChart r θ hr z = (ρ : ℂ) * unitDirection θ) :
    z = (Real.log (ρ/r) : ℂ) := by
  apply (rayCircleCrossingChart r θ hr).injOn hz
      (rayCircleCrossingChart_real_source r θ (Real.log (ρ/r)) hr)
  rw [h, rayCircleCrossingChart_real, Real.exp_log (div_pos hρ hr), mul_div_cancel₀ ρ hr.ne']

/-- The norm in the polar crossing chart is controlled by its real
coordinate, so a fixed-radius circle is the imaginary axis. -/
theorem rayCircleCrossingChart_circle_re (r θ : ℝ) (hr : 0 < r) (z : ℂ)
    (hz : ‖rayCircleCrossingChart r θ hr z‖ = r) :
    z.re = 0 := by
  rw [rayCircleCrossingChart_apply,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,
    unitDirection, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_exp] at hz
  apply Real.exp_injective
  rw [Real.exp_zero]
  exact mul_left_cancel₀ hr.ne' (hz.trans (mul_one r).symm)

#print axioms rotationCircle_hasDerivAt
#print axioms outwardRay_circle_positive
#print axioms rayCircleCrossingChart_real
#print axioms rayCircleCrossingChart_imaginary
#print axioms rayCircleCrossingChart_derivative
#print axioms rayCircleCrossingChart_ray_inverse
#print axioms rayCircleCrossingChart_circle_re

end

end MumfordUpstream
