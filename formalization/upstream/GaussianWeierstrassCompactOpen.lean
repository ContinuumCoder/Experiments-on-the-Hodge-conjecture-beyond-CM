import MumfordUpstream.GaussianWeierstrassPointQuotient
import MumfordUpstream.GaussianOrderedAffineScheme

/-! The Gaussian Weierstrass point map on the unmarked open of the five
native projective curves. -/

namespace MumfordUpstream.GaussianWeierstrassPointQuotient

open Polynomial Set Mumford.Cubic
open MumfordUpstream.CyclicPeriodCompactCurve MumfordUpstream.GaussianAuxiliaryCurves
open MumfordUpstream.GaussianBoundaryParameter
open scoped BigOperators

noncomputable section

private theorem exists_compact_e₀_point (v : E₀Chart) : ∃ z, e₀Coordinates z = v := by
  let w : FinitePoint .E₀ := ⟨v.val, by
    change v.1.2 ^ 2 = ((X : ℂ[X]) * (X ^ 2 + 1)).eval v.1.1
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_one]
    rw [v.property.2]
    ring⟩
  let z : FiniteUnmarkedPoint .E₀ := ⟨w, by
    change finiteParameterPoint v.1.1 ∉ {finiteParameterPoint 0, reciprocalParameterPoint 0}
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨fun h => v.property.1 (nativeFiniteParameterPoint_injective h),
      nativeFiniteParameterPoint_ne_infinity _⟩⟩
  refine ⟨compactUnmarkedHomeomorph .E₀ z, Subtype.ext ?_⟩
  simp only [e₀Coordinates, Homeomorph.symm_apply_apply]
  rfl

private theorem exists_compact_eg_point (v : EgChart) : ∃ z, gaussianCoordinates z = v := by
  let s := v.val.1
  let zg := v.val.2
  have hs : s ≠ 0 := v.property.1
  have hs₁ : s - 1 ≠ 0 := sub_ne_zero.mpr v.property.2.1
  have hz₄ : zg ^ 4 = s ^ 3 * (s - 1) ^ 3 := v.property.2.2
  have hzg : zg ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by decide : 4 ≠ 0)] at hz₄
    exact mul_ne_zero (pow_ne_zero _ hs) (pow_ne_zero _ hs₁) hz₄.symm
  let u := s * (s - 1) / zg
  let w : FinitePoint .E_g := ⟨(s, u), by
    change u ^ 4 = ((X : ℂ[X]) * (X - 1)).eval s
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one]
    dsimp only [u]
    rw [div_pow, mul_pow, hz₄]
    field_simp [hs, hs₁]⟩
  let z : FiniteUnmarkedPoint .E_g := ⟨w, by
    change finiteParameterPoint s ∉ {finiteParameterPoint 0, finiteParameterPoint 1, reciprocalParameterPoint 0}
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨fun h => hs (nativeFiniteParameterPoint_injective h),
      fun h => v.property.2.1 (nativeFiniteParameterPoint_injective h),
      nativeFiniteParameterPoint_ne_infinity _⟩⟩
  refine ⟨compactUnmarkedHomeomorph .E_g z, Subtype.ext ?_⟩
  simp only [gaussianCoordinates, Homeomorph.symm_apply_apply, finiteGaussianOriginalCoordinates]
  change (s, s * (s - 1) / (s * (s - 1) / zg)) = (s, zg)
  congr 1
  rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ (mul_ne_zero hs hs₁)]

variable (p : IncidenceIndex → ℂ) (hp : Function.Injective p)

/-- The finite formula accounts for every combination of complex points
in the five branch-free affine charts. -/
theorem compactOrderedCoordinates_surjective : Function.Surjective (compactOrderedCoordinates p hp) := by
  rintro ⟨c, v, w⟩
  obtain ⟨e₀, h₀⟩ := exists_compact_e₀_point v
  obtain ⟨eg, hg⟩ := exists_compact_eg_point w
  refine ⟨((fun i => compactPeriodOpenCoordinateHomeomorph .gaussian p hp (c i)), e₀, eg), ?_⟩
  simp only [compactOrderedCoordinates, Homeomorph.symm_apply_apply, h₀, hg]

/-- Evaluation of the Gaussian quotient coordinates on points of the native
compact product open. -/
def compactToWeierstrass (z : CompactOrderedOpen p hp) : BranchFreeWeierstrass p :=
  toBranchFreeWeierstrass (compactOrderedCoordinates p hp z)

theorem compactToWeierstrass_surjective : Function.Surjective (compactToWeierstrass p hp) :=
  toBranchFreeWeierstrass_surjective.comp (compactOrderedCoordinates_surjective p hp)

theorem compactToWeierstrass_eq_iff (z w : CompactOrderedOpen p hp) :
    compactToWeierstrass p hp z = compactToWeierstrass p hp w ↔
      SameOrbit (compactOrderedCoordinates p hp z) (compactOrderedCoordinates p hp w) := by
  rw [← toWeierstrassPoint_eq_iff]
  exact Subtype.ext_iff

theorem compactToWeierstrass_parameter (z : CompactOrderedOpen p hp) :
    weierstrassParameter (compactToWeierstrass p hp z) =
      chartParameter (compactOrderedCoordinates p hp z) :=
  weierstrassParameter_comp _

#print axioms compactToWeierstrass_surjective
#print axioms compactToWeierstrass_eq_iff
#print axioms compactToWeierstrass_parameter

end

end MumfordUpstream.GaussianWeierstrassPointQuotient
