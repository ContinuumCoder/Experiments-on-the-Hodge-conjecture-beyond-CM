import Mumford.CubicTangentThirdIntersection
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Algebra.MvPolynomial.CommRing

/-! The third-point parametrization as a map of coordinate rings. The
localized parameter space maps into `z ≠ 0` of the original affine cubic. -/

namespace Mumford.CubicDivisorTransition

open MvPolynomial

noncomputable section

variable {K : Type*} [Field K] (A : CubicCoefficients K)

abbrev TangentParameterPolynomial := MvPolynomial (Fin 4) K

private abbrev P := TangentParameterPolynomial (K := K)
private abbrev h : P (K := K) := X 0
private abbrev t : P (K := K) := X 1
private abbrev r : P (K := K) := X 2
private abbrev w : P (K := K) := X 3
private abbrev Ap := A.map (C : K →+* P)
private abbrev α : P (K := K) := C A.a6.f⁻¹

def tangentParameterBase : P (K := K) := -finiteLinear (Ap A).a6 h 1 0 0 t * α A

def tangentParameterBDirection : P (K := K) :=
  ((Ap A).a5 + (Ap A).a5Base * h) *
    finiteLinear (Ap A).j7 h 1 0 (tangentParameterBase A) t *
    finiteLinear (Ap A).j8 h 1 0 (tangentParameterBase A) t

def tangentParameterFDirection : P (K := K) :=
  (-finiteDirection (Ap A).a6 h 1 0 r * tangentParameterBDirection A -
    (Ap A).lambda * h * finiteLinear (Ap A).u h 1 0 (tangentParameterBase A) t *
      finiteLinear (Ap A).v h 1 0 (tangentParameterBase A) t) * α A

private abbrev b := tangentParameterBDirection A
private abbrev d := tangentParameterFDirection A

def tangentParameterQuadratic : P (K := K) :=
  tangentQuadratic (Ap A) h (tangentParameterBase A) t (b A) (d A) (r*b A) (w*b A)

def tangentParameterCubic : P (K := K) := finiteEquation (Ap A) h 0 (b A) (d A) (r*b A) (w*b A)

def tangentParameterDenominator : P (K := K) :=
  b A * tangentParameterCubic A * w * tangentParameterQuadratic A

abbrev TangentParameterRing := Localization.Away (tangentParameterDenominator A)

private abbrev j := algebraMap (P (K := K)) (TangentParameterRing A)

def tangentParameterCubicInverse : TangentParameterRing A :=
  j A (b A * w * tangentParameterQuadratic A) * IsLocalization.Away.invSelf (tangentParameterDenominator A)

theorem tangentParameterCubicInverse_mul : j A (tangentParameterCubic A) * tangentParameterCubicInverse A = 1 := by
  change j A (tangentParameterCubic A) * (j A (b A*w*tangentParameterQuadratic A) * _) = 1
  rw [← mul_assoc,← map_mul]
  convert IsLocalization.Away.mul_invSelf (S := TangentParameterRing A) (tangentParameterDenominator A) using 2
  simp only [tangentParameterDenominator]
  ring

def tangentParameterStep : TangentParameterRing A := -j A (tangentParameterQuadratic A) * tangentParameterCubicInverse A

def tangentParameterCoordinates : Fin 5 → TangentParameterRing A :=
  ![j A h, tangentParameterStep A * j A (b A),
    j A (tangentParameterBase A) + tangentParameterStep A * j A (d A),
    j A t + tangentParameterStep A * j A (r*b A), tangentParameterStep A * j A (w*b A)]

private theorem parameterBaseOnLine (ha : A.a6.f ≠ 0) :
    finiteLinear (Ap A).a6 h 1 0 (tangentParameterBase A) t = 0 := by
  have hinv : (Ap A).a6.f * α A = 1 := by
    change C A.a6.f * C A.a6.f⁻¹ = 1
    rw [← map_mul,mul_inv_cancel₀ ha,map_one]
  let u := finiteLinear (Ap A).a6 h 1 0 0 t
  have hu : finiteLinear (Ap A).a6 h 1 0 (tangentParameterBase A) t =
      u + (Ap A).a6.f * tangentParameterBase A := by
    simp only [finiteLinear,u]
    ring
  rw [hu]
  change u + (Ap A).a6.f * (-u*α A) = 0
  rw [mul_left_comm,hinv,mul_one,add_neg_cancel]

private theorem parameterDirectionTangent (ha : A.a6.f ≠ 0) :
    tangentLinear (Ap A) h (tangentParameterBase A) t (b A) (d A) (r*b A) = 0 := by
  have hinv : (Ap A).a6.f * α A = 1 := by
    change C A.a6.f * C A.a6.f⁻¹ = 1
    rw [← map_mul,mul_inv_cancel₀ ha,map_one]
  let B := b A
  let U := finiteLinear (Ap A).u h 1 0 (tangentParameterBase A) t
  let V := finiteLinear (Ap A).v h 1 0 (tangentParameterBase A) t
  let L := finiteDirection (Ap A).a6 h 1 0 r
  have hh : finiteDirection (Ap A).a6 h B (d A) (r*B) = (L*B) + (Ap A).a6.f * d A := by
    simp only [L,finiteDirection,finiteLinear]
    ring
  unfold tangentLinear
  rw [hh]
  change -((Ap A).lambda*h*B*U*V) -
    ((Ap A).a5+(Ap A).a5Base*h) * (L*B +(Ap A).a6.f*d A) * _ * _ = 0
  have hb (v : P (K := K)) : ((Ap A).a5+(Ap A).a5Base*h) * v *
      finiteLinear (Ap A).j7 h 1 0 (tangentParameterBase A) t *
      finiteLinear (Ap A).j8 h 1 0 (tangentParameterBase A) t = v*B := by
    unfold B b tangentParameterBDirection
    ring
  rw [hb]
  have he : (Ap A).a6.f * d A = -L*B - (Ap A).lambda*h*U*V := by
    change _ * ((-L*B - (Ap A).lambda*h*U*V) * α A) = _
    rw [mul_left_comm, hinv,mul_one]
  rw [he]
  ring

/-- The localized parametrization satisfies the original cubic equation
in its coordinate ring. -/
theorem tangentParameterCoordinates_onCubic (ha : A.a6.f ≠ 0) :
    finiteEquation (A.map (algebraMap K (TangentParameterRing A))) (tangentParameterCoordinates A 0) 1
      (tangentParameterCoordinates A 1) (tangentParameterCoordinates A 2)
      (tangentParameterCoordinates A 3) (tangentParameterCoordinates A 4) = 0 := by
  let R := TangentParameterRing A
  let A' := A.map (algebraMap K R)
  have hA : (Ap A).map (j A) = A' := rfl
  let u := j A (tangentParameterBase A)
  let s := tangentParameterStep A
  have hu : finiteLinear A'.a6 (j A h) 1 0 u (j A t) = 0 := by
    have H := congrArg (j A) (parameterBaseOnLine A ha)
    simp only [finiteLinear,map_add,map_mul,map_one,map_zero] at H ⊢
    exact H
  have ht : tangentLinear A' (j A h) u (j A t) (j A (b A)) (j A (d A)) (j A (r*b A)) = 0 := by
    have H := congrArg (j A) (parameterDirectionTangent A ha)
    simp only [tangentLinear,finiteLinear,finiteDirection,map_add,map_mul,map_sub,map_neg,map_one,map_zero] at H ⊢
    exact H
  have hβ : tangentQuadratic A' (j A h) u (j A t) (j A (b A)) (j A (d A)) (j A (r*b A)) (j A (w*b A)) =
    j A (tangentParameterQuadratic A) := by
    simp only [tangentParameterQuadratic,tangentQuadratic,finiteLinear,finiteDirection,map_add,map_mul,map_sub,map_pow,map_one,map_zero]
    rfl
  have hγ : finiteEquation A' (j A h) 0 (j A (b A)) (j A (d A)) (j A (r*b A)) (j A (w*b A)) =
    j A (tangentParameterCubic A) := by
    simpa only [tangentParameterCubic,map_finiteEquation,hA,map_zero]
  change finiteEquation A' (j A h) 1 (s*j A (b A)) (u+s*j A (d A)) (j A t+s*j A (r*b A)) (s*j A (w*b A)) = 0
  rw [finiteEquation_line_at_a6 A' _ _ _ _ _ _ _ s hu,ht,hβ,hγ]
  have hs : s * j A (tangentParameterCubic A) = -j A (tangentParameterQuadratic A) := by
    change (-j A (tangentParameterQuadratic A) * tangentParameterCubicInverse A) * j A (tangentParameterCubic A) = _
    rw [mul_assoc,mul_comm (tangentParameterCubicInverse A),tangentParameterCubicInverse_mul,mul_one]
  linear_combination s^2 * hs

/-- Evaluate the polynomial numerators of the tangent construction. -/
private theorem tangentParameter_numerators_eval (h₀ t₀ r₀ w₀ : K)
    (hB : tangentCoefficientA6 A h₀ (tangentBaseF A h₀ t₀) t₀ ≠ 0) :
    let u := tangentBaseF A h₀ t₀
    let B := tangentCoefficientA6 A h₀ u t₀
    let D := tangentDirectionF A h₀ u t₀ r₀
    let β := tangentQuadratic A h₀ u t₀ 1 D r₀ w₀
    let γ := finiteEquation A h₀ 0 1 D r₀ w₀
    let e : P (K := K) →ₐ[K] K := MvPolynomial.aeval ![h₀,t₀,r₀,w₀]
    e (tangentParameterBase A) = u ∧ e (b A) = B ∧ e (d A) = B*D ∧
      e (tangentParameterQuadratic A) = B^2*β ∧ e (tangentParameterCubic A) = B^3*γ := by
  let u := tangentBaseF A h₀ t₀
  let B := tangentCoefficientA6 A h₀ u t₀
  let D := tangentDirectionF A h₀ u t₀ r₀
  let e : P (K := K) →ₐ[K] K := MvPolynomial.aeval ![h₀,t₀,r₀,w₀]
  have heC (k : K) : e (C k) = k := MvPolynomial.aeval_C _ _
  have heA : (Ap A).map e = A := by
    have hL (L : LinearCoefficients K) : (L.map (C : K →+* P)).map e = L := by
      cases L
      simp only [LinearCoefficients.map,heC]
    cases A
    simp only [CubicCoefficients.map,hL,heC]
  have eh : e h = h₀ := MvPolynomial.aeval_X _ _
  have et : e t = t₀ := MvPolynomial.aeval_X _ _
  have er : e r = r₀ := MvPolynomial.aeval_X _ _
  have ew : e w = w₀ := MvPolynomial.aeval_X _ _
  have hLin (L : LinearCoefficients K) (v₀ v₁ v₂ v₃ v₄ : P (K := K)) :
      e (finiteLinear (L.map (C : K →+* P)) v₀ v₁ v₂ v₃ v₄) =
        finiteLinear L (e v₀) (e v₁) (e v₂) (e v₃) (e v₄) := by
    simp only [finiteLinear,LinearCoefficients.map,map_add,map_mul,heC]
  have eu : e (tangentParameterBase A) = u := by
    change e (-finiteLinear (A.a6.map (C : K →+* P)) h 1 0 0 t * C A.a6.f⁻¹) = u
    rw [map_mul,map_neg,hLin,eh,et,map_one,map_zero,heC]
    simp only [u,tangentBaseF,div_eq_mul_inv]
  have eB : e (b A) = B := by
    unfold b tangentParameterBDirection B tangentCoefficientA6
    simp only [CubicCoefficients.map,map_mul,map_add,hLin,heC,map_one,map_zero,eh,et,eu]
  have eD : e (d A) = B*D := by
    simp only [d,tangentParameterFDirection,finiteDirection,CubicCoefficients.map,map_mul,map_neg,map_sub,
      hLin,heC,map_zero,map_one,eh,et,eu,er,eB]
    change (-finiteLinear A.a6 h₀ 0 1 0 r₀*B -
      A.lambda*h₀*finiteLinear A.u h₀ 1 0 u t₀*finiteLinear A.v h₀ 1 0 u t₀) * A.a6.f⁻¹ = B*D
    simp only [D,tangentDirectionF,div_eq_mul_inv,finiteDirection,tangentCoefficientB]
    have hb' : tangentCoefficientA6 A h₀ u t₀ = B := rfl
    rw [hb']
    field_simp [show B ≠ 0 from hB]
    <;> ring
  refine ⟨eu,eB,eD,?_,?_⟩
  · change e (tangentParameterQuadratic A) = B^2 * tangentQuadratic A h₀ u t₀ 1 D r₀ w₀
    have hscale := tangentQuadratic_direction_scale A h₀ u t₀ 1 D r₀ w₀ B
    rw [mul_one,mul_comm B r₀,mul_comm B w₀] at hscale
    simp only [tangentParameterQuadratic,tangentQuadratic,finiteDirection,CubicCoefficients.map,map_add,map_mul,
      map_sub,map_pow,hLin,heC,map_one,map_zero,eh,et,eu,er,ew,eB,eD] at hscale ⊢
    exact hscale
  · change e (tangentParameterCubic A) = B^3 * finiteEquation A h₀ 0 1 D r₀ w₀
    have hEq := map_finiteEquation e.toRingHom (Ap A) h 0 (b A) (d A) (r*b A) (w*b A)
    change e (tangentParameterCubic A) = finiteEquation ((Ap A).map e) (e h) (e 0) (e (b A))
      (e (d A)) (e (r*b A)) (e (w*b A)) at hEq
    rw [hEq,heA,eh,map_zero,eB,eD,map_mul,map_mul,er,ew,eB]
    have hh := finiteEquation_direction_scale A h₀ 1 D r₀ w₀ B
    rwa [mul_one,mul_comm B r₀,mul_comm B w₀] at hh

#print axioms tangentParameterCoordinates_onCubic

/-- A successful scalar third-point construction is evaluation at a
character of the localized parameter ring. -/
theorem exists_tangentParameterCharacter (h₀ t₀ r₀ w₀ : K)
    (hB : tangentCoefficientA6 A h₀ (tangentBaseF A h₀ t₀) t₀ ≠ 0)
    (hγ : finiteEquation A h₀ 0 1 (tangentDirectionF A h₀ (tangentBaseF A h₀ t₀) t₀ r₀) r₀ w₀ ≠ 0)
    (hs : tangentThirdDisplacement A h₀ (tangentBaseF A h₀ t₀) t₀
      (tangentDirectionF A h₀ (tangentBaseF A h₀ t₀) t₀ r₀) r₀ w₀ * w₀ ≠ 0) :
    let u := tangentBaseF A h₀ t₀
    let d₀ := tangentDirectionF A h₀ u t₀ r₀
    let s := tangentThirdDisplacement A h₀ u t₀ d₀ r₀ w₀
    ∃ χ : TangentParameterRing A →ₐ[K] K,
      ∀ i, χ (tangentParameterCoordinates A i) = (![h₀,s,u+s*d₀,t₀+s*r₀,s*w₀] : Fin 5 → K) i := by
  let u := tangentBaseF A h₀ t₀
  let B := tangentCoefficientA6 A h₀ u t₀
  let D := tangentDirectionF A h₀ u t₀ r₀
  let β := tangentQuadratic A h₀ u t₀ 1 D r₀ w₀
  let γ := finiteEquation A h₀ 0 1 D r₀ w₀
  let s := tangentThirdDisplacement A h₀ u t₀ D r₀ w₀
  let e : P (K := K) →ₐ[K] K := MvPolynomial.aeval ![h₀,t₀,r₀,w₀]
  obtain ⟨eu,eB,eD,eβ,eγ⟩ := tangentParameter_numerators_eval A h₀ t₀ r₀ w₀ hB
  change e (tangentParameterBase A) = u at eu
  change e (b A) = B at eB
  change e (d A) = B*D at eD
  change e (tangentParameterQuadratic A) = B^2 * β at eβ
  change e (tangentParameterCubic A) = B^3 * γ at eγ
  have eh : e h = h₀ := MvPolynomial.aeval_X _ _
  have et : e t = t₀ := MvPolynomial.aeval_X _ _
  have er : e r = r₀ := MvPolynomial.aeval_X _ _
  have ew : e w = w₀ := MvPolynomial.aeval_X _ _
  have hw : w₀ ≠ 0 := right_ne_zero_of_mul hs
  have hβ : β ≠ 0 := by
    intro h
    apply hs
    change -β/γ*w₀ = 0
    rw [h,neg_zero,zero_div,zero_mul]
  have heDen : IsUnit (e (tangentParameterDenominator A)) := by
    rw [isUnit_iff_ne_zero, tangentParameterDenominator,map_mul,map_mul,map_mul,eB,eγ,ew,eβ]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hB (mul_ne_zero (pow_ne_zero _ hB) hγ)) hw)
      (mul_ne_zero (pow_ne_zero _ hB) hβ)
  let χ : TangentParameterRing A →ₐ[K] K :=
    IsLocalization.Away.liftAlgHom (tangentParameterDenominator A) heDen
  have hχ (p : P (K := K)) : χ (j A p) = e p := by
    change (IsLocalization.Away.liftAlgHom (tangentParameterDenominator A) heDen) (j A p) = e p
    rw [IsLocalization.Away.liftAlgHom_apply,IsLocalization.Away.lift_eq]
    rfl
  have hi : χ (tangentParameterCubicInverse A) = (B^3*γ)⁻¹ := by
    have hh := congrArg χ (tangentParameterCubicInverse_mul A)
    rw [map_mul,hχ,eγ,map_one] at hh
    exact eq_inv_of_mul_eq_one_right hh
  have eStep : χ (tangentParameterStep A) = s/B := by
    simp only [tangentParameterStep,map_mul,map_neg,hχ,eβ,hi]
    change -(B^2*β)*(B^3*γ)⁻¹ = (-β/γ)/B
    field_simp [show B ≠ 0 from hB,show γ ≠ 0 from hγ]
    <;> ring
  refine ⟨χ,?_⟩
  intro i
  fin_cases i
  · change χ (j A h) = h₀
    rw [hχ,eh]
  · change χ (tangentParameterStep A*j A (b A)) = s
    rw [map_mul,eStep,hχ,eB,div_mul_cancel₀ _ hB]
  · change χ (j A (tangentParameterBase A) + tangentParameterStep A*j A (d A)) = u+s*D
    rw [map_add,map_mul,hχ,eu,eStep,hχ,eD,← mul_assoc,div_mul_cancel₀ _ hB]
  · change χ (j A t + tangentParameterStep A*j A (r*b A)) = t₀+s*r₀
    rw [map_add,map_mul,hχ,et,eStep,hχ,map_mul,er,eB,mul_comm r₀ B,← mul_assoc,div_mul_cancel₀ _ hB]
  · change χ (tangentParameterStep A*j A (w*b A)) = s*w₀
    rw [map_mul,eStep,hχ,map_mul,ew,eB,mul_comm w₀ B,← mul_assoc,div_mul_cancel₀ _ hB]

#print axioms exists_tangentParameterCharacter

end
end Mumford.CubicDivisorTransition
