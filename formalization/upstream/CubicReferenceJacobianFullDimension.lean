import MumfordUpstream.CubicReferenceJacobianFullSpan
import Mumford.CubicReferenceNewton

/-! Relative Taylor coefficients in `t` detect the three copies of the
corner algebra in the full analytic reference Jacobian algebra. -/

namespace MumfordUpstream.CubicAnalyticJets

open MvPolynomial

noncomputable section

private abbrev cornerQuotientMap := Ideal.Quotient.mkₐ ℂ cornerJacobianIdeal
private abbrev dT := derivativeGerm referenceT
private abbrev t := coordinate 5 referenceT

private def cornerValue : OriginGerm 5 →ₐ[ℂ] CornerJacobian := cornerQuotientMap.comp restrictReferenceCorner

@[simp] private theorem cornerValue_include (f : OriginGerm 3) : cornerValue (includeReferenceCorner f) = cornerQuotientMap f := by
  change cornerQuotientMap (restrictReferenceCorner (includeReferenceCorner f)) = _
  rw [restrictReferenceCorner_include]

@[simp] private theorem cornerValue_t : cornerValue t = 0 := by
  change cornerQuotientMap (restrictReferenceCorner (coordinate 5 referenceT)) = 0
  rw [restrictReferenceCorner_coordinate_T, map_zero]

@[simp] private theorem cornerValue_z : cornerValue (coordinate 5 referenceZ) = 0 := by
  change cornerQuotientMap (restrictReferenceCorner (coordinate 5 referenceZ)) = 0
  rw [restrictReferenceCorner_coordinate_Z, map_zero]

private theorem dT_mul (a b : OriginGerm 5) : dT (a * b) = a * dT b + b * dT a :=
  derivativeGerm_mul referenceT a b

private theorem dT_coordinate (i : Fin 5) : dT (coordinate 5 i) = if referenceT = i then 1 else 0 :=
  derivativeGerm_coordinate referenceT i

private theorem dT_include_polynomial (P : MvPolynomial (Fin 3) ℂ) :
    dT (includeReferenceCorner (polynomialGerm 3 P)) = 0 := derivativeGerm_T_include_polynomial P

private theorem dT_nat_mul (n : ℕ) (f : OriginGerm 5) : dT ((n : OriginGerm 5) * f) = n * dT f := by
  rw [dT_mul]
  have hz : dT (n : OriginGerm 5) = 0 := (analyticCoordinateDerivation referenceT).map_natCast n
  rw [hz, mul_zero, add_zero]

private theorem dT_two_mul (f : OriginGerm 5) : dT (2 * f) = 2 * dT f := by
  simpa only [Nat.cast_ofNat] using dT_nat_mul 2 f

private theorem dT_three_mul (f : OriginGerm 5) : dT (3 * f) = 3 * dT f := by
  simpa only [Nat.cast_ofNat] using dT_nat_mul 3 f

private theorem dT_four_mul (f : OriginGerm 5) : dT (4 * f) = 4 * dT f := by
  simpa only [Nat.cast_ofNat] using dT_nat_mul 4 f

private theorem dT_t_pow (n : ℕ) : dT (t ^ n) = n * t ^ (n-1) := by
  change analyticCoordinateDerivation referenceT (t ^ n) = _
  rw [Derivation.leibniz_pow]
  change n • t ^ (n - 1) • dT t = _
  have ht : dT t = 1 := (dT_coordinate referenceT).trans (ite_eq_left rfl)
  rw [ht, smul_eq_mul, mul_one, nsmul_eq_mul]

private theorem derivativeT_t_pow_mul (n : ℕ) (P : MvPolynomial (Fin 3) ℂ) :
    dT (t ^ n * includeReferenceCorner (polynomialGerm 3 P)) =
      (n : OriginGerm 5) * (t ^ (n-1) * includeReferenceCorner (polynomialGerm 3 P)) := by
  rw [dT_mul, dT_include_polynomial, mul_zero, zero_add, dT_t_pow]
  ring

private theorem dT_t_mul_corner (P : MvPolynomial (Fin 3) ℂ) :
    dT (t * includeReferenceCorner (polynomialGerm 3 P)) = includeReferenceCorner (polynomialGerm 3 P) := by
  simpa only [pow_one, Nat.cast_one, tsub_self, pow_zero, one_mul] using derivativeT_t_pow_mul 1 P

private def TLinear : OriginGerm 5 →ₗ[ℂ] OriginGerm 5 := (analyticCoordinateDerivation referenceT).toLinearMap

private theorem TLinear_apply (f : OriginGerm 5) : TLinear f = dT f := rfl

private theorem dT_zero : dT 0 = 0 := TLinear.map_zero

private def referenceTaylor (k : Fin 3) : OriginGerm 5 →ₗ[ℂ] CornerJacobian :=
  ![cornerValue.toLinearMap, cornerValue.toLinearMap.comp TLinear,
    cornerValue.toLinearMap.comp (TLinear.comp TLinear)] k

private theorem gradient_moments_zero (i : Fin 5) :
    cornerValue (fullReferenceGradient i) = 0 ∧
      cornerValue (dT (fullReferenceGradient i)) = 0 ∧
      cornerValue (dT (dT (fullReferenceGradient i))) = 0 := by
  refine Fin.lastCases ?_ (fun j => Fin.lastCases ?_ (fun k => ?_) j) i
  · rw [fullReferenceGradient_Z]
    have hd : dT (coordinate 5 referenceZ) = 0 := by
      rw [dT_coordinate, ite_eq_right (by decide : referenceT ≠ referenceZ)]
    simp [dT_two_mul, hd, dT_zero]
  · rw [fullReferenceGradient_T]
    have h₁ : dT (4 * t ^ 3) = 4 * (3 * t ^ 2) := by
      rw [dT_four_mul, dT_t_pow]
      rfl
    have h₂ : dT (4 * (3 * t ^ 2)) = 4 * (3 * (2 * t)) := by
      rw [dT_four_mul, dT_three_mul, dT_t_pow]
      simp
    simp [h₁, h₂]
  · rw [fullReferenceGradient_corner]
    have hq : cornerQuotientMap (derivativeGerm k (polynomialGerm 3 cornerPolynomial)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self k))
    have hd : dT (includeReferenceCorner (derivativeGerm k (polynomialGerm 3 cornerPolynomial))) = 0 := by
      rw [derivativeGerm_polynomial, dT_include_polynomial]
    simp [hq, hd, dT_zero]

private theorem referenceTaylor_mul_gradient (k : Fin 3) (b : OriginGerm 5) (i : Fin 5) :
    referenceTaylor k (b * fullReferenceGradient i) = 0 := by
  obtain ⟨h₀,h₁,h₂⟩ := gradient_moments_zero i
  fin_cases k
  · change cornerValue (b * fullReferenceGradient i) = 0
    rw [map_mul, h₀, mul_zero]
  · change cornerValue (dT (b * fullReferenceGradient i)) = 0
    simp [derivativeGerm_mul, h₀, h₁]
  · change cornerValue (dT (dT (b * fullReferenceGradient i))) = 0
    simp [derivativeGerm_mul, derivativeGerm_add, h₀, h₁, h₂]

private theorem referenceTaylor_mem_ideal (k : Fin 3) (f : OriginGerm 5) (hf : f ∈ fullReferenceJacobianIdeal) :
    referenceTaylor k f = 0 := by
  change f ∈ Ideal.span (Set.range fullReferenceGradient) at hf
  obtain ⟨b, hb⟩ := Ideal.mem_span_range_iff_exists_fun.mp hf
  rw [← hb, map_sum]
  exact Finset.sum_eq_zero (fun i _ => referenceTaylor_mul_gradient k (b i) i)

private def referenceTaylorScale (k : Fin 3) : ℂ := if k = 2 then 2 else 1

private theorem referenceTaylor_scale_ne_zero (k : Fin 3) : referenceTaylorScale k ≠ 0 := by
  fin_cases k <;> norm_num [referenceTaylorScale]

private theorem referenceTaylor_on_polynomial (k n : Fin 3) (P : MvPolynomial (Fin 3) ℂ) :
    referenceTaylor k (t ^ n.val * includeReferenceCorner (polynomialGerm 3 P)) =
      if k = n then referenceTaylorScale k • cornerPolynomialMap P else 0 := by
  have hp : cornerQuotientMap (polynomialGerm 3 P) = cornerPolynomialMap P := rfl
  fin_cases k <;> fin_cases n <;>
    norm_num [referenceTaylor, TLinear_apply, derivativeT_t_pow_mul, dT_two_mul, dT_t_mul_corner, dT_zero,
      dT_include_polynomial, hp, referenceTaylorScale, Algebra.smul_def, map_ofNat]

/-- The three Taylor components split the candidate relation into three
independent relations in the checked corner basis. -/
theorem fullReferenceGenerator_linearIndependent : LinearIndependent ℂ fullReferenceGenerator := by
  apply Fintype.linearIndependent_iff.mpr
  intro a h i
  choose P hP using fun i : CornerGeneratorIndex => cornerPolynomialMap_surjective (cornerGenerator i)
  let m (j : FullReferenceIndex) := t ^ j.1.val * includeReferenceCorner (polynomialGerm 3 (P j.2))
  have hm (j : FullReferenceIndex) : fullQuotientMap (m j) = fullReferenceGenerator j := by
    change fullQuotientMap (t ^ j.1.val * includeReferenceCorner (polynomialGerm 3 (P j.2))) = _
    rw [map_mul, map_pow, includeReferenceCorner_polynomial, ← includeReferenceJacobian_polynomial, hP]
    rfl
  have hid : (∑ j, a j • m j) ∈ fullReferenceJacobianIdeal := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change fullQuotientMap (∑ j, a j • m j) = 0
    simpa only [map_sum, map_smul, hm] using h
  have hv := referenceTaylor_mem_ideal i.1 _ hid
  simp only [map_sum, map_smul, m, referenceTaylor_on_polynomial, hP] at hv
  rw [Fintype.sum_prod_type, Finset.sum_eq_single i.1] at hv
  · simp only [ite_true, smul_smul] at hv
    have hz := Fintype.linearIndependent_iff.mp cornerGenerator_linearIndependent
      (fun j => a (i.1,j) * referenceTaylorScale i.1) hv i.2
    exact (mul_eq_zero.mp hz).resolve_right (referenceTaylor_scale_ne_zero i.1)
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

/-- The full analytic reference Jacobian algebra has dimension 33. -/
theorem fullReferenceJacobian_finrank : Module.finrank ℂ FullReferenceJacobian = 33 := by
  have b := Module.Basis.mk fullReferenceGenerator_linearIndependent (by rw [fullReferenceGenerator_span_eq_top])
  simpa only [Fintype.card_sum, Fintype.card_fin, Fintype.card_prod] using Module.finrank_eq_card_basis b

open Mumford.Cubic in
/-- The coordinate order for the reference polynomial in its analytic local ring. -/
def referenceNewtonCoordinates : NewtonVariable → Fin 5
  | .p => 0
  | .q => 1
  | .r => 2
  | .t => referenceT
  | .z => referenceZ

open Mumford.Cubic in
/-- The Jacobian algebra and the Newton calculation use the same reference equation. -/
theorem fullReferencePolynomial_eq_newton :
    rename referenceNewtonCoordinates (referenceNewtonPolynomial ℂ) = fullReferencePolynomial := by
  classical
  have hs (g : NewtonAxis → MvPolynomial NewtonVariable ℂ) :
      ∑ a, g a = g .p + g .q + g .r := by
    have h : (Finset.univ : Finset NewtonAxis) = {.p,.q,.r} := by ext i; cases i <;> simp
    rw [h]
    simp [add_assoc]
  simp [referenceNewtonPolynomial, fullReferencePolynomial, cornerPolynomial, normalizedLocalPolynomial,
    cubicFaceMonomial, hs, axisQuartic, Polynomial.coeff_X_pow, NewtonAxis.coordinate, referenceNewtonCoordinates,
    show referenceCornerIndex 0 = 0 from rfl, show referenceCornerIndex 1 = 1 from rfl,
    show referenceCornerIndex 2 = 2 from rfl]
  ring

#print axioms fullReferenceGenerator_linearIndependent
#print axioms fullReferenceJacobian_finrank
#print axioms fullReferencePolynomial_eq_newton

end

end MumfordUpstream.CubicAnalyticJets
