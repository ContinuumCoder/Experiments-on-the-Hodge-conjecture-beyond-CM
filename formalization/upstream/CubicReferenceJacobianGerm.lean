import MumfordUpstream.CubicMeromorphicGerms

/-! Relations in the analytic Jacobian algebra of the three-variable
corner in the reference Newton polynomial. -/

namespace MumfordUpstream.CubicAnalyticJets

open MvPolynomial
open OAI.AlgebraicGeometry.ComplexGroups.HolomorphicAlgebraicity.HolomorphicGerms.Constructions.Germs

noncomputable section

/-- The three-variable corner of the reference polynomial. -/
def cornerPolynomial : MvPolynomial (Fin 3) ℂ := X 0 * X 1 * X 2 + X 0 ^ 4 + X 1 ^ 4 + X 2 ^ 4

def cornerJacobianIdeal : Ideal (OriginGerm 3) :=
  Ideal.span (Set.range (fun i : Fin 3 => derivativeGerm i (polynomialGerm 3 cornerPolynomial)))

abbrev CornerJacobian := OriginGerm 3 ⧸ cornerJacobianIdeal

def cornerCoordinate (i : Fin 3) : CornerJacobian := Ideal.Quotient.mk cornerJacobianIdeal (coordinate 3 i)

def cornerTriple : CornerJacobian := cornerCoordinate 0 * cornerCoordinate 1 * cornerCoordinate 2

private theorem derivative_coordinate_fourth (i j : Fin 3) :
    derivativeGerm i (coordinate 3 j ^ 4) = if i = j then 4 * coordinate 3 j ^ 3 else 0 := by
  change analyticCoordinateDerivation i (coordinate 3 j ^ 4) = _
  rw [Derivation.leibniz_pow]
  change (4 : ℕ) • (coordinate 3 j ^ 3 * derivativeGerm i (coordinate 3 j)) = _
  by_cases h : i = j <;> simp [derivativeGerm_coordinate, h, nsmul_eq_mul, mul_comm]

private theorem gradient_eq (i : Fin 3) : Ideal.Quotient.mk cornerJacobianIdeal
    (derivativeGerm i (polynomialGerm 3 cornerPolynomial)) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self i))

theorem cornerJacobian_gradient :
    cornerCoordinate 1 * cornerCoordinate 2 + 4 * cornerCoordinate 0 ^ 3 = 0 ∧
    cornerCoordinate 0 * cornerCoordinate 2 + 4 * cornerCoordinate 1 ^ 3 = 0 ∧
    cornerCoordinate 0 * cornerCoordinate 1 + 4 * cornerCoordinate 2 ^ 3 = 0 := by
  have hg (i : Fin 3) : derivativeGerm i (polynomialGerm 3 cornerPolynomial) =
      derivativeGerm i (coordinate 3 0 * coordinate 3 1 * coordinate 3 2 +
        coordinate 3 0 ^ 4 + coordinate 3 1 ^ 4 + coordinate 3 2 ^ 4) := by
    simp only [cornerPolynomial, map_add, map_mul, map_pow, polynomialGerm, aeval_X]
  constructor
  · have h := gradient_eq 0
    rw [hg] at h
    simp [derivative_coordinate_fourth, derivativeGerm_coordinate, derivativeGerm_add, derivativeGerm_mul,
      map_ofNat] at h
    unfold cornerCoordinate
    linear_combination h
  · constructor
    · have h := gradient_eq 1
      rw [hg] at h
      simp [derivative_coordinate_fourth, derivativeGerm_coordinate, derivativeGerm_add, derivativeGerm_mul,
        map_ofNat] at h
      unfold cornerCoordinate
      linear_combination h
    · have h := gradient_eq 2
      rw [hg] at h
      simp [derivative_coordinate_fourth, derivativeGerm_coordinate, derivativeGerm_add, derivativeGerm_mul,
        map_ofNat] at h
      unfold cornerCoordinate
      linear_combination h

private theorem cancel_unit_factor {S : Type*} [CommRing S] {a b : S}
    (h : a * b = 0) (hu : IsUnit b) : a = 0 := by
  obtain ⟨c, hc⟩ := isUnit_iff_exists_inv.mp hu
  calc
    a = a * (b * c) := by simp [hc]
    _ = (a * b) * c := by ring
    _ = 0 := by rw [h, zero_mul]

theorem cornerTriple_sq : cornerTriple ^ 2 = 0 := by
  obtain ⟨hₚ, hq, hr⟩ := cornerJacobian_gradient
  let p := cornerCoordinate 0
  let q := cornerCoordinate 1
  let r := cornerCoordinate 2
  have ep : q * r = -4 * p ^ 3 := by linear_combination hₚ
  have eq : p * r = -4 * q ^ 3 := by linear_combination hq
  have er : p * q = -4 * r ^ 3 := by linear_combination hr
  have hprod : (q * r) * (p * r) * (p * q) = (-4 * p ^ 3) * (-4 * q ^ 3) * (-4 * r ^ 3) := by rw [ep, eq, er]
  have hzero : cornerTriple ^ 2 * (1 + 64 * cornerTriple) = 0 := by
    change (p * q * r) ^ 2 * (1 + 64 * (p * q * r)) = 0
    linear_combination hprod
  have hunit : IsUnit (1 + 64 * coordinate 3 0 * coordinate 3 1 * coordinate 3 2 : OriginGerm 3) := by
    apply (isUnit_iff_value_ne_zero 0 _).mpr
    simp
  apply cancel_unit_factor hzero
  have hu := hunit.map (Ideal.Quotient.mk cornerJacobianIdeal)
  simpa [cornerTriple, cornerCoordinate, mul_assoc, map_ofNat] using hu

private theorem corner_power_eight {S : Type*} [CommRing S] {p q r : S}
    (h : q * r + 4 * p ^ 3 = 0) (hd : (p * q * r) ^ 2 = 0) (u : IsUnit (16 : S)) : p ^ 8 = 0 := by
  have he : p * q * r = -4 * p ^ 4 := by linear_combination p * h
  rw [he] at hd
  apply cancel_unit_factor (b := (16 : S)) _ u
  linear_combination hd

theorem cornerCoordinate_eighth_power (i : Fin 3) : cornerCoordinate i ^ 8 = 0 := by
  obtain ⟨hₚ, hq, hr⟩ := cornerJacobian_gradient
  have hu : IsUnit (16 : OriginGerm 3) := by
    apply (isUnit_iff_value_ne_zero 0 _).mpr
    rw [map_ofNat]
    norm_num
  have hU : IsUnit (16 : CornerJacobian) := by
    simpa only [map_ofNat] using hu.map (Ideal.Quotient.mk cornerJacobianIdeal)
  have hd := cornerTriple_sq
  fin_cases i
  · exact corner_power_eight hₚ hd hU
  · apply corner_power_eight hq _ hU
    convert hd using 1
    unfold cornerTriple
    ring
  · apply corner_power_eight hr _ hU
    convert hd using 1
    unfold cornerTriple
    ring

private theorem corner_mixed_zero {S : Type*} [CommRing S] {p q r : S}
    (hp : q * r + 4 * p ^ 3 = 0) (hq : p * r + 4 * q ^ 3 = 0) (hr : p * q + 4 * r ^ 3 = 0)
    (he : p ^ 8 = 0) : p ^ 2 * q = 0 := by
  have h : p ^ 2 * q = (256 * p ^ 4) * (p ^ 2 * q) := by
    linear_combination p * hr - (4 * r ^ 2) * hq + (16 * q * (q * r - 4 * p ^ 3)) * hp
  calc
    p ^ 2 * q = (256 * p ^ 4) * (p ^ 2 * q) := h
    _ = (256 * p ^ 4) * ((256 * p ^ 4) * (p ^ 2 * q)) := congrArg ((256 * p ^ 4) * ·) h
    _ = 256 ^ 2 * p ^ 8 * (p ^ 2 * q) := by ring
    _ = 0 := by rw [he, mul_zero, zero_mul]

private theorem swap_gradient_term {S : Type*} [CommRing S] {a b c : S}
    (h : a * b + c = 0) : b * a + c = 0 := by
  rw [mul_comm b a]
  exact h

/-- All mixed monomials containing a square of a corner coordinate vanish
in the actual local Jacobian ring. -/
theorem cornerCoordinate_square_mul_of_ne (i j : Fin 3) (hij : i ≠ j) :
    cornerCoordinate i ^ 2 * cornerCoordinate j = 0 := by
  obtain ⟨hp, hq, hr⟩ := cornerJacobian_gradient
  have h0 := cornerCoordinate_eighth_power 0
  have h1 := cornerCoordinate_eighth_power 1
  have h2 := cornerCoordinate_eighth_power 2
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · exact corner_mixed_zero hp hq hr h0
  · exact corner_mixed_zero (swap_gradient_term hp) hr hq h0
  · exact corner_mixed_zero hq hp (swap_gradient_term hr) h1
  · exact (hij rfl).elim
  · exact corner_mixed_zero (swap_gradient_term hq) (swap_gradient_term hr) hp h1
  · exact corner_mixed_zero hr (swap_gradient_term hp) (swap_gradient_term hq) h2
  · exact corner_mixed_zero (swap_gradient_term hr) (swap_gradient_term hq)
      (swap_gradient_term hp) h2
  · exact (hij rfl).elim

private theorem corner_power_five {S : Type*} [CommRing S] {p q r : S}
    (h : q * r + 4 * p ^ 3 = 0) (hm : p ^ 2 * q = 0) (u : IsUnit (4 : S)) : p ^ 5 = 0 := by
  apply cancel_unit_factor (b := (4 : S)) _ u
  linear_combination (p ^ 2) * h - r * hm

theorem cornerCoordinate_fifth_power (i : Fin 3) : cornerCoordinate i ^ 5 = 0 := by
  obtain ⟨hp, hq, hr⟩ := cornerJacobian_gradient
  have hu : IsUnit (4 : OriginGerm 3) := by
    apply (isUnit_iff_value_ne_zero 0 _).mpr
    rw [map_ofNat]
    norm_num
  have hU : IsUnit (4 : CornerJacobian) := by
    simpa only [map_ofNat] using hu.map (Ideal.Quotient.mk cornerJacobianIdeal)
  fin_cases i
  · exact corner_power_five hp (cornerCoordinate_square_mul_of_ne 0 1 (by decide)) hU
  · exact corner_power_five hq (cornerCoordinate_square_mul_of_ne 1 0 (by decide)) hU
  · exact corner_power_five hr (cornerCoordinate_square_mul_of_ne 2 0 (by decide)) hU

#print axioms cornerJacobian_gradient
#print axioms cornerTriple_sq
#print axioms cornerCoordinate_eighth_power
#print axioms cornerCoordinate_square_mul_of_ne
#print axioms cornerCoordinate_fifth_power

end

end MumfordUpstream.CubicAnalyticJets
