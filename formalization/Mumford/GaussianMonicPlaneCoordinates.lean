import Mumford.GaussianFixedParameterEisenstein

/-! Coordinates on a plane in the pencil through two branch
hyperplanes in the monic cubic chart. -/

namespace Mumford.DoubleSolid

open MvPolynomial

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

private abbrev A := MvPolynomial (Fin 3) ℂ
abbrev MonicPlaneCoordinates := MvPolynomial (Fin 2) ℂ

def monicPlaneEquation (l r t : ℂ) : A :=
  monicIncidencePolynomial r - C t * monicIncidencePolynomial l

private def planeLinearCoefficient (l r t : ℂ) : MonicPlaneCoordinates :=
  C (r-l)⁻¹ * (C (t-1) * X 1 - C (r^3-l^3) + C (r^2-l^2) * X 0)

def monicPlaneRestriction (l r t : ℂ) : A →ₐ[ℂ] MonicPlaneCoordinates :=
  aeval ![X 0, planeLinearCoefficient l r t, C (l^3) - C (l^2) * X 0 +
    C l * planeLinearCoefficient l r t - X 1]

private theorem monicIncidence_difference (l r : ℂ) :
    monicIncidencePolynomial r - monicIncidencePolynomial l =
      C (r^3-l^3) - C (r^2-l^2) * X 0 + C (r-l) * X 1 := by
  simp only [monicIncidencePolynomial, map_sub]
  ring

theorem monicPlaneRestriction_left (l r t : ℂ) :
    monicPlaneRestriction l r t (monicIncidencePolynomial l) = X 1 := by
  simp only [monicPlaneRestriction, monicIncidencePolynomial, map_sub, map_add, map_mul, aeval_C,
    aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, MvPolynomial.algebraMap_eq]
  ring

private theorem planeLinearCoefficient_mul (l r t : ℂ) (h : r ≠ l) :
    C (r-l) * planeLinearCoefficient l r t =
      C (t-1) * X 1 - C (r^3-l^3) + C (r^2-l^2) * X 0 := by
  rw [planeLinearCoefficient, ← mul_assoc, ← C_mul, mul_inv_cancel₀ (sub_ne_zero.mpr h), C_1, one_mul]

theorem monicPlaneRestriction_right (l r t : ℂ) (h : r ≠ l) :
    monicPlaneRestriction l r t (monicIncidencePolynomial r) = C t * X 1 := by
  have hd := congrArg (monicPlaneRestriction l r t) (monicIncidence_difference l r)
  rw [map_sub, monicPlaneRestriction_left] at hd
  have hr : monicPlaneRestriction l r t (monicIncidencePolynomial r) - X 1 =
      C (r^3-l^3) - C (r^2-l^2) * X 0 + C (r-l) * planeLinearCoefficient l r t := by
    simpa only [monicPlaneRestriction, map_sub, map_add, map_mul, aeval_C, aeval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, MvPolynomial.algebraMap_eq] using hd
  rw [planeLinearCoefficient_mul _ _ _ h] at hr
  simp only [map_sub, C_1] at hr
  linear_combination hr

theorem monicPlaneRestriction_equation (l r t : ℂ) (h : r ≠ l) :
    monicPlaneRestriction l r t (monicPlaneEquation l r t) = 0 := by
  simp only [monicPlaneEquation, map_sub, map_mul, monicPlaneRestriction_left,
    monicPlaneRestriction_right _ _ _ h]
  rw [show monicPlaneRestriction l r t (C t) = C t from (monicPlaneRestriction l r t).commutes t, sub_self]

private abbrev planeIdeal (l r t : ℂ) : Ideal A := Ideal.span {monicPlaneEquation l r t}

private abbrev planeQuotient (l r t : ℂ) := A ⧸ planeIdeal l r t

private abbrev planeQuotientMap (l r t : ℂ) : A →ₐ[ℂ] planeQuotient l r t :=
  Ideal.Quotient.mkₐ ℂ (planeIdeal l r t)

private def planeRestrictionDown (l r t : ℂ) (h : r ≠ l) :
    planeQuotient l r t →ₐ[ℂ] MonicPlaneCoordinates :=
  Ideal.Quotient.liftₐ _ (monicPlaneRestriction l r t) (by
    change planeIdeal l r t ≤ RingHom.ker (monicPlaneRestriction l r t).toRingHom
    rw [Ideal.span_singleton_le_iff_mem]
    exact monicPlaneRestriction_equation l r t h)

private def planeRestrictionUp (l r t : ℂ) : MonicPlaneCoordinates →ₐ[ℂ] planeQuotient l r t :=
  aeval ![planeQuotientMap l r t (X 0), planeQuotientMap l r t (monicIncidencePolynomial l)]

private theorem planeQuotientMap_equation (l r t : ℂ) :
    planeQuotientMap l r t (monicIncidencePolynomial r) =
      planeQuotientMap l r t (C t) * planeQuotientMap l r t (monicIncidencePolynomial l) := by
  have hz : planeQuotientMap l r t (monicPlaneEquation l r t) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  simpa only [monicPlaneEquation, map_sub, map_mul, sub_eq_zero] using hz

private theorem planeRestrictionUp_linearCoefficient (l r t : ℂ) (h : r ≠ l) :
    planeRestrictionUp l r t (planeLinearCoefficient l r t) = planeQuotientMap l r t (X 1) := by
  let π := planeQuotientMap l r t
  have hd := congrArg π (monicIncidence_difference l r)
  have hQR : π (monicIncidencePolynomial r) = π (C t) * π (monicIncidencePolynomial l) :=
    planeQuotientMap_equation l r t
  simp only [map_sub, map_add, map_mul, hQR] at hd
  have he : π (C (t-1)) * π (monicIncidencePolynomial l) -
      π (C (r^3-l^3)) + π (C (r^2-l^2)) * π (X 0) = π (C (r-l)) * π (X 1) := by
    simp only [map_sub, map_one]
    linear_combination hd
  have hi : π (C (r-l)⁻¹) * π (C (r-l)) = 1 := by
    rw [← map_mul, ← C_mul, inv_mul_cancel₀ (sub_ne_zero.mpr h), C_1, map_one]
  let g := planeRestrictionUp l r t
  have hC (z : ℂ) : g (C z) = π (C z) := (g.commutes z).trans (π.commutes z).symm
  have hVar₀ : g (X 0) = π (X 0) := aeval_X _ _
  have hVar₁ : g (X 1) = π (monicIncidencePolynomial l) := aeval_X _ _
  change g (C (r-l)⁻¹ * (C (t-1) * X 1 - C (r^3-l^3) + C (r^2-l^2) * X 0)) = π (X 1)
  simp only [map_mul g, map_add g, map_sub g, hC, hVar₁, hVar₀]
  rw [he, ← mul_assoc, hi, one_mul]

/-- Substitution by the two displayed affine coordinates identifies the
quotient by the equation of the plane with a polynomial ring. -/
def monicPlaneCoordinateEquiv (l r t : ℂ) (h : r ≠ l) :
    planeQuotient l r t ≃ₐ[ℂ] MonicPlaneCoordinates := by
  let π := planeQuotientMap l r t
  let f := planeRestrictionDown l r t h
  let g := planeRestrictionUp l r t
  refine AlgEquiv.ofAlgHom f g ?_ ?_
  · apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · change f (g (X 0)) = X 0
      rw [show g (X 0) = π (X 0) from aeval_X _ _]
      exact aeval_X _ _
    · change f (g (X 1)) = X 1
      rw [show g (X 1) = π (monicIncidencePolynomial l) from aeval_X _ _]
      exact monicPlaneRestriction_left l r t
  · have hcomp : (g.comp f).comp π = π := by
      apply MvPolynomial.algHom_ext
      intro i
      change g (monicPlaneRestriction l r t (X i)) = π (X i)
      rw [monicPlaneRestriction, aeval_X]
      fin_cases i
      · exact aeval_X _ _
      · exact planeRestrictionUp_linearCoefficient l r t h
      · change g (C (l^3) - C (l^2) * X 0 + C l * planeLinearCoefficient l r t - X 1) =
          π (X 2)
        simp only [map_add, map_sub, map_mul]
        rw [planeRestrictionUp_linearCoefficient l r t h]
        have hC (z : ℂ) : g (C z) = π (C z) := (g.commutes z).trans (π.commutes z).symm
        rw [hC, hC, hC, show g (X 0) = π (X 0) from aeval_X _ _,
          show g (X 1) = π (monicIncidencePolynomial l) from aeval_X _ _]
        simp only [monicIncidencePolynomial, map_sub, map_add, map_mul]
        ring
    apply AlgHom.ext
    intro u
    obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective u
    exact DFunLike.congr_fun hcomp v

#print axioms monicPlaneCoordinateEquiv

theorem monicPlaneCoordinateEquiv_quotientMap (l r t : ℂ) (h : r ≠ l) (v : A) :
    monicPlaneCoordinateEquiv l r t h (planeQuotientMap l r t v) =
      monicPlaneRestriction l r t v := rfl

/-- On the branch line, the monic cubic has the two fixed roots and a
third root given by the indicated affine coordinate. -/
theorem monicPlaneRestriction_on_branchLine
    (l r t z y : ℂ) (h : r ≠ l) :
    eval (![l+r+y,0] : Fin 2 → ℂ) (monicPlaneRestriction l r t (monicIncidencePolynomial z)) =
      (z-l) * (z-r) * (z-y) := by
  let v : Fin 2 → ℂ := ![l+r+y,0]
  have hCoef : eval v (planeLinearCoefficient l r t) = l*r + (l+r)*y := by
    simp only [v, planeLinearCoefficient, map_sub, map_add, map_mul, eval_C, eval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_sub]
    field_simp [sub_ne_zero.mpr h]
    ring
  change eval v (monicPlaneRestriction l r t (monicIncidencePolynomial z)) = _
  simp only [monicPlaneRestriction, monicIncidencePolynomial, map_sub, map_add, map_mul, aeval_C,
    aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, MvPolynomial.algebraMap_eq, eval_C, eval_X, hCoef, v]
  ring

#print axioms monicPlaneRestriction_on_branchLine

private theorem planeLinearCoefficient_split (l r t : ℂ) (h : r ≠ l) :
    planeLinearCoefficient l r t =
      C (l*r) + C (l+r)*(X 0 - C (l+r)) + C ((t-1)/(r-l))*X 1 := by
  have h₂ : (r-l)⁻¹*(r^2-l^2) = l+r := by
    field_simp [sub_ne_zero.mpr h]
    ring
  have h₃ : (r-l)⁻¹*(r^3-l^3) = r^2+r*l+l^2 := by
    field_simp [sub_ne_zero.mpr h]
    ring
  have h₁ : (r-l)⁻¹*(t-1) = (t-1)/(r-l) := by rw [div_eq_mul_inv, mul_comm]
  simp only [planeLinearCoefficient, mul_add, mul_sub, ← mul_assoc, ← C_mul, h₁, h₂, h₃]
  simp only [map_add, map_mul, map_pow]
  ring

/-- In coordinates with the first branch line coordinate set to `x`,
the other branch forms are affine-linear in the same two coordinates. -/
theorem monicPlaneRestriction_affine_branchForm (l r t z : ℂ) (h : r ≠ l) :
    monicPlaneRestriction l r t (monicIncidencePolynomial z) =
      C ((z-l)*(z-r)) * (C (z+l+r) - X 0) +
        C (1 + (z-l)*((t-1)/(r-l))) * X 1 := by
  have hd := congrArg (monicPlaneRestriction l r t) (monicIncidence_difference l z)
  rw [map_sub, monicPlaneRestriction_left] at hd
  have he : monicPlaneRestriction l r t (monicIncidencePolynomial z) - X 1 =
      C (z^3-l^3) - C (z^2-l^2) * X 0 + C (z-l) * planeLinearCoefficient l r t := by
    simpa only [monicPlaneRestriction, map_sub, map_add, map_mul, aeval_C, aeval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, MvPolynomial.algebraMap_eq] using hd
  rw [planeLinearCoefficient_split _ _ _ h] at he
  simp only [map_mul, map_sub, map_add, map_pow, map_one] at he ⊢
  linear_combination he

#print axioms monicPlaneRestriction_affine_branchForm

end
end Mumford.DoubleSolid
