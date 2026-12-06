import MumfordUpstream.CubicReferenceJacobianFullDimension
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! # The Hessian of the analytic reference singularity -/

namespace MumfordUpstream.CubicAnalyticJets

open MvPolynomial

noncomputable section

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

private abbrev p := coordinate 5 (referenceCornerIndex 0)
private abbrev q := coordinate 5 (referenceCornerIndex 1)
private abbrev r := coordinate 5 (referenceCornerIndex 2)
private abbrev t := coordinate 5 referenceT
private abbrev z := coordinate 5 referenceZ

/-- The Hessian formed by differentiating the actual analytic reference germ. -/
def fullReferenceHessian : Matrix (Fin 5) (Fin 5) (OriginGerm 5) :=
  fun i j => derivativeGerm i (fullReferenceGradient j)

private theorem fullReferenceGerm_eq : polynomialGerm 5 fullReferencePolynomial =
    p * q * r + p ^ 4 + q ^ 4 + r ^ 4 + t ^ 4 + z ^ 2 := by
  simp only [fullReferencePolynomial, cornerPolynomial, map_add, map_pow, map_mul,
    rename_X, polynomialGerm, aeval_X]

private theorem derivativeGerm_coordinate_pow (i j : Fin 5) (n : ℕ) :
    derivativeGerm i (coordinate 5 j ^ n) =
      if i = j then (n : OriginGerm 5) * coordinate 5 j ^ (n - 1) else 0 := by
  change analyticCoordinateDerivation i (coordinate 5 j ^ n) = _
  rw [Derivation.leibniz_pow]
  change n • (coordinate 5 j ^ (n - 1) * derivativeGerm i (coordinate 5 j)) = _
  by_cases h : i = j <;> simp [derivativeGerm_coordinate, h, nsmul_eq_mul]

private theorem derivativeGerm_natCast (i : Fin 5) (n : ℕ) : derivativeGerm i (n : OriginGerm 5) = 0 := by
  simpa only [map_natCast] using derivativeGerm_const i (n : ℂ)

private theorem derivativeGerm_two (i : Fin 5) : derivativeGerm i (2 : OriginGerm 5) = 0 :=
  derivativeGerm_natCast i 2

private theorem derivativeGerm_four (i : Fin 5) : derivativeGerm i (4 : OriginGerm 5) = 0 :=
  derivativeGerm_natCast i 4

private def referenceCornerHessian : Matrix (Fin 3) (Fin 3) (OriginGerm 5) :=
  !![12 * p ^ 2, r, q; r, 12 * q ^ 2, p; q, p, 12 * r ^ 2]

private def referenceAxisHessian : Matrix (Fin 2) (Fin 2) (OriginGerm 5) :=
  !![12 * t ^ 2, 0; 0, 2]

private theorem fullReferenceHessian_blocks :
    fullReferenceHessian = Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks referenceCornerHessian 0 0 referenceAxisHessian) := by
  have h : Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks referenceCornerHessian 0 0 referenceAxisHessian) =
        !![12 * p ^ 2, r, q, 0, 0;
            r, 12 * q ^ 2, p, 0, 0;
            q, p, 12 * r ^ 2, 0, 0;
            0, 0, 0, 12 * t ^ 2, 0;
            0, 0, 0, 0, 2] := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [h]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [fullReferenceHessian, fullReferenceGradient, fullReferenceGerm_eq,
      derivativeGerm_add, derivativeGerm_mul, derivativeGerm_coordinate_pow,
      derivativeGerm_coordinate, derivativeGerm_natCast, derivativeGerm_two, derivativeGerm_four,
      p, q, r, t, z, referenceCornerIndex, referenceT, referenceZ] <;> ring

/-- The determinant as a holomorphic germ before taking the Jacobian quotient. -/
theorem fullReferenceHessian_det :
    fullReferenceHessian.det =
      (1728 * (p * q * r) ^ 2 + 2 * (p * q * r) - 12 * (p ^ 4 + q ^ 4 + r ^ 4)) * (24 * t ^ 2) := by
  rw [fullReferenceHessian_blocks, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁,
    referenceCornerHessian, referenceAxisHessian, Matrix.det_fin_three, Matrix.det_fin_two]
  simp
  ring

private theorem corner_power_four_relation (i : Fin 3) :
    4 * cornerCoordinate i ^ 4 + cornerTriple = 0 := by
  obtain ⟨hp, hq, hr⟩ := cornerJacobian_gradient
  fin_cases i
  · unfold cornerTriple
    change 4 * cornerCoordinate 0 ^ 4 + _ = 0
    linear_combination cornerCoordinate 0 * hp
  · unfold cornerTriple
    change 4 * cornerCoordinate 1 ^ 4 + _ = 0
    linear_combination cornerCoordinate 1 * hq
  · unfold cornerTriple
    change 4 * cornerCoordinate 2 ^ 4 + _ = 0
    linear_combination cornerCoordinate 2 * hr

private theorem full_power_four_relation (i : Fin 3) :
    4 * fullQuotientMap (coordinate 5 (referenceCornerIndex i)) ^ 4 +
      includeReferenceJacobian cornerTriple = 0 := by
  simpa only [map_add, map_mul, map_ofNat, map_pow, map_zero, includeReferenceJacobian_coordinate] using
    congrArg includeReferenceJacobian (corner_power_four_relation i)

private theorem full_corner_triple :
    fullQuotientMap p * fullQuotientMap q * fullQuotientMap r = includeReferenceJacobian cornerTriple := by
  simp only [cornerTriple, map_mul, includeReferenceJacobian_coordinate]

/-- In the analytic Jacobian algebra the Hessian has exactly the indicated
nonzero coefficient of the top corner monomial times `t²`. -/
theorem fullReferenceHessian_quotient :
    fullQuotientMap fullReferenceHessian.det =
      264 * (referenceParameterClass ^ 2 * includeReferenceJacobian cornerTriple) := by
  have hsq : (includeReferenceJacobian cornerTriple) ^ 2 = 0 := by
    rw [← map_pow, cornerTriple_sq, map_zero]
  rw [fullReferenceHessian_det]
  simp only [map_mul, map_pow, map_add, map_sub, map_ofNat, full_corner_triple, hsq, mul_zero,
    zero_add, referenceParameterClass]
  linear_combination (-72 * (fullQuotientMap t) ^ 2) *
    (full_power_four_relation 0 + full_power_four_relation 1 + full_power_four_relation 2)

/-- The Hessian cuts out a nonzero line in the analytic Jacobian algebra. -/
theorem fullReferenceHessian_quotient_ne_zero :
    fullQuotientMap fullReferenceHessian.det ≠ 0 := by
  rw [fullReferenceHessian_quotient]
  have h : fullReferenceGenerator (2, Sum.inl 1) ≠ 0 :=
    fullReferenceGenerator_linearIndependent.ne_zero _
  change referenceParameterClass ^ 2 * includeReferenceJacobian cornerTriple ≠ 0 at h
  have hu : IsUnit (264 : FullReferenceJacobian) := by
    simpa only [map_ofNat] using
      (isUnit_iff_ne_zero.mpr (by norm_num : (264 : ℂ) ≠ 0)).map (algebraMap ℂ FullReferenceJacobian)
  intro hz
  apply h
  obtain ⟨a, ha⟩ := isUnit_iff_exists_inv.mp hu
  linear_combination a * hz - (referenceParameterClass ^ 2 * includeReferenceJacobian cornerTriple) * ha

/-- The Hessian class is annihilated by the five local coordinates. -/
theorem fullReferenceHessian_quotient_mul_coordinate (i : Fin 5) :
    fullQuotientMap (coordinate 5 i) * fullQuotientMap fullReferenceHessian.det = 0 := by
  rw [fullReferenceHessian_quotient]
  refine Fin.lastCases ?_ (fun j => Fin.lastCases ?_ (fun k => ?_) j) i
  · rw [fullReferenceQuotient_Z_zero, zero_mul]
  · change referenceParameterClass * (264 * (referenceParameterClass ^ 2 *
      includeReferenceJacobian cornerTriple)) = 0
    have ht : referenceParameterClass ^ 3 = 0 := fullReferenceQuotient_T_cube
    linear_combination (264 * includeReferenceJacobian cornerTriple) * ht
  · change fullQuotientMap (coordinate 5 (referenceCornerIndex k)) *
      (264 * (referenceParameterClass ^ 2 * includeReferenceJacobian cornerTriple)) = 0
    have h := congrArg includeReferenceJacobian (coordinate_mul_triple_zero k)
    simp only [map_mul, map_zero, includeReferenceJacobian_coordinate] at h
    linear_combination (264 * referenceParameterClass ^ 2) * h

/-- The class of the reference equation in its analytic Jacobian algebra. -/
def fullReferenceEquationClass : FullReferenceJacobian :=
  fullQuotientMap (polynomialGerm 5 fullReferencePolynomial)

theorem fullReferenceEquationClass_mul_four :
    4 * fullReferenceEquationClass = includeReferenceJacobian cornerTriple := by
  have ht : fullQuotientMap t ^ 4 = 0 := pow_eq_zero_of_le (by decide : 3 ≤ 4) fullReferenceQuotient_T_cube
  have hz : fullQuotientMap z ^ 2 = 0 := by rw [fullReferenceQuotient_Z_zero, zero_pow (by decide : 2 ≠ 0)]
  rw [fullReferenceEquationClass, fullReferenceGerm_eq]
  simp only [map_add, map_mul, map_pow, full_corner_triple, ht, hz, add_zero]
  linear_combination full_power_four_relation 0 + full_power_four_relation 1 + full_power_four_relation 2

private def tripleGenerators (j : Fin 3) : FullReferenceJacobian :=
  referenceParameterClass ^ j.val * includeReferenceJacobian cornerTriple

private theorem tripleGenerators_independent : LinearIndependent ℂ tripleGenerators := by
  change LinearIndependent ℂ (fullReferenceGenerator ∘ fun j : Fin 3 => (j, Sum.inl 1))
  exact fullReferenceGenerator_linearIndependent.comp _ (fun _ _ h => congrArg Prod.fst h)

private theorem triple_mul_cornerGenerator (s : CornerGeneratorIndex) :
    cornerTriple * cornerGenerator s = if s = Sum.inl 0 then cornerTriple else 0 := by
  cases s with
  | inl i =>
    fin_cases i
    · simp [cornerGenerator]
    · simpa [cornerGenerator, pow_two] using cornerTriple_sq
  | inr ij =>
    obtain ⟨i, j⟩ := ij
    simp only [cornerGenerator, reduceCtorEq, ite_false, pow_succ]
    calc
      _ = (cornerCoordinate i * cornerTriple) * cornerCoordinate i ^ j.val := by ring
      _ = 0 := by rw [coordinate_mul_triple_zero, zero_mul]

private def tripleMultiply : FullReferenceJacobian →ₗ[ℂ] FullReferenceJacobian where
  toFun a := a * includeReferenceJacobian cornerTriple
  map_add' a b := add_mul a b _
  map_smul' a b := by rw [RingHom.id_apply, Algebra.smul_mul_assoc]

private theorem tripleMultiply_generator (j : Fin 3) (s : CornerGeneratorIndex) :
    tripleMultiply (fullReferenceGenerator (j, s)) = if s = Sum.inl 0 then tripleGenerators j else 0 := by
  change (referenceParameterClass ^ j.val * includeReferenceJacobian (cornerGenerator s)) *
      includeReferenceJacobian cornerTriple = _
  rw [mul_assoc, ← map_mul, mul_comm (cornerGenerator s), triple_mul_cornerGenerator]
  split <;> simp [tripleGenerators]

private theorem triplePrincipal_eq_span :
    (Ideal.span ({includeReferenceJacobian cornerTriple} : Set FullReferenceJacobian)).restrictScalars ℂ =
      Submodule.span ℂ (Set.range tripleGenerators) := by
  have hI : (Ideal.span ({includeReferenceJacobian cornerTriple} : Set FullReferenceJacobian)).restrictScalars ℂ =
      LinearMap.range tripleMultiply := by
    ext a
    change a ∈ Ideal.span _ ↔ ∃ b, tripleMultiply b = a
    exact Ideal.mem_span_singleton'
  rw [hI, LinearMap.range_eq_map, ← fullReferenceGenerator_span_eq_top, Submodule.map_span]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro a ⟨_, ⟨⟨j,s⟩, rfl⟩, rfl⟩
    rw [tripleMultiply_generator j s]
    split
    · exact Submodule.subset_span (Set.mem_range_self j)
    · exact Submodule.zero_mem _
  · apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    apply Submodule.subset_span
    refine ⟨fullReferenceGenerator (j, Sum.inl 0), Set.mem_range_self _, ?_⟩
    simp [tripleMultiply_generator]

private theorem equationPrincipal_eq_triplePrincipal :
    Ideal.span ({fullReferenceEquationClass} : Set FullReferenceJacobian) =
      Ideal.span ({includeReferenceJacobian cornerTriple} : Set FullReferenceJacobian) := by
  have hu : IsUnit (4 : FullReferenceJacobian) := by
    simpa only [map_ofNat] using
      (isUnit_iff_ne_zero.mpr (by norm_num : (4 : ℂ) ≠ 0)).map (algebraMap ℂ FullReferenceJacobian)
  rw [← fullReferenceEquationClass_mul_four, Ideal.span_singleton_mul_left_unit hu]

/-- The hypersurface equation cuts out a three-dimensional ideal in the
actual analytic Jacobian algebra. -/
theorem fullReferenceEquationIdeal_finrank :
    Module.finrank ℂ ((Ideal.span ({fullReferenceEquationClass} : Set FullReferenceJacobian)).restrictScalars ℂ) = 3 := by
  rw [equationPrincipal_eq_triplePrincipal, triplePrincipal_eq_span,
    finrank_span_eq_card tripleGenerators_independent, Fintype.card_fin]

/-- The analytic Tjurina algebra of the reference equation has dimension 30. -/
theorem fullReferenceTjurina_finrank :
    Module.finrank ℂ (FullReferenceJacobian ⧸ Ideal.span ({fullReferenceEquationClass} : Set FullReferenceJacobian)) = 30 := by
  let I := Ideal.span ({fullReferenceEquationClass} : Set FullReferenceJacobian)
  let b := Module.Basis.mk fullReferenceGenerator_linearIndependent (by rw [fullReferenceGenerator_span_eq_top])
  let : Module.Finite ℂ FullReferenceJacobian := Module.Finite.of_basis b
  have h := (I.restrictScalars ℂ).finrank_quotient_add_finrank
  change Module.finrank ℂ (FullReferenceJacobian ⧸ I) + Module.finrank ℂ (I.restrictScalars ℂ) = _ at h
  rw [fullReferenceEquationIdeal_finrank, fullReferenceJacobian_finrank] at h
  change Module.finrank ℂ (FullReferenceJacobian ⧸ I) = 30
  omega

#print axioms fullReferenceHessian_det
#print axioms fullReferenceHessian_quotient
#print axioms fullReferenceHessian_quotient_ne_zero
#print axioms fullReferenceHessian_quotient_mul_coordinate
#print axioms fullReferenceEquationClass_mul_four
#print axioms fullReferenceEquationIdeal_finrank
#print axioms fullReferenceTjurina_finrank

end

end MumfordUpstream.CubicAnalyticJets
