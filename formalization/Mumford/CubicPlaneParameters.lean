import Mumford.CubicCoefficientSpecialization

/-! # Cubic coefficients over the coordinate ring of configurations -/

namespace Mumford.CubicPlaneConfiguration

open Mumford.CubicDivisorTransition

noncomputable section

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The equation coefficients over a ring where the two pivot inverses are available.
No division in the coefficient ring is needed after adjoining these inverses. -/
def coefficientsWithInverses (p : Fin 4 → Fin 4 → R) (e₀ e₁ lambdaValue : R) : CubicCoefficients R :=
  let U : LinearCoefficients R := ⟨0, p 0 0 * e₀, -(p 0 1 * e₀), -(p 0 3 * e₀),
    -(p 1 3 * e₁), -(p 1 0 * e₁)⟩
  let V : LinearCoefficients R := ⟨0, 0, 0, 1, 1, 0⟩
  let L : LinearCoefficients R := ⟨0, -(p 1 0) + p 1 2 * U.eBase,
    p 1 1 + p 1 2 * U.b, p 1 3 + p 1 2 * U.f, 0, 0⟩
  let J (j : Fin 4) : LinearCoefficients R := ⟨0, -(p j 0) + p j 2 * U.eBase,
    p j 1 + p j 2 * U.b, p j 3 + p j 2 * U.f, p j 3 + p j 2 * U.x, p j 0 + p j 2 * U.xBase⟩
  ⟨lambdaValue, p 0 3 + p 0 2 * U.x, p 0 0 + p 0 2 * U.xBase, U, V, L, J 2, J 3⟩

theorem coefficientsWithInverses_map (i : R →+* S) (p : Fin 4 → Fin 4 → R) (e₀ e₁ lambdaValue : R) :
    (coefficientsWithInverses p e₀ e₁ lambdaValue).map i =
      coefficientsWithInverses (fun a b => i (p a b)) (i e₀) (i e₁) (i lambdaValue) := by
  simp [coefficientsWithInverses, CubicCoefficients.map, LinearCoefficients.map]

variable {K : Type*} [Field K]

/-- The ring-valued formulas specialize to the actual plane construction. -/
theorem coefficientsWithInverses_eq (P : PlaneRows K) (lambdaValue : K) :
    coefficientsWithInverses P.entries (P.entries 0 2)⁻¹ (P.entries 1 2)⁻¹ lambdaValue =
      coefficients P lambdaValue := by
  simp [coefficientsWithInverses, coefficients, uCoefficients, vCoefficients, a6Coefficients, jCoefficients,
    div_eq_mul_inv]

/-- The fourth line coefficient in the family is a ring-valued expression
and specializes to the fourth coefficient of the actual first section. -/
theorem specialize_firstQuartic [CharZero K] (i : R →+* K) (p : Fin 4 → Fin 4 → R)
    (e₀ e₁ lambdaValue : R) (h₀ : i e₀ = (i (p 0 2))⁻¹) (h₁ : i e₁ = (i (p 1 2))⁻¹)
    (d : Mumford.Cubic.Direction R) :
    i ((linePolynomial (coefficientsWithInverses p e₀ e₁ lambdaValue) 0
      ![d.h, d.b, d.f, d.x, 0]).coeff 4) =
      firstSectionQuartic ⟨fun a b => i (p a b)⟩ (i lambdaValue)
        ⟨i d.h, i d.b, i d.f, i d.x⟩ := by
  rw [lineCoefficient_map, coefficientsWithInverses_map, h₀, h₁]
  let P : PlaneRows K := ⟨fun a b => i (p a b)⟩
  rw [show coefficientsWithInverses (fun a b => i (p a b)) (i (p 0 2))⁻¹ (i (p 1 2))⁻¹ (i lambdaValue) =
      coefficients P (i lambdaValue) from coefficientsWithInverses_eq P _]
  have hp : i ∘ (0 : Fin 5 → R) = 0 := by funext a; simp
  have hv : i ∘ (![d.h, d.b, d.f, d.x, 0] : Fin 5 → R) = branchDirection ⟨i d.h, i d.b, i d.f, i d.x⟩ := by
    funext a
    fin_cases a <;> simp [branchDirection]
  rw [hp, hv]
  rfl

#print axioms coefficientsWithInverses_eq
#print axioms specialize_firstQuartic

/- The universal coefficient chart inverts the two plane pivots. -/

abbrev PlaneParameter := (Fin 4 × Fin 4) ⊕ Unit
abbrev ConfigurationRing := MvPolynomial PlaneParameter ℚ

def pivotProduct : ConfigurationRing := MvPolynomial.X (.inl (0, 2)) * MvPolynomial.X (.inl (1, 2))

abbrev ConfigurationChart := Localization.Away pivotProduct

def universalRow (i j : Fin 4) : ConfigurationChart :=
  algebraMap ConfigurationRing ConfigurationChart (MvPolynomial.X (.inl (i, j)))

def universalParameter : ConfigurationChart :=
  algebraMap ConfigurationRing ConfigurationChart (MvPolynomial.X (.inr ()))

def firstPivotInverse : ConfigurationChart := universalRow 1 2 * IsLocalization.Away.invSelf pivotProduct
def secondPivotInverse : ConfigurationChart := universalRow 0 2 * IsLocalization.Away.invSelf pivotProduct

theorem firstPivot_times_inverse : universalRow 0 2 * firstPivotInverse = 1 := by
  rw [firstPivotInverse, ← mul_assoc, universalRow, universalRow, ← map_mul]
  exact IsLocalization.Away.mul_invSelf pivotProduct

theorem secondPivot_times_inverse : universalRow 1 2 * secondPivotInverse = 1 := by
  rw [secondPivotInverse, ← mul_assoc, mul_comm (universalRow 1 2) (universalRow 0 2),
    universalRow, universalRow, ← map_mul]
  exact IsLocalization.Away.mul_invSelf pivotProduct

/-- The actual coefficient ring section of the cubic over the plane-pivot chart. -/
def universalCubicCoefficients : CubicCoefficients ConfigurationChart :=
  coefficientsWithInverses universalRow firstPivotInverse secondPivotInverse universalParameter

variable [CharZero K]

private def pointEvaluation (P : PlaneRows K) (lambdaValue : K) : ConfigurationRing →+* K :=
  MvPolynomial.eval₂Hom (Rat.castHom K) (Sum.elim (fun x => P.entries x.1 x.2) (fun _ => lambdaValue))

def configurationEvaluation (P : PlaneRows K) (lambdaValue : K)
    (h₀ : P.entries 0 2 ≠ 0) (h₁ : P.entries 1 2 ≠ 0) : ConfigurationChart →+* K :=
  IsLocalization.Away.lift (g := pointEvaluation P lambdaValue) pivotProduct
    (isUnit_iff_ne_zero.mpr (by simpa [pointEvaluation, pivotProduct] using mul_ne_zero h₀ h₁))

theorem universalCubicCoefficients_specialize (P : PlaneRows K) (lambdaValue : K)
    (h₀ : P.entries 0 2 ≠ 0) (h₁ : P.entries 1 2 ≠ 0) :
    universalCubicCoefficients.map (configurationEvaluation P lambdaValue h₀ h₁) = coefficients P lambdaValue := by
  let i := configurationEvaluation P lambdaValue h₀ h₁
  have hrow (a b : Fin 4) : i (universalRow a b) = P.entries a b := by
    simp [i, configurationEvaluation, universalRow, IsLocalization.Away.lift_eq, pointEvaluation]
  have hlambda : i universalParameter = lambdaValue := by
    simp [i, configurationEvaluation, universalParameter, IsLocalization.Away.lift_eq, pointEvaluation]
  have hp₀ : i firstPivotInverse = (P.entries 0 2)⁻¹ := by
    have h := congrArg i firstPivot_times_inverse
    rw [map_mul, map_one, hrow] at h
    calc
      _ = ((P.entries 0 2)⁻¹ * P.entries 0 2) * i firstPivotInverse := by rw [inv_mul_cancel₀ h₀, one_mul]
      _ = (P.entries 0 2)⁻¹ * (P.entries 0 2 * i firstPivotInverse) := mul_assoc _ _ _
      _ = _ := by rw [h, mul_one]
  have hp₁ : i secondPivotInverse = (P.entries 1 2)⁻¹ := by
    have h := congrArg i secondPivot_times_inverse
    rw [map_mul, map_one, hrow] at h
    calc
      _ = ((P.entries 1 2)⁻¹ * P.entries 1 2) * i secondPivotInverse := by rw [inv_mul_cancel₀ h₁, one_mul]
      _ = (P.entries 1 2)⁻¹ * (P.entries 1 2 * i secondPivotInverse) := mul_assoc _ _ _
      _ = _ := by rw [h, mul_one]
  change (coefficientsWithInverses universalRow firstPivotInverse secondPivotInverse universalParameter).map i = _
  rw [coefficientsWithInverses_map, hp₀, hp₁, hlambda]
  simp only [hrow]
  exact coefficientsWithInverses_eq P lambdaValue

#print axioms universalCubicCoefficients_specialize

abbrev SecondSectionChart := Localization.Away universalCubicCoefficients.a5Base

def secondSectionChartCoefficients : CubicCoefficients SecondSectionChart :=
  universalCubicCoefficients.map (algebraMap ConfigurationChart SecondSectionChart)

/-- The second section is determined by the unique root of the affine coefficient of the fourth plane. -/
def universalSecondSectionRoot : SecondSectionChart :=
  -secondSectionChartCoefficients.a5 * IsLocalization.Away.invSelf universalCubicCoefficients.a5Base

theorem universalSecondSectionRoot_eq_zero :
    secondSectionChartCoefficients.a5 + secondSectionChartCoefficients.a5Base * universalSecondSectionRoot = 0 := by
  have h : secondSectionChartCoefficients.a5Base *
      IsLocalization.Away.invSelf universalCubicCoefficients.a5Base = 1 :=
    IsLocalization.Away.mul_invSelf _
  rw [universalSecondSectionRoot, ← mul_assoc,
    mul_comm secondSectionChartCoefficients.a5Base (-secondSectionChartCoefficients.a5),
    mul_assoc, h, mul_one, add_neg_cancel]

/-- A point of the original configuration where both plane pivots and the affine coefficient are nonzero. -/
def sectionChartEvaluation (P : PlaneRows K) (lambdaValue : K)
    (h₀ : P.entries 0 2 ≠ 0) (h₁ : P.entries 1 2 ≠ 0)
    (hA : (coefficients P lambdaValue).a5Base ≠ 0) : SecondSectionChart →+* K := by
  let i := configurationEvaluation P lambdaValue h₀ h₁
  have h : i universalCubicCoefficients.a5Base = (coefficients P lambdaValue).a5Base :=
    congrArg CubicCoefficients.a5Base (universalCubicCoefficients_specialize P lambdaValue h₀ h₁)
  exact IsLocalization.Away.lift (g := i) universalCubicCoefficients.a5Base
    (isUnit_iff_ne_zero.mpr (fun hz => hA (h.symm.trans hz)))

theorem sectionChartEvaluation_algebraMap (P : PlaneRows K) (lambdaValue : K)
    (h₀ : P.entries 0 2 ≠ 0) (h₁ : P.entries 1 2 ≠ 0)
    (hA : (coefficients P lambdaValue).a5Base ≠ 0) (x : ConfigurationChart) :
    sectionChartEvaluation P lambdaValue h₀ h₁ hA (algebraMap ConfigurationChart SecondSectionChart x) =
      configurationEvaluation P lambdaValue h₀ h₁ x := by
  have h : configurationEvaluation P lambdaValue h₀ h₁ universalCubicCoefficients.a5Base =
      (coefficients P lambdaValue).a5Base :=
    congrArg CubicCoefficients.a5Base (universalCubicCoefficients_specialize P lambdaValue h₀ h₁)
  exact IsLocalization.Away.lift_eq _ (isUnit_iff_ne_zero.mpr (fun hz => hA (h.symm.trans hz))) x

theorem secondSectionChartCoefficients_specialize (P : PlaneRows K) (lambdaValue : K)
    (h₀ : P.entries 0 2 ≠ 0) (h₁ : P.entries 1 2 ≠ 0)
    (hA : (coefficients P lambdaValue).a5Base ≠ 0) :
    secondSectionChartCoefficients.map (sectionChartEvaluation P lambdaValue h₀ h₁ hA) =
      coefficients P lambdaValue := by
  let i := sectionChartEvaluation P lambdaValue h₀ h₁ hA
  have h : i.comp (algebraMap ConfigurationChart SecondSectionChart) =
      configurationEvaluation P lambdaValue h₀ h₁ := by
    ext x
    exact sectionChartEvaluation_algebraMap P lambdaValue h₀ h₁ hA x
  have hm : (universalCubicCoefficients.map (algebraMap ConfigurationChart SecondSectionChart)).map i =
      universalCubicCoefficients.map (i.comp (algebraMap ConfigurationChart SecondSectionChart)) := by
    rfl
  change (universalCubicCoefficients.map (algebraMap ConfigurationChart SecondSectionChart)).map i = _
  rw [hm, h, universalCubicCoefficients_specialize]

theorem universalSecondSectionRoot_specialize (P : PlaneRows K) (lambdaValue : K)
    (h₀ : P.entries 0 2 ≠ 0) (h₁ : P.entries 1 2 ≠ 0)
    (hA : (coefficients P lambdaValue).a5Base ≠ 0) :
    sectionChartEvaluation P lambdaValue h₀ h₁ hA universalSecondSectionRoot =
      -(coefficients P lambdaValue).a5 / (coefficients P lambdaValue).a5Base := by
  let i := sectionChartEvaluation P lambdaValue h₀ h₁ hA
  have he := secondSectionChartCoefficients_specialize P lambdaValue h₀ h₁ hA
  have h₅ : i secondSectionChartCoefficients.a5 = (coefficients P lambdaValue).a5 := by
    exact congrArg CubicCoefficients.a5 he
  have h5base : i secondSectionChartCoefficients.a5Base = (coefficients P lambdaValue).a5Base :=
    congrArg CubicCoefficients.a5Base he
  have h := congrArg i universalSecondSectionRoot_eq_zero
  rw [map_add, map_mul, map_zero, h₅, h5base] at h
  apply (mul_right_injective₀ hA)
  change (coefficients P lambdaValue).a5Base * i universalSecondSectionRoot =
    (coefficients P lambdaValue).a5Base * (-(coefficients P lambdaValue).a5 / (coefficients P lambdaValue).a5Base)
  conv_rhs => rw [mul_comm, div_mul_cancel₀ _ hA]
  exact (eq_neg_iff_add_eq_zero).2 (by simpa [add_comm] using h)

#print axioms universalSecondSectionRoot_specialize

end

end Mumford.CubicPlaneConfiguration
