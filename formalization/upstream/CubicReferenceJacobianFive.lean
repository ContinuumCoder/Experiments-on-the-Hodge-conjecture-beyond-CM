import MumfordUpstream.CubicReferenceJacobianDimension

/-! The analytic Jacobian ideal of the full reference polynomial, and the
native inclusions and restrictions of the corner variables. -/

namespace MumfordUpstream.CubicAnalyticJets

open MvPolynomial
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.ComplexGroups.HolomorphicAlgebraicity.HolomorphicGerms.Constructions.Germs

noncomputable section

abbrev referenceCornerIndex (i : Fin 3) : Fin 5 := i.castSucc.castSucc
abbrev referenceT : Fin 5 := (Fin.last 3).castSucc
abbrev referenceZ : Fin 5 := Fin.last 4

theorem referenceCornerIndex_injective : Function.Injective referenceCornerIndex :=
  (Fin.castSucc_injective 4).comp (Fin.castSucc_injective 3)

private theorem referenceT_not_in_corner (i : Fin 3) : referenceCornerIndex i ≠ referenceT := by
  fin_cases i <;> decide

private theorem referenceZ_not_in_corner (i : Fin 3) : referenceCornerIndex i ≠ referenceZ := by
  fin_cases i <;> decide

private theorem referenceT_ne_Z : referenceT ≠ referenceZ := by decide

private def projectCorner (x : Coordinates 5) : Coordinates 3 := x ∘ referenceCornerIndex

private def insertCorner (x : Coordinates 3) : Coordinates 5 := Fin.snoc (Fin.snoc x 0) 0

private theorem insertCorner_zero : insertCorner 0 = 0 := by
  funext i
  refine Fin.lastCases ?_ (fun j => Fin.lastCases ?_ (fun k => ?_) j) i
  · simp only [insertCorner, Fin.snoc_last]
    rfl
  · simp only [insertCorner, Fin.snoc_castSucc, Fin.snoc_last]
    rfl
  · simp only [insertCorner, Fin.snoc_castSucc]
    rfl

private theorem projectCorner_differentiable : Differentiable ℂ projectCorner := by
  rw [differentiable_pi]
  intro i
  exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) (referenceCornerIndex i)).differentiable

private theorem insertCorner_differentiable : Differentiable ℂ insertCorner := by
  rw [differentiable_pi]
  intro i
  refine Fin.lastCases ?_ (fun j => Fin.lastCases ?_ (fun k => ?_) j) i
  · simp only [insertCorner, Fin.snoc_last]
    exact differentiable_const 0
  · simp only [insertCorner, Fin.snoc_castSucc, Fin.snoc_last]
    exact differentiable_const 0
  · simp only [insertCorner, Fin.snoc_castSucc]
    exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) k).differentiable

/-- Extend a corner germ constantly in the `t,z` directions. -/
def includeReferenceCorner : OriginGerm 3 →ₐ[ℂ] OriginGerm 5 :=
  Holomorphic.GermMaps.AnalyticLocal.holomorphicCompositionAlgHom projectCorner projectCorner_differentiable 0

/-- Set `t=z=0` on the actual analytic germs. -/
def restrictReferenceCorner : OriginGerm 5 →ₐ[ℂ] OriginGerm 3 where
  __ := GermCoordinateEquiv.AnalyticLocal.holomorphicPullbackAt insertCorner insertCorner_differentiable 0 0 insertCorner_zero
  commutes' c := by
    apply Subtype.ext
    change (GermCoordinateEquiv.AnalyticLocal.holomorphicPullbackAt insertCorner insertCorner_differentiable
        0 0 insertCorner_zero (algebraMap ℂ (OriginGerm 5) c)).val = _
    rw [GermCoordinateEquiv.AnalyticLocal.holomorphicPullbackAt_val insertCorner insertCorner_differentiable 0 0 insertCorner_zero]
    rfl

private theorem restrictReferenceCorner_val (a : OriginGerm 5) :
    (restrictReferenceCorner a).val = GermComposition.AnalyticLocal.germComposition insertCorner
      (by simpa only [insertCorner_zero] using insertCorner_differentiable.continuous.tendsto (0 : Coordinates 3)) a.val :=
  GermCoordinateEquiv.AnalyticLocal.holomorphicPullbackAt_val insertCorner insertCorner_differentiable 0 0 insertCorner_zero a

@[simp] theorem includeReferenceCorner_coordinate (i : Fin 3) :
    includeReferenceCorner (coordinate 3 i) = coordinate 5 (referenceCornerIndex i) := by
  apply Subtype.ext
  rfl

@[simp] theorem restrictReferenceCorner_coordinate_T : restrictReferenceCorner (coordinate 5 referenceT) = 0 := by
  apply Subtype.ext
  rw [restrictReferenceCorner_val]
  change (GermComposition.AnalyticLocal.germComposition insertCorner _
    ((fun x : Coordinates 5 => x referenceT) : Filter.Germ (nhds (0 : Coordinates 5)) ℂ)) = _
  rw [GermComposition.AnalyticLocal.germComposition_coe]
  apply congrArg (fun f : Coordinates 3 → ℂ => (f : Filter.Germ (nhds (0 : Coordinates 3)) ℂ))
  funext x
  simp only [Function.comp_apply, insertCorner, Fin.snoc_castSucc, Fin.snoc_last]

@[simp] theorem restrictReferenceCorner_coordinate_Z : restrictReferenceCorner (coordinate 5 referenceZ) = 0 := by
  apply Subtype.ext
  rw [restrictReferenceCorner_val]
  change (GermComposition.AnalyticLocal.germComposition insertCorner _
    ((fun x : Coordinates 5 => x referenceZ) : Filter.Germ (nhds (0 : Coordinates 5)) ℂ)) = _
  rw [GermComposition.AnalyticLocal.germComposition_coe]
  apply congrArg (fun f : Coordinates 3 → ℂ => (f : Filter.Germ (nhds (0 : Coordinates 3)) ℂ))
  funext x
  simp only [Function.comp_apply, insertCorner, Fin.snoc_last]

theorem restrictReferenceCorner_include (a : OriginGerm 3) : restrictReferenceCorner (includeReferenceCorner a) = a := by
  have h : projectCorner ∘ insertCorner = id := by
    funext x i
    simp [projectCorner, insertCorner]
  apply Subtype.ext
  obtain ⟨f, hf, -⟩ := a.property
  rw [restrictReferenceCorner_val]
  have hp : Filter.Tendsto projectCorner (nhds (0 : Coordinates 5)) (nhds (0 : Coordinates 3)) :=
    projectCorner_differentiable.continuous.tendsto 0
  have hi : Filter.Tendsto insertCorner (nhds (0 : Coordinates 3)) (nhds (0 : Coordinates 5)) := by
    simpa only [insertCorner_zero] using insertCorner_differentiable.continuous.tendsto (0 : Coordinates 3)
  change (GermComposition.AnalyticLocal.germComposition insertCorner hi
      (GermComposition.AnalyticLocal.germComposition projectCorner hp a.val)) = a.val
  rw [← hf, GermComposition.AnalyticLocal.germComposition_coe projectCorner hp,
    GermComposition.AnalyticLocal.germComposition_coe insertCorner hi]
  apply congrArg (fun g : Coordinates 3 → ℂ => (g : Filter.Germ (nhds (0 : Coordinates 3)) ℂ))
  funext x
  exact congrArg f (congrFun h x)

theorem includeReferenceCorner_polynomial (P : MvPolynomial (Fin 3) ℂ) :
    includeReferenceCorner (polynomialGerm 3 P) = polynomialGerm 5 (rename referenceCornerIndex P) := by
  have h : includeReferenceCorner.comp (polynomialGerm 3) =
      (polynomialGerm 5).comp (rename referenceCornerIndex) := by
    apply MvPolynomial.algHom_ext
    intro i
    change includeReferenceCorner (polynomialGerm 3 (X i)) = polynomialGerm 5 (rename referenceCornerIndex (X i))
    rw [rename_X, show polynomialGerm 3 (X i) = coordinate 3 i from aeval_X _ _,
      show polynomialGerm 5 (X (referenceCornerIndex i)) = coordinate 5 (referenceCornerIndex i) from aeval_X _ _,
      includeReferenceCorner_coordinate]
  exact DFunLike.congr_fun h P

private theorem pderiv_rename_of_off_corner (j : Fin 5) (h : ∀ i, referenceCornerIndex i ≠ j)
    (P : MvPolynomial (Fin 3) ℂ) : pderiv j (rename referenceCornerIndex P) = 0 := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P i hP =>
      simp [map_mul, rename_X, pderiv_X_of_ne (h i), hP]

@[simp] theorem derivativeGerm_T_include_polynomial (P : MvPolynomial (Fin 3) ℂ) :
    derivativeGerm referenceT (includeReferenceCorner (polynomialGerm 3 P)) = 0 := by
  rw [includeReferenceCorner_polynomial, derivativeGerm_polynomial,
    pderiv_rename_of_off_corner referenceT referenceT_not_in_corner, map_zero]

/-- The actual five-variable reference polynomial. -/
def fullReferencePolynomial : MvPolynomial (Fin 5) ℂ :=
  rename referenceCornerIndex cornerPolynomial + X referenceT ^ 4 + X referenceZ ^ 2

def fullReferenceJacobianIdeal : Ideal (OriginGerm 5) :=
  Ideal.span (Set.range (fun i : Fin 5 => derivativeGerm i (polynomialGerm 5 fullReferencePolynomial)))

abbrev FullReferenceJacobian := OriginGerm 5 ⧸ fullReferenceJacobianIdeal

def fullReferenceGradient (i : Fin 5) : OriginGerm 5 :=
  derivativeGerm i (polynomialGerm 5 fullReferencePolynomial)

theorem fullReferenceGradient_corner (i : Fin 3) :
    fullReferenceGradient (referenceCornerIndex i) =
      includeReferenceCorner (derivativeGerm i (polynomialGerm 3 cornerPolynomial)) := by
  rw [fullReferenceGradient, derivativeGerm_polynomial, derivativeGerm_polynomial, includeReferenceCorner_polynomial]
  simp [fullReferencePolynomial, pderiv_rename referenceCornerIndex_injective,
    pderiv_X_of_ne (Ne.symm (referenceT_not_in_corner i)), pderiv_X_of_ne (Ne.symm (referenceZ_not_in_corner i))]

theorem fullReferenceGradient_T : fullReferenceGradient referenceT = 4 * coordinate 5 referenceT ^ 3 := by
  rw [fullReferenceGradient, derivativeGerm_polynomial]
  have h : pderiv referenceT fullReferencePolynomial = 4 * X referenceT ^ 3 := by
    norm_num [fullReferencePolynomial, pderiv_pow, pderiv_rename_of_off_corner referenceT referenceT_not_in_corner,
      pderiv_X_of_ne referenceT_ne_Z.symm, smul_eq_mul]
  rw [h, map_mul, map_ofNat, map_pow, show polynomialGerm 5 (X referenceT) = coordinate 5 referenceT from aeval_X _ _]

theorem fullReferenceGradient_Z : fullReferenceGradient referenceZ = 2 * coordinate 5 referenceZ := by
  rw [fullReferenceGradient, derivativeGerm_polynomial]
  have h : pderiv referenceZ fullReferencePolynomial = 2 * X referenceZ := by
    norm_num [fullReferencePolynomial, pderiv_pow, pderiv_rename_of_off_corner referenceZ referenceZ_not_in_corner,
      pderiv_X_of_ne referenceT_ne_Z, smul_eq_mul]
  rw [h, map_mul, map_ofNat, show polynomialGerm 5 (X referenceZ) = coordinate 5 referenceZ from aeval_X _ _]

abbrev fullQuotientMap := Ideal.Quotient.mkₐ ℂ fullReferenceJacobianIdeal

theorem fullReferenceGradient_zero (i : Fin 5) : fullQuotientMap (fullReferenceGradient i) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self i))

/-- The actual corner Jacobian ring maps to the full Jacobian ring. -/
def includeReferenceJacobian : CornerJacobian →ₐ[ℂ] FullReferenceJacobian :=
  Ideal.Quotient.liftₐ _ (fullQuotientMap.comp includeReferenceCorner) (by
    intro f hf
    have h : cornerJacobianIdeal ≤ RingHom.ker (fullQuotientMap.comp includeReferenceCorner) := by
      apply Ideal.span_le.mpr
      rintro _ ⟨i, rfl⟩
      change fullQuotientMap (includeReferenceCorner (derivativeGerm i (polynomialGerm 3 cornerPolynomial))) = 0
      rw [← fullReferenceGradient_corner]
      exact fullReferenceGradient_zero _
    exact h hf)

theorem includeReferenceJacobian_coordinate (i : Fin 3) :
    includeReferenceJacobian (cornerCoordinate i) = fullQuotientMap (coordinate 5 (referenceCornerIndex i)) := by
  change fullQuotientMap (includeReferenceCorner (coordinate 3 i)) = _
  rw [includeReferenceCorner_coordinate]

theorem includeReferenceJacobian_polynomial (P : MvPolynomial (Fin 3) ℂ) :
    includeReferenceJacobian (cornerPolynomialMap P) =
      fullQuotientMap (polynomialGerm 5 (rename referenceCornerIndex P)) := by
  change fullQuotientMap (includeReferenceCorner (polynomialGerm 3 P)) = _
  rw [includeReferenceCorner_polynomial]

theorem fullReferenceQuotient_T_cube : fullQuotientMap (coordinate 5 referenceT) ^ 3 = 0 := by
  have h := fullReferenceGradient_zero referenceT
  rw [fullReferenceGradient_T, map_mul, map_ofNat, map_pow] at h
  have hn : IsUnit (4 : FullReferenceJacobian) := by
    simpa only [map_ofNat] using ((isUnit_iff_ne_zero.mpr (by norm_num : (4 : ℂ) ≠ 0)).map
      (algebraMap ℂ FullReferenceJacobian))
  obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.mp hn
  linear_combination u * h - fullQuotientMap (coordinate 5 referenceT) ^ 3 * hu

theorem fullReferenceQuotient_Z_zero : fullQuotientMap (coordinate 5 referenceZ) = 0 := by
  have h := fullReferenceGradient_zero referenceZ
  rw [fullReferenceGradient_Z, map_mul, map_ofNat] at h
  have hn : IsUnit (2 : FullReferenceJacobian) := by
    simpa only [map_ofNat] using ((isUnit_iff_ne_zero.mpr (by norm_num : (2 : ℂ) ≠ 0)).map
      (algebraMap ℂ FullReferenceJacobian))
  obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.mp hn
  linear_combination u * h - fullQuotientMap (coordinate 5 referenceZ) * hu

#print axioms restrictReferenceCorner_include
#print axioms fullReferenceGradient_corner
#print axioms includeReferenceJacobian_coordinate
#print axioms fullReferenceQuotient_T_cube
#print axioms fullReferenceQuotient_Z_zero

end

end MumfordUpstream.CubicAnalyticJets
