import Mumford.CyclicEisensteinFiniteChart
import Mumford.CyclicEisensteinSmoothEquations

/-! The multivariate Jacobian presentation is the same affine normalization algebra. -/

namespace Mumford.CyclicEisensteinAffineNormalization

open Algebra Mumford.Cubic Mumford.CyclicPeriodField Mumford.SmoothByJacobianMinors

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1150000

variable (p : IncidenceIndex → ℂ)

private abbrev R := Polynomial ℂ
private abbrev A := EisensteinAffineRing p
private abbrev V := EquationAlgebra (finiteEquations p)

def chartT : A p := algebraMap R (A p) Polynomial.X

private theorem chartT_aeval (f : R) :
    Polynomial.aeval (chartT p) f = algebraMap R (A p) f := by
  have h : Polynomial.aeval (chartT p) = IsScalarTower.toAlgHom ℂ R (A p) := by
    apply Polynomial.algHom_ext
    simp [chartT]
  exact DFunLike.congr_fun h f

theorem chartW_sq : chartW p ^ 2 =
    algebraMap R (A p) (lastBranchPolynomial p) := by
  have h : AdjoinRoot.mk (secondaryPolynomial p) (secondaryPolynomial p) = 0 :=
    AdjoinRoot.mk_self
  rw [secondaryPolynomial, map_sub, map_pow, AdjoinRoot.mk_C, sub_eq_zero] at h
  change (AdjoinRoot.root (secondaryPolynomial p))^2 =
    algebraMap R (SecondaryRing p) (lastBranchPolynomial p) at h
  change (algebraMap (SecondaryRing p) (A p) (AdjoinRoot.root (secondaryPolynomial p)))^2 = _
  rw [← map_pow, h, ← IsScalarTower.algebraMap_apply]

theorem chartY_cubed : chartY p ^ 3 =
    algebraMap R (A p) (firstBranchPolynomial p) * chartW p := by
  have h : AdjoinRoot.mk (primaryPolynomial p) (primaryPolynomial p) = 0 :=
    AdjoinRoot.mk_self
  rw [primaryPolynomial, map_sub, map_pow, AdjoinRoot.mk_C, sub_eq_zero] at h
  change chartY p ^ 3 = algebraMap (SecondaryRing p) (A p)
    (algebraMap R (SecondaryRing p) (firstBranchPolynomial p) * AdjoinRoot.root (secondaryPolynomial p)) at h
  rw [h, map_mul, ← IsScalarTower.algebraMap_apply]

private def chartCoordinates : Fin 3 → A p := ![chartT p, chartY p, chartW p]

private theorem chartCoordinates_equation (j : Fin 2) :
    MvPolynomial.aeval (chartCoordinates p) (finiteEquations p j) = 0 := by
  fin_cases j
  · change MvPolynomial.aeval (chartCoordinates p)
      (MvPolynomial.X 2^2 - parameterPolynomial (lastBranchPolynomial p)) = 0
    simp [map_sub, map_pow, parameterPolynomial_apply, chartCoordinates, chartT_aeval, chartW_sq]
  · change MvPolynomial.aeval (chartCoordinates p)
      (MvPolynomial.X 1^3 - parameterPolynomial (firstBranchPolynomial p) * MvPolynomial.X 2) = 0
    simp [map_sub, map_mul, map_pow, parameterPolynomial_apply, chartCoordinates, chartT_aeval,
      chartY_cubed]

private def quotientToChart : V p →ₐ[ℂ] A p :=
  Ideal.Quotient.liftₐ _ (MvPolynomial.aeval (chartCoordinates p)) (by
    intro f hf
    change f ∈ Ideal.span (Set.range (finiteEquations p)) at hf
    have hKer : Ideal.span (Set.range (finiteEquations p)) ≤
        RingHom.ker (MvPolynomial.aeval (chartCoordinates p)).toRingHom := by
      apply Ideal.span_le.mpr
      rintro _ ⟨j, rfl⟩
      exact chartCoordinates_equation p j
    exact hKer hf)

private def q : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] V p :=
  Ideal.Quotient.mkₐ ℂ (Ideal.span (Set.range (finiteEquations p)))

private def quotientVariable (i : Fin 3) : V p := q p (MvPolynomial.X i)

private theorem quotientToChart_variable (i : Fin 3) :
    quotientToChart p (quotientVariable p i) = chartCoordinates p i := by
  change MvPolynomial.aeval (chartCoordinates p) (MvPolynomial.X i) = _
  exact MvPolynomial.aeval_X (chartCoordinates p) i

private theorem quotientEquation (i : Fin 2) : q p (finiteEquations p i) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i, rfl⟩)

private theorem quotient_parameterPolynomial (f : R) :
    q p (parameterPolynomial f) = Polynomial.aeval (quotientVariable p 0) f :=
  (Polynomial.aeval_algHom_apply (q p) _ f).symm

private def secondaryToQuotient : SecondaryRing p →ₐ[ℂ] V p :=
  AdjoinRoot.liftAlgHom (secondaryPolynomial p) (Polynomial.aeval (quotientVariable p 0))
    (quotientVariable p 2) (by
      rw [secondaryPolynomial, Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
        Polynomial.eval₂_C]
      have h := quotientEquation p 0
      change q p (MvPolynomial.X 2^2 - parameterPolynomial (lastBranchPolynomial p)) = 0 at h
      rw [map_sub, map_pow, quotient_parameterPolynomial] at h
      exact h)

private theorem secondaryToQuotient_coefficient (f : R) :
    secondaryToQuotient p (algebraMap R (SecondaryRing p) f) =
      Polynomial.aeval (quotientVariable p 0) f :=
  AdjoinRoot.liftAlgHom_of _ _ _ _ _

private theorem secondaryToQuotient_root :
    secondaryToQuotient p (AdjoinRoot.root (secondaryPolynomial p)) = quotientVariable p 2 :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

private def chartToQuotient : A p →ₐ[ℂ] V p :=
  AdjoinRoot.liftAlgHom (primaryPolynomial p) (secondaryToQuotient p) (quotientVariable p 1) (by
    rw [primaryPolynomial, Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
      Polynomial.eval₂_C, map_mul]
    change quotientVariable p 1 ^ 3 -
      secondaryToQuotient p (algebraMap R (SecondaryRing p) (firstBranchPolynomial p)) *
        secondaryToQuotient p (AdjoinRoot.root (secondaryPolynomial p)) = 0
    rw [secondaryToQuotient_coefficient, secondaryToQuotient_root]
    have h := quotientEquation p 1
    change q p (MvPolynomial.X 1^3 - parameterPolynomial (firstBranchPolynomial p) * MvPolynomial.X 2) = 0 at h
    rw [map_sub, map_pow, map_mul, quotient_parameterPolynomial] at h
    exact h)

private theorem chartToQuotient_t :
    chartToQuotient p (chartT p) = quotientVariable p 0 := by
  unfold chartT
  rw [IsScalarTower.algebraMap_apply R (SecondaryRing p) (A p)]
  change AdjoinRoot.liftAlgHom (primaryPolynomial p) (secondaryToQuotient p) (quotientVariable p 1) _
    (AdjoinRoot.of _ (algebraMap R (SecondaryRing p) Polynomial.X)) = _
  rw [AdjoinRoot.liftAlgHom_of, secondaryToQuotient_coefficient, Polynomial.aeval_X]

private theorem chartToQuotient_y : chartToQuotient p (chartY p) = quotientVariable p 1 :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

private theorem chartToQuotient_w : chartToQuotient p (chartW p) = quotientVariable p 2 := by
  change AdjoinRoot.liftAlgHom (primaryPolynomial p) (secondaryToQuotient p) (quotientVariable p 1) _
    (AdjoinRoot.of _ (AdjoinRoot.root (secondaryPolynomial p))) = _
  rw [AdjoinRoot.liftAlgHom_of, secondaryToQuotient_root]

/-- The equations used for the pointwise Jacobian define the actual
finite normalized Eisenstein ring. -/
def equationChartEquiv : V p ≃ₐ[ℂ] A p := by
  refine AlgEquiv.ofAlgHom (quotientToChart p) (chartToQuotient p) ?_ ?_
  · apply AdjoinRoot.algHom_ext'
    · apply AdjoinRoot.algHom_ext'
      · apply Polynomial.algHom_ext
        change quotientToChart p (chartToQuotient p (chartT p)) = chartT p
        rw [chartToQuotient_t, quotientToChart_variable]
        rfl
      · change quotientToChart p (chartToQuotient p (chartW p)) = chartW p
        rw [chartToQuotient_w, quotientToChart_variable]
        rfl
    · change quotientToChart p (chartToQuotient p (chartY p)) = chartY p
      rw [chartToQuotient_y, quotientToChart_variable]
      rfl
  · apply Ideal.Quotient.algHom_ext ℂ
    apply MvPolynomial.algHom_ext
    intro i
    change chartToQuotient p (quotientToChart p (quotientVariable p i)) = quotientVariable p i
    rw [quotientToChart_variable]
    fin_cases i
    · exact chartToQuotient_t p
    · exact chartToQuotient_y p
    · exact chartToQuotient_w p

theorem eisensteinAffineRing_smooth (hp : Function.Injective p) :
    Smooth ℂ (EisensteinAffineRing p) := by
  have := finiteEquationAlgebra_smooth p hp
  exact Smooth.of_equiv (equationChartEquiv p)

#print axioms equationChartEquiv
#print axioms eisensteinAffineRing_smooth

end

end Mumford.CyclicEisensteinAffineNormalization
