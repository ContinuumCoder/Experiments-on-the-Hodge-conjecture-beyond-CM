import MumfordUpstream.GaussianCubicParameterElimination

/-! Solving for the auxiliary parameter gives a square-zero lifting
argument on the marked affine cubic chart. -/

namespace MumfordUpstream.GaussianCompactCubicChart

open AlgebraicGeometry CategoryTheory Mumford.Cubic
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

variable (p : IncidenceIndex → ℂ)

private abbrev P := MvPolynomial (Fin 6) ℂ
private abbrev S := AlgebraicCubicChartRing p
private abbrev U := MarkedAlgebraicCubicChartRing p
private abbrev I₀ := Ideal.span {algebraicCubicChartEquation p}
private abbrev J := Ideal.Quotient.mkₐ ℂ (I₀ p)
private abbrev loc := Algebra.algHom ℂ (S p) (U p)

private theorem markedCubicChart_formallySmooth (hp : Function.Injective p) :
    Algebra.FormallySmooth ℂ (U p) := by
  apply Algebra.FormallySmooth.iff_comp_surjective.mpr
  intro A _ _ I hI f
  let Q := Ideal.Quotient.mkₐ ℂ I
  have hnil : IsNilpotent I := ⟨2, hI⟩
  have hQ (z : A ⧸ I) : ∃ a, Q a = z := Ideal.Quotient.mk_surjective z
  choose a ha using fun j : Fin 6 => hQ (f (loc p (J p (MvPolynomial.X j))))
  let e := MvPolynomial.aeval a (algebraicCubicChartEquation p)
  let b := MvPolynomial.aeval a (cubicParameterCoefficient p)
  have heval : Q.comp (MvPolynomial.aeval a) = (f.comp (loc p)).comp (J p) := by
    apply MvPolynomial.algHom_ext
    intro j
    simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, ha]
  have he : Q e = 0 := by
    change (Q.comp (MvPolynomial.aeval a)) (algebraicCubicChartEquation p) = 0
    rw [heval]
    have hz : J p (algebraicCubicChartEquation p) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
    change f (loc p (J p (algebraicCubicChartEquation p))) = 0
    rw [hz, map_zero, map_zero]
  have hb : IsUnit b := hnil.isUnit_quotient_mk_iff.mp (by
    change IsUnit ((Q.comp (MvPolynomial.aeval a)) (cubicParameterCoefficient p))
    rw [heval]
    exact (cubicParameterCoefficient_isUnit p hp).map f)
  let d := e * (↑hb.unit⁻¹ : A)
  let a' := Function.update a 5 (a 5 + d)
  have hd : Q d = 0 := by dsimp only [d]; rw [map_mul, he, zero_mul]
  have hrel : MvPolynomial.aeval a' (algebraicCubicChartEquation p) = 0 := by
    rw [show a' = Function.update a 5 (a 5 + d) from rfl, cubicChartEquation_update_parameter]
    change e - (e * (↑hb.unit⁻¹ : A)) * b = 0
    have hInv : (↑hb.unit⁻¹ : A) * b = 1 := (mul_comm _ _).trans hb.mul_val_inv
    rw [mul_assoc, hInv, mul_one, sub_self]
  let g : S p →ₐ[ℂ] A := Ideal.Quotient.liftₐ _ (MvPolynomial.aeval a') (by
    change I₀ p ≤ RingHom.ker (MvPolynomial.aeval a').toRingHom
    rw [Ideal.span_singleton_le_iff_mem]
    exact hrel)
  have hg : Q.comp g = f.comp (loc p) := by
    have hBase : (Q.comp g).comp (J p) = (f.comp (loc p)).comp (J p) := by
      apply MvPolynomial.algHom_ext
      intro j
      change Q (MvPolynomial.aeval a' (MvPolynomial.X j)) = _
      rw [MvPolynomial.aeval_X]
      by_cases hj : j = 5
      · subst j
        change Q (Function.update a 5 (a 5 + d) 5) = _
        rw [Function.update_self, map_add, hd, add_zero]
        exact ha 5
      · change Q (Function.update a 5 (a 5 + d) j) = _
        rw [Function.update_of_ne hj]
        exact ha j
    apply AlgHom.ext
    intro z
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact DFunLike.congr_fun hBase r
  have hu : IsUnit (g (markedCubicDenominator p)) := hnil.isUnit_quotient_mk_iff.mp (by
    change IsUnit ((Q.comp g) (markedCubicDenominator p))
    rw [hg]
    exact (IsLocalization.Away.algebraMap_isUnit (S := U p) (markedCubicDenominator p)).map f)
  let g' : U p →ₐ[ℂ] A := IsLocalization.Away.liftAlgHom _ hu
  refine ⟨g', ?_⟩
  apply AlgHom.coe_ringHom_injective
  apply IsLocalization.ringHom_ext (Submonoid.powers (markedCubicDenominator p))
  apply RingHom.ext
  intro z
  change Q (g' (loc p z)) = f (loc p z)
  have hh : g' (loc p z) = g z := by
    change (IsLocalization.Away.liftAlgHom (markedCubicDenominator p) hu)
      (algebraMap (S p) (U p) z) = g z
    rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
    rfl
  rw [hh]
  exact DFunLike.congr_fun hg z

/-- The actual marked affine cubic chart is smooth over the complex
base, including at zero values of the auxiliary parameter. -/
theorem markedCubicChart_smooth (hp : Function.Injective p) :
    Smooth (affineSchemeOver ℂ (U p)).hom := by
  let : Algebra.FormallySmooth ℂ (U p) := markedCubicChart_formallySmooth p hp
  let : Algebra.FiniteType ℂ (U p) := markedCubicChart_finiteType p
  let : Algebra.FinitePresentation ℂ (U p) := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  let : Algebra.Smooth ℂ (U p) := ⟨inferInstance, inferInstance⟩
  change Smooth (Spec.map (CommRingCat.ofHom (algebraMap ℂ (U p))))
  exact (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr (RingHom.smooth_algebraMap.mpr inferInstance)

#print axioms markedCubicChart_smooth

end

end MumfordUpstream.GaussianCompactCubicChart
