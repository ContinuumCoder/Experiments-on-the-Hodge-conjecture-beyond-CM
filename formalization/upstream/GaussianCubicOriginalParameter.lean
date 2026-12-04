import MumfordUpstream.GaussianOriginalCompactFibre
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! Every nonzero complex value of the original parameter is compared
with the cubic at the square of that value. -/

namespace MumfordUpstream.GaussianCompactCubicChart

open Polynomial AlgebraicGeometry CategoryTheory
open MumfordUpstream.CyclicPeriodCompactCurve MumfordUpstream.GaussianWeierstrassScheme
open MumfordUpstream.GaussianAuxiliaryCurves
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000

theorem rootCubicParameter_eq_original_sq (r : RootParameterCharacter) :
    rootCubicParameter r = (rootOriginalCharacter r puncturedParameterCoordinate) ^ 2 := by
  rw [rootOriginalCharacter_parameter]
  let z : ℂ := r (AdjoinRoot.root puncturedSquareRootPolynomial)
  change z ^ (2 * 2 : ℕ) = (z ^ 2) ^ 2
  exact pow_mul z 2 2

private def finiteUnitCharacter (c : ℂ) (hc : c ≠ 0) : ParameterUnitRing →ₐ[ℂ] ℂ :=
  unitParameterAlgHom (Units.mk0 c hc)

private theorem finiteUnitCharacter_parameter (c : ℂ) (hc : c ≠ 0) :
    finiteUnitCharacter c hc puncturedParameterCoordinate = c := by
  unfold finiteUnitCharacter puncturedParameterCoordinate unitParameterAlgHom
  rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
  exact Polynomial.aeval_X _

/-- The square-root base change has a point over every nonzero value of
the original parameter. The checked compact comparison at this root
uses the parameter `c ^ 2` in the reference cubic. -/
theorem exists_rootParameterCharacter_of_ne_zero (c : ℂ) (hc : c ≠ 0) :
    ∃ r : RootParameterCharacter, rootOriginalCharacter r puncturedParameterCoordinate = c ∧
      rootCubicParameter r = c ^ 2 := by
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq c (by decide : 0 < 2)
  let φ := finiteUnitCharacter c hc
  have h : puncturedSquareRootPolynomial.eval₂ φ.toRingHom z = 0 := by
    rw [puncturedSquareRootPolynomial,eval₂_sub,eval₂_pow,eval₂_X,eval₂_C,sub_eq_zero]
    exact hz.trans (finiteUnitCharacter_parameter c hc).symm
  let ψ : RootParameterCharacter := AdjoinRoot.liftAlgHom puncturedSquareRootPolynomial φ z h
  have hParam : rootOriginalCharacter ψ puncturedParameterCoordinate = c := by
    change ψ (AdjoinRoot.of puncturedSquareRootPolynomial puncturedParameterCoordinate) = c
    exact (AdjoinRoot.liftAlgHom_of _ _ _ _ _).trans (finiteUnitCharacter_parameter c hc)
  exact ⟨ψ,hParam,(rootCubicParameter_eq_original_sq ψ).trans (congrArg (· ^ 2) hParam)⟩

theorem gaussianOriginalParameterPoint_eq_finite (r : RootParameterCharacter) :
    gaussianOriginalParameterPoint r =
      (finiteParameterPoint (rootOriginalCharacter r puncturedParameterCoordinate)).left := by
  let φ := rootOriginalCharacter r
  let k : ℂ[X] →ₐ[ℂ] ParameterUnitRing := Algebra.algHom ℂ _ _
  have he : φ.comp k = (Polynomial.aeval (φ puncturedParameterCoordinate) : ℂ[X] →ₐ[ℂ] ℂ) := by
    apply Polynomial.algHom_ext
    rw [AlgHom.comp_apply,Polynomial.aeval_X]
    rfl
  unfold gaussianOriginalParameterPoint parameterUnitChartOver finiteParameterPoint
  change Spec.map (CommRingCat.ofHom φ.toRingHom) ≫
      Spec.map (CommRingCat.ofHom k.toRingHom) ≫ finiteParameterChartOver.left =
    Spec.map (CommRingCat.ofHom (Polynomial.aeval (φ puncturedParameterCoordinate) :
      ℂ[X] →ₐ[ℂ] ℂ).toRingHom) ≫ finiteParameterChartOver.left
  rw [← Category.assoc, ← Spec.map_comp]
  have h : CommRingCat.ofHom k.toRingHom ≫ CommRingCat.ofHom φ.toRingHom =
      CommRingCat.ofHom (Polynomial.aeval (φ puncturedParameterCoordinate) :
        ℂ[X] →ₐ[ℂ] ℂ).toRingHom :=
    congrArg (fun f : ℂ[X] →ₐ[ℂ] ℂ => CommRingCat.ofHom f.toRingHom) he
  rw [h]

#print axioms exists_rootParameterCharacter_of_ne_zero
#print axioms gaussianOriginalParameterPoint_eq_finite

end
end MumfordUpstream.GaussianCompactCubicChart
