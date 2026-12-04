import MumfordUpstream.GaussianOrderedAffineCharacters
import MumfordUpstream.GaussianWeierstrassIntegralTarget
import MumfordUpstream.GaussianWeierstrassFinite

/-! The finite Gaussian morphism is surjective onto the actual affine
Weierstrass scheme. -/

namespace MumfordUpstream.GaussianWeierstrassScheme

open AlgebraicGeometry CategoryTheory Polynomial
open Mumford.Cubic Mumford.GaussianInvariantField
open MumfordUpstream.GaussianAuxiliaryCurves MumfordUpstream.GaussianWeierstrassPointQuotient
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open scoped BigOperators

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 5000

private abbrev A := OrderedAffineRing
private abbrev B := WeierstrassOpenRing
private abbrev R := WeierstrassBase

variable (p : IncidenceIndex → ℂ)

private def baseCharacter (χ : affineComplexPoints (B p)) : R →ₐ[ℂ] ℂ :=
  χ.comp ((Algebra.algHom ℂ (WeierstrassRing p) (B p)).comp (AdjoinRoot.ofAlgHom ℂ (weierstrassEquation p)))

private def coeff (χ : affineComplexPoints (B p)) (i : Fin 5) : ℂ :=
  baseCharacter p χ (MvPolynomial.X i)

private def cubic (χ : affineComplexPoints (B p)) : ℂ[X] :=
  X ^ 3 - C (coeff p χ 0) * X ^ 2 + C (coeff p χ 1) * X - C (coeff p χ 2)

private theorem baseCharacter_incidence (χ : affineComplexPoints (B p)) (z : ℂ) :
    baseCharacter p χ (incidence z) = (cubic p χ).eval z := by
  change baseCharacter p χ (MvPolynomial.C z ^ 3 -
    MvPolynomial.X 0 * MvPolynomial.C z ^ 2 + MvPolynomial.X 1 * MvPolynomial.C z -
      MvPolynomial.X 2) = _
  simp only [cubic, eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C,
    map_add, map_sub, map_mul, map_pow]
  change baseCharacter p χ (algebraMap ℂ R z) ^ 3 -
      coeff p χ 0 * baseCharacter p χ (algebraMap ℂ R z) ^ 2 +
      coeff p χ 1 * baseCharacter p χ (algebraMap ℂ R z) - coeff p χ 2 = _
  rw [AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]

private theorem baseCharacter_incidenceProduct (χ : affineComplexPoints (B p)) :
    baseCharacter p χ (incidenceProduct p) = ∏ j, (cubic p χ).eval (p j) := by
  simp only [incidenceProduct, map_prod, baseCharacter_incidence]

private theorem openRoot_equation :
    openRoot p ^ 2 = openBase p (MvPolynomial.X 4 ^ 3 +
      (incidenceProduct p * (MvPolynomial.X 3 ^ 3 * (MvPolynomial.X 3 - 1) ^ 3)) * MvPolynomial.X 4) := by
  let d : R := MvPolynomial.X 4 ^ 3 +
    (incidenceProduct p * (MvPolynomial.X 3 ^ 3 * (MvPolynomial.X 3 - 1) ^ 3)) * MvPolynomial.X 4
  have h : AdjoinRoot.mk (weierstrassEquation p) (X ^ 2 - C d) = 0 := AdjoinRoot.mk_self
  rw [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, sub_eq_zero] at h
  let f := algebraMap (WeierstrassRing p) (B p)
  have he := congrArg f h
  rw [map_pow] at he
  exact he

def characterPoint (χ : affineComplexPoints (B p)) : BranchFreeWeierstrass p := by
  let y := χ (openRoot p)
  let c := cubic p χ
  let x := coeff p χ 4
  let s := coeff p χ 3
  have he : y ^ 2 = x ^ 3 + ((∏ j, c.eval (p j)) * (s ^ 3 * (s - 1) ^ 3)) * x := by
    have h := congrArg χ (openRoot_equation p)
    change χ (openRoot p ^ 2) = baseCharacter p χ (MvPolynomial.X 4 ^ 3 +
      (incidenceProduct p * (MvPolynomial.X 3 ^ 3 * (MvPolynomial.X 3 - 1) ^ 3)) * MvPolynomial.X 4) at h
    simpa only [map_pow, map_add, map_mul, map_sub, map_one, baseCharacter_incidenceProduct, y, c, x, s, coeff]
      using h
  have hu : (∏ j, c.eval (p j)) * (s * (s - 1)) * x ≠ 0 := by
    have h := (IsLocalization.Away.algebraMap_isUnit (S := B p) (weierstrassDenominator p)).map χ
    change IsUnit (baseCharacter p χ (incidenceProduct p * (MvPolynomial.X 3 *
      (MvPolynomial.X 3 - 1)) * MvPolynomial.X 4)) at h
    simpa only [map_pow, map_mul, map_sub, map_one, baseCharacter_incidenceProduct, c, x, s, coeff] using h.ne_zero
  have hProd : (∏ j, c.eval (p j)) ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hu)
  have hs : s * (s - 1) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hu)
  have hm : c.Monic := by
    change (X ^ 3 - C (coeff p χ 0) * X ^ 2 + C (coeff p χ 1) * X - C (coeff p χ 2)).Monic
    rw [show X ^ 3 - C (coeff p χ 0) * X ^ 2 + C (coeff p χ 1) * X - C (coeff p χ 2) =
      X ^ 3 - (C (coeff p χ 0) * X ^ 2 - C (coeff p χ 1) * X + C (coeff p χ 2)) by ring]
    exact monic_X_pow_sub (by compute_degree!)
  have hd : c.natDegree = 3 := by
    dsimp only [c, cubic]
    compute_degree!
  exact ⟨⟨c, s, x, y, he⟩, hm, hd, fun j => Finset.prod_ne_zero_iff.mp hProd j (Finset.mem_univ _),
    left_ne_zero_of_mul hs, sub_ne_zero.mp (right_ne_zero_of_mul hs), right_ne_zero_of_mul hu⟩

theorem characterPoint_incidence (χ : affineComplexPoints (B p)) (z : ℂ) :
    χ (openBase p (incidence z)) = (characterPoint p χ).val.cubic.eval z :=
  baseCharacter_incidence p χ z

theorem characterPoint_s (χ : affineComplexPoints (B p)) :
    (characterPoint p χ).val.s = χ (openBase p (MvPolynomial.X 3)) := rfl

theorem characterPoint_x (χ : affineComplexPoints (B p)) :
    (characterPoint p χ).val.x = χ (openBase p (MvPolynomial.X 4)) := rfl

theorem characterPoint_y (χ : affineComplexPoints (B p)) :
    (characterPoint p χ).val.y = χ (openRoot p) := rfl

theorem weierstrassOpenMap_character_surjective : Function.Surjective
    (fun χ : affineComplexPoints (A p) => χ.comp (weierstrassOpenMapAlgHom p)) := by
  intro χ
  obtain ⟨u, hu⟩ := toBranchFreeWeierstrass_surjective (characterPoint p χ)
  obtain ⟨φ, hφ⟩ := orderedPointOfCharacter_surjective p u
  have hC : toWeierstrassPoint u = (characterPoint p χ).val := congrArg Subtype.val hu
  have hc : orderedCubic (orderedParameter u) = cubic p χ := congrArg WeierstrassPoint.cubic hC
  rw [cubic_eq_formula] at hc
  have h₀ := congrArg (fun q : ℂ[X] => q.coeff 2) hc
  have h₁ := congrArg (fun q : ℂ[X] => q.coeff 1) hc
  have h₂ := congrArg (fun q : ℂ[X] => q.coeff 0) hc
  have h₃ : (toWeierstrassPoint u).s = coeff p χ 3 := congrArg WeierstrassPoint.s hC
  have h₄ : (toWeierstrassPoint u).x = coeff p χ 4 := congrArg WeierstrassPoint.x hC
  refine ⟨φ, targetCharacter_ext p ?_ ?_⟩
  · intro i
    have h := congrFun (eval_baseCoordinates p φ) i
    rw [hφ] at h
    change (φ.comp (weierstrassOpenMapAlgHom p)) (openBase p (MvPolynomial.X i)) = coeff p χ i
    rw [h]
    fin_cases i
    · change cubicSum (orderedParameter u) = coeff p χ 0
      simpa [cubic] using h₀
    · change cubicPairSum (orderedParameter u) = coeff p χ 1
      simpa [cubic] using h₁
    · change cubicProduct (orderedParameter u) = coeff p χ 2
      simpa [cubic] using h₂
    · exact h₃
    · exact h₄
  · simp only [AlgHom.comp_apply, weierstrassOpenMap_root, eval_y, hφ]
    exact congrArg WeierstrassPoint.y hC

theorem gaussianWeierstrassOpenMap_complexPoint_surjective :
    Function.Surjective (schemeComplexPoints.map (gaussianWeierstrassOpenMap p)) := by
  intro χ
  obtain ⟨φ, rfl⟩ := (affineSchemePointEquiv (B p)).surjective χ
  obtain ⟨ψ, hψ⟩ := weierstrassOpenMap_character_surjective p φ
  refine ⟨affineSchemePointEquiv (A p) ψ, ?_⟩
  change affineSchemePointEquiv _ ψ ≫ gaussianWeierstrassOpenMap p = affineSchemePointEquiv _ φ
  rw [gaussianWeierstrassOpenMap, ← affineSchemePointEquiv_comap]
  exact congrArg (affineSchemePointEquiv (B p)) hψ

#print axioms gaussianWeierstrassOpenMap_complexPoint_surjective

end

end MumfordUpstream.GaussianWeierstrassScheme
