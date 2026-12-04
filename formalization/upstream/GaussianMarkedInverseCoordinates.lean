import MumfordUpstream.GaussianMarkedCubicRootAffine

/-! Recover the actual Gaussian regular generators from the marked cubic
coordinate ring over the common square-root parameter. -/

namespace MumfordUpstream.GaussianCompactCubicChart

open Polynomial Mumford.Cubic Mumford.CubicPlaneConfiguration
open Mumford.GaussianCubicInfinityChart
open MumfordUpstream.GaussianWeierstrassPointQuotient MumfordUpstream.GaussianWeierstrassScheme

noncomputable section

set_option maxHeartbeats 520000

variable (p : IncidenceIndex → ℂ)

private abbrev R := MarkedRootCubicRing p
private abbrev W := WeierstrassOpenRing p
private abbrev T := GaussianSqrtRing p
private abbrev U := MarkedAlgebraicCubicChartRing p
private abbrev S := AlgebraicCubicChartRing p
private abbrev β := algebraMap (W p) (T p)
private abbrev J := Ideal.Quotient.mkₐ ℂ (Ideal.span {algebraicCubicChartEquation p})

private def recoveredCubic : (R p)[X] := (markedMonicCubic p).map (algebraMap (U p) (R p))
private abbrev recoveredScale : R p := algebraMap (U p) (R p) (markedCubicScale p)
private abbrev surfaceParameter : R p := markedRootCubicCoordinate p 3
private abbrev rootParameter : R p := markedRootCubicRoot p

private def recoveredDenominator : R p :=
  (∏ j : Fin 4, (recoveredCubic p).eval (algebraMap ℂ (R p) (p (.inl j)))) *
    (surfaceParameter p) ^ 2 * (surfaceParameter p - 1)

/-- Regular preimages of the five variables of the original affine model. -/
def recoveredGaussianBaseCoordinates : Fin 5 → R p :=
  ![-(recoveredCubic p).coeff 2, (recoveredCubic p).coeff 1, -(recoveredCubic p).coeff 0,
    surfaceParameter p, (rootParameter p) ^ 2 * recoveredDenominator p]

/-- The original Gaussian ordinate is recovered by multiplying by the
regular normalization factors. -/
def recoveredGaussianOrdinate : R p :=
  markedRootCubicCoordinate p 4 * (recoveredDenominator p * rootParameter p *
    (surfaceParameter p * (surfaceParameter p - 1)) * (recoveredScale p) ^ 2)

variable (hp : Function.Injective p)
    (h₀ : (branchPlaneRows p).entries 0 2 ≠ 0) (h₁ : (branchPlaneRows p).entries 1 2 ≠ 0)
    (hdet : determinantRatio (branchPlaneRows p) ≠ 0)

private abbrev γ := gaussianMarkedRootCubicAlgHom p hp h₀ h₁ hdet

private theorem eval_recoveredCubic_and_scale (χ : rootChar p) :
    let η := χ.comp (γ p hp h₀ h₁ hdet)
    let w := characterPoint p (originalChar p χ)
    (recoveredCubic p).map η.toRingHom = w.val.cubic ∧
      η (recoveredScale p) = w.val.cubic.eval (p (.inl 0)) / (w.val.s - 1) := by
  let η := χ.comp (γ p hp h₀ h₁ hdet)
  let α := η.comp (Algebra.algHom ℂ (U p) (R p))
  let θ := α.comp (Algebra.algHom ℂ (S p) (U p))
  let w := characterPoint p (originalChar p χ)
  let a := w.val.cubic.eval (p (.inl 0)) / (w.val.s - 1)
  let z (j : Fin 6) := θ (J p (MvPolynomial.X j))
  have hz (j : Fin 6) : z j = χ (affineCubicCoordinates p j) :=
    congrArg χ (gaussianMarkedRootCubicAlgHom_coordinate p hp h₀ h₁ hdet j)
  have hc := eval_affineCubicCoordinates p χ
  dsimp only at hc
  have hK : z 0 = cubicBaseCoordinate w := (hz 0).trans (congrFun hc 0)
  have hB : z 1 = cubicLinearCoordinate w := (hz 1).trans (congrFun hc 1)
  have hF : z 2 = cubicFibreCoordinate w := (hz 2).trans (congrFun hc 2)
  have hS : z 3 = w.val.s := (hz 3).trans (congrFun hc 3)
  let F := Lagrange.interpolate Finset.univ (p ∘ Sum.inl)
    (infinityIncidence (branchPlaneRows p) (z 0) (z 1) (z 2) (z 3))
  have hInterp : F = C a⁻¹ * w.val.cubic := by
    unfold F
    rw [hK, hB, hF, hS]
    exact recoveredChartInterpolation hp hdet w
  have hA : a ≠ 0 := div_ne_zero (w.property.2.2.1 (.inl 0))
    (sub_ne_zero.mpr w.property.2.2.2.2.1)
  have h3 : w.val.cubic.coeff 3 = 1 := by
    rw [← w.property.2.1]
    exact w.property.1.coeff_natDegree
  have hMonic := eval_markedMonicCubic p α
  change (markedMonicCubic p).map α.toRingHom = C (F.coeff 3)⁻¹ * F ∧
    α (markedCubicScale p) = (F.coeff 3)⁻¹ at hMonic
  rw [hInterp, coeff_C_mul, h3, mul_one, inv_inv] at hMonic
  change (recoveredCubic p).map η.toRingHom = _ ∧ α (markedCubicScale p) = a
  refine ⟨?_, hMonic.2⟩
  rw [recoveredCubic, Polynomial.map_map]
  change (markedMonicCubic p).map α.toRingHom = _
  rw [hMonic.1, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hA, map_one, one_mul]

private theorem native_eq_of_character_eq {a b : T p}
    (h : ∀ χ : rootChar p, χ a = χ b) : a = b := by
  let : IsReduced (T p) := sqrtRing_reduced p
  let : Algebra.FiniteType ℂ (T p) := gaussianSqrtRing_finiteType p
  apply sub_eq_zero.mp
  apply MumfordUpstream.ComplexCharacterDetection.eq_zero_of_all_algebraHom (K := ℂ)
  intro χ
  rw [map_sub, h χ, sub_self]

private theorem eval_recoveredDenominator (χ : rootChar p) :
    let η := χ.comp (γ p hp h₀ h₁ hdet)
    let w := characterPoint p (originalChar p χ)
    η (recoveredDenominator p) = (∏ j : Fin 4, w.val.cubic.eval (p (.inl j))) *
      w.val.s ^ 2 * (w.val.s - 1) := by
  let η := χ.comp (γ p hp h₀ h₁ hdet)
  let w := characterPoint p (originalChar p χ)
  have hs : η (surfaceParameter p) = w.val.s := by
    change χ (γ p hp h₀ h₁ hdet (markedRootCubicCoordinate p 3)) = _
    rw [gaussianMarkedRootCubicAlgHom_coordinate]
    exact congrFun (eval_affineCubicCoordinates p χ) 3
  have hEval (j : Fin 4) : η ((recoveredCubic p).eval (algebraMap ℂ (R p) (p (.inl j)))) =
      w.val.cubic.eval (p (.inl j)) := by
    have h := (eval_recoveredCubic_and_scale p hp h₀ h₁ hdet χ).1
    let z := p (.inl j)
    calc
      _ = (recoveredCubic p).eval₂ η.toRingHom (η (algebraMap ℂ (R p) z)) :=
        (Polynomial.eval₂_hom _ _).symm
      _ = ((recoveredCubic p).map η.toRingHom).eval z := by
        rw [Polynomial.eval_map, η.commutes, Algebra.algebraMap_self, RingHom.id_apply]
      _ = _ := congrArg (Polynomial.eval z) h
  change η (recoveredDenominator p) = _
  simp only [recoveredDenominator, map_mul, map_pow, map_sub, map_one, map_prod, hEval, hs]
  rfl

theorem recoveredGaussianBaseCoordinates_map (j : Fin 5) :
    γ p hp h₀ h₁ hdet (recoveredGaussianBaseCoordinates p j) = β p (openBase p (MvPolynomial.X j)) := by
  apply native_eq_of_character_eq p
  intro χ
  let w := characterPoint p (originalChar p χ)
  let η := χ.comp (γ p hp h₀ h₁ hdet)
  have hC := (eval_recoveredCubic_and_scale p hp h₀ h₁ hdet χ).1
  have hCoeff (n : ℕ) : η ((recoveredCubic p).coeff n) = w.val.cubic.coeff n := by
    have h := congrArg (fun F : ℂ[X] => F.coeff n) hC
    rwa [Polynomial.coeff_map] at h
  change η (recoveredGaussianBaseCoordinates p j) = originalChar p χ (openBase p (MvPolynomial.X j))
  obtain ⟨hc₂, hc₁, hc₀⟩ := characterPoint_cubic_coefficients p (originalChar p χ)
  change w.val.cubic.coeff 2 = -(originalChar p χ) (openBase p (MvPolynomial.X 0)) at hc₂
  change w.val.cubic.coeff 1 = (originalChar p χ) (openBase p (MvPolynomial.X 1)) at hc₁
  change w.val.cubic.coeff 0 = -(originalChar p χ) (openBase p (MvPolynomial.X 2)) at hc₀
  fin_cases j
  · change η (-(recoveredCubic p).coeff 2) = _
    rw [map_neg, hCoeff, hc₂, neg_neg]
    rfl
  · change η ((recoveredCubic p).coeff 1) = _
    rw [hCoeff, hc₁]
    rfl
  · change η (-(recoveredCubic p).coeff 0) = _
    rw [map_neg, hCoeff, hc₀, neg_neg]
    rfl
  · change χ (γ p hp h₀ h₁ hdet (markedRootCubicCoordinate p 3)) = _
    rw [gaussianMarkedRootCubicAlgHom_coordinate]
    rfl
  · change η ((rootParameter p) ^ 2 * recoveredDenominator p) = w.val.x
    rw [map_mul, map_pow, eval_recoveredDenominator p hp h₀ h₁ hdet]
    have hr : η (rootParameter p) = chosenRoot p χ := by
      change χ (γ p hp h₀ h₁ hdet (markedRootCubicRoot p)) = _
      rw [gaussianMarkedRootCubicAlgHom_root]
    rw [hr, chosenRoot_sq p χ]
    have hD : (∏ j : Fin 4, w.val.cubic.eval (p (.inl j))) * w.val.s ^ 2 * (w.val.s - 1) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun j _ => w.property.2.2.1 (.inl j)))
        (pow_ne_zero _ w.property.2.2.2.1)) (sub_ne_zero.mpr w.property.2.2.2.2.1)
    exact div_mul_cancel₀ _ hD

theorem recoveredGaussianOrdinate_map :
    γ p hp h₀ h₁ hdet (recoveredGaussianOrdinate p) = β p (openRoot p) := by
  apply native_eq_of_character_eq p
  intro χ
  let w := characterPoint p (originalChar p χ)
  let η := χ.comp (γ p hp h₀ h₁ hdet)
  let d := (∏ j : Fin 4, w.val.cubic.eval (p (.inl j))) * w.val.s ^ 2 * (w.val.s - 1)
  let a := w.val.cubic.eval (p (.inl 0)) / (w.val.s - 1)
  have hc := eval_affineCubicCoordinates p χ
  dsimp only at hc
  have hz : η (markedRootCubicCoordinate p 4) = cubicCoveringCoordinate w (chosenRoot p χ) :=
    (congrArg χ (gaussianMarkedRootCubicAlgHom_coordinate p hp h₀ h₁ hdet 4)).trans (congrFun hc 4)
  have hs : η (surfaceParameter p) = w.val.s :=
    (congrArg χ (gaussianMarkedRootCubicAlgHom_coordinate p hp h₀ h₁ hdet 3)).trans (congrFun hc 3)
  have hr : η (rootParameter p) = chosenRoot p χ := by
    change χ (γ p hp h₀ h₁ hdet (markedRootCubicRoot p)) = _
    rw [gaussianMarkedRootCubicAlgHom_root]
  have ha : η (recoveredScale p) = a := (eval_recoveredCubic_and_scale p hp h₀ h₁ hdet χ).2
  have hd : d ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun j _ => w.property.2.2.1 (.inl j)))
      (pow_ne_zero _ w.property.2.2.2.1)) (sub_ne_zero.mpr w.property.2.2.2.2.1)
  have hu : chosenRoot p χ ≠ 0 := by
    intro h
    exact originalParameterValue_ne_zero w ((chosenRoot_sq p χ).symm.trans (by rw [h]; simp))
  have ha₀ : a ≠ 0 := div_ne_zero (w.property.2.2.1 (.inl 0)) (sub_ne_zero.mpr w.property.2.2.2.2.1)
  have hDen : η (recoveredDenominator p) = d := eval_recoveredDenominator p hp h₀ h₁ hdet χ
  change η (recoveredGaussianOrdinate p) = w.val.y
  simp only [recoveredGaussianOrdinate, map_mul, map_sub, map_pow, map_one, hz, hs, hr, ha,
    hDen]
  change w.val.y / (d * chosenRoot p χ * (w.val.s * (w.val.s - 1)) * a ^ 2) * _ = _
  exact div_mul_cancel₀ _ (mul_ne_zero (mul_ne_zero (mul_ne_zero hd hu)
    (mul_ne_zero w.property.2.2.2.1 (sub_ne_zero.mpr w.property.2.2.2.2.1))) (pow_ne_zero _ ha₀))

#print axioms recoveredGaussianBaseCoordinates_map
#print axioms recoveredGaussianOrdinate_map

end

end MumfordUpstream.GaussianCompactCubicChart
