import MumfordUpstream.GaussianWeierstrassScheme
import MumfordUpstream.GaussianWeierstrassPointQuotient

/-! Compatibility between the affine scheme map and the explicit
Gaussian orbit criterion over the complex numbers. -/

namespace MumfordUpstream.GaussianWeierstrassScheme

open AlgebraicGeometry CategoryTheory Polynomial Mumford.Cubic Mumford.CyclicPeriodField
open Mumford.GaussianInvariantField
open MumfordUpstream.GaussianAuxiliaryCurves MumfordUpstream.CyclicPeriodCompactCurve
open MumfordUpstream.GaussianBoundaryParameter MumfordUpstream.GaussianWeierstrassPointQuotient
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open scoped BigOperators

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 5000

variable (p : IncidenceIndex → ℂ)

private abbrev T := OrderedAffineRing p

/-- The points of the five affine factors read from a native character
of the ordered tensor product. -/
def orderedPointOfCharacter (χ : affineComplexPoints (T p)) : OrderedOpen p := by
  let c (i : Fin 3) :=
    unbranchedCoverAffineHomeomorph .gaussian p (χ.comp (orderedCurveAffineInclusion p i))
  let s := χ (sourceS p)
  let x := χ (sourceEllipticX p)
  let y := χ (sourceEllipticY p)
  let z := χ (↑(sourceOriginalRoot p) : T p)
  have hx : x ≠ 0 := by
    have h := ((ellipticParameterFactor).isUnit.map (ellipticAffineInclusion p)).map χ
    rw [ellipticParameterFactor_val] at h
    exact h.ne_zero
  have he : y ^ 2 = x ^ 3 + x := by
    simpa only [map_pow, map_add, x, y] using congrArg χ (sourceEllipticEquation p)
  have hz : z ^ 4 = s ^ 3 * (s - 1) ^ 3 := by
    simpa only [map_pow, map_mul, map_sub, map_one, z, s] using congrArg χ (sourceOriginalRoot_pow p)
  have hs : s * (s - 1) ≠ 0 := by
    intro hs
    have hn : z ^ 4 ≠ 0 := pow_ne_zero 4 ((sourceOriginalRoot p).isUnit.map χ).ne_zero
    exact hn (by rw [hz, ← mul_pow, hs, zero_pow (by decide : 3 ≠ 0)])
  refine (c, ⟨(x, y), hx, he⟩, ⟨(s, z), ?_, ?_, hz⟩)
  · intro h
    change s = 0 at h
    exact hs (by rw [h, zero_mul])
  · intro h
    change s = 1 at h
    exact hs (by rw [h, sub_self, mul_zero])

private theorem orderedPoint_curve (χ : affineComplexPoints (T p)) (i : Fin 3) :
    ((orderedPointOfCharacter p χ).1 i).val =
      (χ (sourceT p i), χ (↑(sourceCurveRoot p i) : T p)) := by
  let f := χ.comp (orderedCurveAffineInclusion p i)
  change (unbranchedCoverAffineHomeomorph .gaussian p f).val = _
  rw [unbranchedCoverAffineHomeomorph_coordinates]
  apply Prod.ext rfl
  change f (AdjoinRoot.root (unbranchedEquation .gaussian p)) =
    f (↑(unbranchedCoveringUnit .gaussian p) : OrderedCurveRing p)
  rw [unbranchedCoveringUnit_val]

theorem orderedParameter_ofCharacter (χ : affineComplexPoints (T p)) (i : Fin 3) :
    orderedParameter (orderedPointOfCharacter p χ) i = χ (sourceT p i) :=
  congrArg Prod.fst (orderedPoint_curve p χ i)

private theorem eval_rootProductUnit (χ : affineComplexPoints (T p)) :
    χ (↑(rootProductUnit p) : T p) = rootProduct (coveringRoots (orderedPointOfCharacter p χ)) := by
  unfold rootProduct
  rw [Fin.prod_univ_castSucc]
  have hc (i : Fin 3) := congrArg Prod.snd (orderedPoint_curve p χ i)
  simp only [GaussianWeierstrassPointQuotient.coveringRoots, Fin.lastCases_last, Fin.lastCases_castSucc,
    rootProductUnit, Units.val_mul, Units.coe_prod, map_prod, map_mul, hc]
  rfl

private theorem eval_x (χ : affineComplexPoints (T p)) :
    χ (↑(sourceXUnit p) : T p) = (toWeierstrassPoint (orderedPointOfCharacter p χ)).x := by
  rw [sourceXUnit_val, map_mul, map_pow, eval_rootProductUnit]
  rfl

theorem eval_y (χ : affineComplexPoints (T p)) :
    χ (sourceY p) = (toWeierstrassPoint (orderedPointOfCharacter p χ)).y := by
  rw [sourceY, map_mul, map_pow, eval_rootProductUnit]
  rfl

def orderedWeierstrassCoordinates (a : OrderedOpen p) : Fin 5 → ℂ :=
  ![cubicSum (orderedParameter a), cubicPairSum (orderedParameter a),
    cubicProduct (orderedParameter a), (toWeierstrassPoint a).s, (toWeierstrassPoint a).x]

theorem eval_baseCoordinates (χ : affineComplexPoints (T p)) :
    (fun i : Fin 5 => (χ.comp (weierstrassOpenMapAlgHom p)) (openBase p (MvPolynomial.X i))) =
      orderedWeierstrassCoordinates p (orderedPointOfCharacter p χ) := by
  funext i
  have ht (k : Fin 3) : orderedParameter (orderedPointOfCharacter p χ) k = χ (sourceT p k) :=
    congrArg Prod.fst (orderedPoint_curve p χ k)
  change χ (weierstrassOpenMapAlgHom p (openBase p (MvPolynomial.X i))) = _
  rw [congrFun (weierstrassOpenMap_baseCoordinates p) i]
  fin_cases i
  · change χ (sourceT p 0 + sourceT p 1 + sourceT p 2) = cubicSum _
    simp only [cubicSum, map_add, ht]
  · change χ (sourceT p 0 * sourceT p 1 + sourceT p 0 * sourceT p 2 +
      sourceT p 1 * sourceT p 2) = cubicPairSum _
    simp only [cubicPairSum, map_add, map_mul, ht]
  · change χ (sourceT p 0 * sourceT p 1 * sourceT p 2) = cubicProduct _
    simp only [cubicProduct, map_mul, ht]
  · rfl
  · exact eval_x p χ

theorem cubic_eq_formula (t : Fin 3 → ℂ) :
    orderedCubic t = X ^ 3 - C (cubicSum t) * X ^ 2 + C (cubicPairSum t) * X - C (cubicProduct t) := by
  simp only [orderedCubic, Fin.prod_univ_three, cubicSum, cubicPairSum, cubicProduct, map_add, map_mul]
  ring

private theorem chart_equal_of_coordinates_equal (a b : OrderedOpen p)
    (hl : orderedWeierstrassCoordinates p a = orderedWeierstrassCoordinates p b)
    (hy : (toWeierstrassPoint a).y = (toWeierstrassPoint b).y) :
    toWeierstrassPoint a = toWeierstrassPoint b := by
  apply WeierstrassPoint.ext
  · change orderedCubic (orderedParameter a) = orderedCubic (orderedParameter b)
    rw [cubic_eq_formula, cubic_eq_formula]
    have h₀ := congrFun hl 0
    have h₁ := congrFun hl 1
    have h₂ := congrFun hl 2
    simp only [orderedWeierstrassCoordinates, Matrix.cons_val, Matrix.cons_val_zero] at h₀ h₁ h₂
    rw [h₀, h₁, h₂]
  · exact congrFun hl 3
  · exact congrFun hl 4
  · exact hy

private theorem coordinate_equal_of_chart_equal (a b : OrderedOpen p)
    (h : toWeierstrassPoint a = toWeierstrassPoint b) :
    orderedWeierstrassCoordinates p a = orderedWeierstrassCoordinates p b := by
  have hC : orderedCubic (orderedParameter a) = orderedCubic (orderedParameter b) :=
    congrArg WeierstrassPoint.cubic h
  rw [cubic_eq_formula, cubic_eq_formula] at hC
  have h₀ := congrArg (fun q : ℂ[X] => q.coeff 2) hC
  have h₁ := congrArg (fun q : ℂ[X] => q.coeff 1) hC
  have h₂ := congrArg (fun q : ℂ[X] => q.coeff 0) hC
  have h₃ := congrArg WeierstrassPoint.s h
  have h₄ := congrArg WeierstrassPoint.x h
  funext i
  fin_cases i
  · simpa [orderedWeierstrassCoordinates] using h₀
  · simpa [orderedWeierstrassCoordinates] using h₁
  · simpa [orderedWeierstrassCoordinates] using h₂
  · exact h₃
  · exact h₄

/-- Equality of maps from the chart is detected on its five base
coordinates and the Weierstrass root. -/
theorem targetCharacter_ext {D : Type*} [CommRing D] [Algebra ℂ D]
    {a b : WeierstrassOpenRing p →ₐ[ℂ] D}
    (hBase : ∀ i : Fin 5, a (openBase p (MvPolynomial.X i)) = b (openBase p (MvPolynomial.X i)))
    (hRoot : a (openRoot p) = b (openRoot p)) : a = b := by
  apply AlgHom.coe_ringHom_injective
  apply IsLocalization.ringHom_ext (Submonoid.powers (weierstrassDenominator p))
  apply AdjoinRoot.ringHom_ext
  · let f := a.comp ((Algebra.algHom ℂ (WeierstrassRing p) (WeierstrassOpenRing p)).comp
      (AdjoinRoot.ofAlgHom ℂ (weierstrassEquation p)))
    let g := b.comp ((Algebra.algHom ℂ (WeierstrassRing p) (WeierstrassOpenRing p)).comp
      (AdjoinRoot.ofAlgHom ℂ (weierstrassEquation p)))
    change f.toRingHom = g.toRingHom
    apply congrArg AlgHom.toRingHom
    apply MvPolynomial.algHom_ext
    exact hBase
  · exact hRoot

/-- The pullback on affine complex points identifies the fibres of the
scheme morphism with the stated Gaussian orbits, at repeated roots as well. -/
theorem weierstrassOpenMap_character_eq_iff (a b : affineComplexPoints (T p)) :
    a.comp (weierstrassOpenMapAlgHom p) = b.comp (weierstrassOpenMapAlgHom p) ↔
      SameOrbit (orderedPointOfCharacter p a) (orderedPointOfCharacter p b) := by
  rw [← toWeierstrassPoint_eq_iff]
  constructor
  · intro h
    apply chart_equal_of_coordinates_equal p
    · rw [← eval_baseCoordinates, ← eval_baseCoordinates, h]
    · have he := DFunLike.congr_fun h (openRoot p)
      simpa only [AlgHom.comp_apply, weierstrassOpenMap_root, eval_y] using he
  · intro h
    apply targetCharacter_ext p
    · intro i
      have ha := congrFun (eval_baseCoordinates p a) i
      have hb := congrFun (eval_baseCoordinates p b) i
      exact ha.trans ((congrFun (coordinate_equal_of_chart_equal p _ _ h) i).trans hb.symm)
    · simp only [AlgHom.comp_apply, weierstrassOpenMap_root, eval_y]
      exact congrArg WeierstrassPoint.y h

theorem gaussianWeierstrassOpenMap_complexPoint_eq_iff
    (a b : schemeComplexPoints (affineSchemeOver ℂ (T p))) :
    schemeComplexPoints.map (gaussianWeierstrassOpenMap p) a =
        schemeComplexPoints.map (gaussianWeierstrassOpenMap p) b ↔
      SameOrbit (orderedPointOfCharacter p ((affineSchemePointEquiv _).symm a))
        (orderedPointOfCharacter p ((affineSchemePointEquiv _).symm b)) := by
  obtain ⟨a, rfl⟩ := (affineSchemePointEquiv (T p)).surjective a
  obtain ⟨b, rfl⟩ := (affineSchemePointEquiv (T p)).surjective b
  simp only [Equiv.symm_apply_apply]
  change affineSchemePointEquiv _ a ≫ gaussianWeierstrassOpenMap p =
    affineSchemePointEquiv _ b ≫ gaussianWeierstrassOpenMap p ↔ _
  rw [gaussianWeierstrassOpenMap, ← affineSchemePointEquiv_comap,
    ← affineSchemePointEquiv_comap, (affineSchemePointEquiv _).injective.eq_iff]
  exact weierstrassOpenMap_character_eq_iff p a b

#print axioms gaussianWeierstrassOpenMap_complexPoint_eq_iff

end

end MumfordUpstream.GaussianWeierstrassScheme
