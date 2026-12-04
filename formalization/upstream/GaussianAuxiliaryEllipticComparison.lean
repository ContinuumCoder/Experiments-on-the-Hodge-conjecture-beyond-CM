import MumfordUpstream.GaussianAuxiliaryCurves

/-! An explicit comparison of the two Gaussian auxiliary elliptic
function fields. The inverse recovers both coordinates of the marked
quartic model. -/

namespace MumfordUpstream.GaussianAuxiliaryCurves

open Polynomial

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

private abbrev W := CurveField .E_g
private abbrev s := parameter .E_g
private abbrev u := root .E_g

private theorem parameter_ne_zero : s ≠ 0 := by
  intro h
  apply parameter_transcendental .E_g
  change IsAlgebraic ℂ s
  rw [h]
  exact isAlgebraic_zero

private theorem parameter_sub_one_ne_zero : s - 1 ≠ 0 := by
  intro h
  apply parameter_transcendental .E_g
  change IsAlgebraic ℂ s
  rw [sub_eq_zero.mp h]
  exact isAlgebraic_one

private theorem quarticRoot_ne_zero : u ≠ 0 := by
  intro h
  have he := gaussianNormalizedEquation
  change u^4 = s * (s-1) at he
  rw [h, zero_pow (by decide : (4 : ℕ) ≠ 0)] at he
  exact mul_ne_zero parameter_ne_zero parameter_sub_one_ne_zero he.symm

private def quarticX : W := s / u^2
private def quarticY : W := s / u^3

private theorem quarticX_ne_zero : quarticX ≠ 0 :=
  div_ne_zero parameter_ne_zero (pow_ne_zero _ quarticRoot_ne_zero)

private theorem quarticY_ne_zero : quarticY ≠ 0 :=
  div_ne_zero parameter_ne_zero (pow_ne_zero _ quarticRoot_ne_zero)

private theorem quarticX_sq_mul : quarticX^2 * (s-1) = s := by
  rw [quarticX, div_pow, ← pow_mul, show (2 : ℕ) * 2 = 4 by decide,
    gaussianNormalizedEquation, div_mul_eq_mul_div]
  field_simp [parameter_ne_zero,parameter_sub_one_ne_zero]

private theorem quarticX_sq_sub_one_ne_zero : quarticX^2-1 ≠ 0 := by
  intro h
  have he := quarticX_sq_mul
  rw [sub_eq_zero.mp h, one_mul] at he
  exact one_ne_zero (sub_eq_self.mp he)

theorem parameter_eq_of_quarticX : s = quarticX^2 / (quarticX^2-1) := by
  apply (eq_div_iff quarticX_sq_sub_one_ne_zero).mpr
  linear_combination quarticX_sq_mul

theorem quarticRoot_eq_of_quarticXY : u = quarticX / quarticY := by
  apply (eq_div_iff quarticY_ne_zero).mpr
  dsimp only [quarticX,quarticY]
  field_simp [quarticRoot_ne_zero]

theorem quarticXY_equation : quarticY^2 = quarticX^3 - quarticX := by
  dsimp only [quarticX,quarticY]
  field_simp [quarticRoot_ne_zero]
  have h := gaussianNormalizedEquation
  change u^4 = s*(s-1) at h
  linear_combination s * h

private def ι : W := algebraMap ℂ W Complex.I

private def ellipticScale : ℂ := (IsAlgClosed.exists_pow_nat_eq (-Complex.I) (by decide : 0 < (2 : ℕ))).choose

private theorem ellipticScale_sq : ellipticScale^2 = -Complex.I :=
  (IsAlgClosed.exists_pow_nat_eq (-Complex.I) (by decide : 0 < (2 : ℕ))).choose_spec

private def gX : W := ι * quarticX
private def gY : W := algebraMap ℂ W ellipticScale * quarticY

private theorem gX_transcendental : Transcendental ℂ gX := by
  intro h
  have hi : ι ≠ 0 := (map_ne_zero (algebraMap ℂ W)).mpr Complex.I_ne_zero
  have hX : quarticX = ι⁻¹ * gX := by rw [gX, inv_mul_cancel_left₀ hi]
  have hι : IsAlgebraic ℂ ι := isAlgebraic_algebraMap (R := ℂ) Complex.I
  have hXalg : IsAlgebraic ℂ quarticX := hX.symm ▸ ((IsAlgebraic.inv_iff.mpr hι).mul h)
  apply parameter_transcendental .E_g
  change IsAlgebraic ℂ s
  rw [parameter_eq_of_quarticX, div_eq_mul_inv]
  exact (hXalg.pow 2).mul (IsAlgebraic.inv_iff.mpr ((hXalg.pow 2).sub isAlgebraic_one))

private theorem gY_equation : gY^2 = gX^3 + gX := by
  have hi : ι^2 = -1 := by
    dsimp [ι]
    rw [← map_pow, Complex.I_sq, map_neg, map_one]
  have hs : (algebraMap ℂ W ellipticScale)^2 = -ι := by
    rw [← map_pow, ellipticScale_sq, map_neg]
    rfl
  rw [gY,gX,mul_pow,mul_pow,hs,quarticXY_equation]
  linear_combination -(ι * quarticX^3) * hi

private def rationalParameterMap {L : Type} [Field L] [Algebra ℂ L]
    (x : L) (hx : Transcendental ℂ x) : RatFunc ℂ →ₐ[ℂ] L :=
  RatFunc.liftAlgHom (Polynomial.aeval x)
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (transcendental_iff_injective.mp hx))

private theorem rationalParameterMap_X {L : Type} [Field L] [Algebra ℂ L] (x : L)
    (hx : Transcendental ℂ x) : rationalParameterMap x hx RatFunc.X = x := by
  rw [← RatFunc.algebraMap_X]
  exact (RatFunc.liftRingHom_algebraMap _ _ _).trans (Polynomial.aeval_X x)

private theorem gaussian_elliptic_relation :
    (fieldEquation .E₀).eval₂ (rationalParameterMap gX gX_transcendental) gY = 0 := by
  change (X^2 - C (algebraMap ℂ[X] (RatFunc ℂ) (X * (X^2 + 1)))).eval₂
    (rationalParameterMap gX gX_transcendental) gY = 0
  rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C]
  change gY ^ 2 - rationalParameterMap gX gX_transcendental
    (algebraMap ℂ[X] (RatFunc ℂ) (X * (X ^ 2 + 1))) = 0
  simp only [map_mul, map_add, map_pow, map_one, RatFunc.algebraMap_X,
    rationalParameterMap_X, gY_equation]
  ring

/-- Pullback along the rational map from the Gaussian auxiliary
quartic to the designated Weierstrass elliptic curve. -/
def gaussianAuxiliaryEllipticPullback : CurveField .E₀ →ₐ[ℂ] W :=
  AdjoinRoot.liftAlgHom _ (rationalParameterMap gX gX_transcendental) gY gaussian_elliptic_relation

theorem gaussianAuxiliaryEllipticPullback_parameter :
    gaussianAuxiliaryEllipticPullback (parameter .E₀) = gX := by
  change (AdjoinRoot.liftAlgHom _ (rationalParameterMap gX gX_transcendental) gY gaussian_elliptic_relation)
    (AdjoinRoot.of (fieldEquation .E₀) RatFunc.X) = _
  rw [AdjoinRoot.liftAlgHom_of, rationalParameterMap_X]

theorem gaussianAuxiliaryEllipticPullback_root :
    gaussianAuxiliaryEllipticPullback (root .E₀) = gY :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

private theorem ellipticScale_ne_zero : ellipticScale ≠ 0 := by
  intro h
  have h' := ellipticScale_sq
  rw [h,zero_pow (by decide : (2 : ℕ) ≠ 0)] at h'
  exact (neg_ne_zero.mpr Complex.I_ne_zero) h'.symm

theorem gaussianAuxiliaryEllipticPullback_surjective :
    Function.Surjective gaussianAuxiliaryEllipticPullback := by
  let R := gaussianAuxiliaryEllipticPullback.fieldRange
  have hI : ι ∈ R := R.algebraMap_mem Complex.I
  have hScale : algebraMap ℂ W ellipticScale ∈ R := R.algebraMap_mem ellipticScale
  have hi : ι ≠ 0 := (map_ne_zero (algebraMap ℂ W)).mpr Complex.I_ne_zero
  have hl : algebraMap ℂ W ellipticScale ≠ 0 :=
    (map_ne_zero (algebraMap ℂ W)).mpr ellipticScale_ne_zero
  have hx : quarticX ∈ R := by
    rw [show quarticX = ι⁻¹ * gX by rw [gX,inv_mul_cancel_left₀ hi]]
    exact R.mul_mem (R.inv_mem hI) ⟨parameter .E₀,gaussianAuxiliaryEllipticPullback_parameter⟩
  have hy : quarticY ∈ R := by
    rw [show quarticY = (algebraMap ℂ W ellipticScale)⁻¹ * gY by
      rw [gY,inv_mul_cancel_left₀ hl]]
    exact R.mul_mem (R.inv_mem hScale) ⟨root .E₀,gaussianAuxiliaryEllipticPullback_root⟩
  have hs : s ∈ R := by
    rw [parameter_eq_of_quarticX]
    exact R.div_mem (pow_mem hx 2) (R.sub_mem (pow_mem hx 2) R.one_mem)
  have hu : u ∈ R := by rw [quarticRoot_eq_of_quarticXY]; exact R.div_mem hx hy
  have hPoly (f : ℂ[X]) : algebraMap (RatFunc ℂ) W (algebraMap ℂ[X] (RatFunc ℂ) f) ∈ R := by
    induction f using Polynomial.induction_on' with
    | add f g hf hg =>
      rw [map_add,map_add]
      exact R.add_mem hf hg
    | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, RatFunc.algebraMap_X, map_mul, map_pow]
      change algebraMap ℂ W a * s^n ∈ R
      exact R.mul_mem (R.algebraMap_mem a) (pow_mem hs n)
  have hRat (r : RatFunc ℂ) : algebraMap (RatFunc ℂ) W r ∈ R := by
    rw [← RatFunc.num_div_denom r,map_div₀]
    exact R.div_mem (hPoly _) (hPoly _)
  intro v
  change v ∈ R
  obtain ⟨f,rfl⟩ := AdjoinRoot.mk_surjective v
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    rw [map_add]
    exact R.add_mem hf hg
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow]
    change algebraMap (RatFunc ℂ) W a * u^n ∈ R
    exact R.mul_mem (hRat a) (pow_mem hu n)

/-- The two actual function fields in the Gaussian quotient are
isomorphic with their specified elliptic coordinates. -/
def gaussianAuxiliaryEllipticFieldEquiv : CurveField .E₀ ≃ₐ[ℂ] W :=
  AlgEquiv.ofBijective gaussianAuxiliaryEllipticPullback
    ⟨gaussianAuxiliaryEllipticPullback.injective,gaussianAuxiliaryEllipticPullback_surjective⟩

private def quarticRotation (a : RatFunc ℂ) (ha : a ^ 4 = 1) : W →ₐ[RatFunc ℂ] W :=
  AdjoinRoot.liftAlgHom _ (Algebra.ofId _ _) (algebraMap (RatFunc ℂ) W a * u) (by
    change eval₂ (algebraMap (RatFunc ℂ) W) _
      (X ^ coverDegree .E_g - C (algebraMap ℂ[X] (RatFunc ℂ) (radicand .E_g))) = 0
    rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, mul_pow, ← map_pow]
    change algebraMap (RatFunc ℂ) W (a ^ 4) * u ^ coverDegree .E_g -
      algebraMap (RatFunc ℂ) W (algebraMap ℂ[X] (RatFunc ℂ) (radicand .E_g)) = 0
    rw [ha,map_one,one_mul,root_pow]
    exact sub_self _)

private theorem quarticRotation_root (a : RatFunc ℂ) (ha : a ^ 4 = 1) :
    quarticRotation a ha u = algebraMap (RatFunc ℂ) W a * u :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

private theorem quarticRotation_inv (a : RatFunc ℂ) (ha : a ^ 4 = 1) : a⁻¹ ^ 4 = 1 := by
  rw [inv_pow,ha,inv_one]

private theorem quarticRotation_comp_inverse (a : RatFunc ℂ) (ha : a ^ 4 = 1) :
    (quarticRotation a ha).comp (quarticRotation a⁻¹ (quarticRotation_inv a ha)) =
      AlgHom.id (RatFunc ℂ) W := by
  have hn : a ≠ 0 := by intro h; simp [h] at ha
  apply AdjoinRoot.algHom_ext
  change quarticRotation a ha (quarticRotation a⁻¹ (quarticRotation_inv a ha) u) = u
  rw [quarticRotation_root,map_mul,AlgHom.commutes,quarticRotation_root,← mul_assoc,← map_mul,
    inv_mul_cancel₀ hn,map_one,one_mul]

private def quarticRotationEquiv (a : RatFunc ℂ) (ha : a ^ 4 = 1) : W ≃ₐ[RatFunc ℂ] W :=
  AlgEquiv.ofAlgHom (quarticRotation a ha) (quarticRotation a⁻¹ (quarticRotation_inv a ha))
    (quarticRotation_comp_inverse a ha) (by
      simpa only [inv_inv] using quarticRotation_comp_inverse a⁻¹ (quarticRotation_inv a ha))

private def quarterTurn : RatFunc ℂ := algebraMap ℂ (RatFunc ℂ) (-Complex.I)

private theorem quarterTurn_pow : quarterTurn ^ 4 = 1 := by
  unfold quarterTurn
  rw [← map_pow,show (-Complex.I)^4 = 1 by
    rw [show (-Complex.I)^4 = (Complex.I^2)^2 by ring,Complex.I_sq]; norm_num,map_one]

/-- The original rotation is taken on the normalized variable u by
multiplication by −i. -/
def gaussianAuxiliaryQuarticDeck : W ≃ₐ[ℂ] W :=
  (quarticRotationEquiv quarterTurn quarterTurn_pow).restrictScalars ℂ

theorem gaussianAuxiliaryQuarticDeck_root :
    gaussianAuxiliaryQuarticDeck u = -ι * u := by
  change quarticRotation quarterTurn quarterTurn_pow u = _
  rw [quarticRotation_root]
  change algebraMap (RatFunc ℂ) W (algebraMap ℂ (RatFunc ℂ) (-Complex.I)) * u = _
  rw [← IsScalarTower.algebraMap_apply ℂ (RatFunc ℂ) W,map_neg]
  rfl

theorem gaussianAuxiliaryQuarticDeck_parameter :
    gaussianAuxiliaryQuarticDeck s = s :=
  (quarticRotationEquiv quarterTurn quarterTurn_pow).commutes RatFunc.X

private theorem iota_square : ι^2 = -1 := by
  simp only [ι,← map_pow, Complex.I_sq, map_neg, map_one]

private theorem iota_ne_zero : ι ≠ 0 :=
  (map_ne_zero (algebraMap ℂ W)).mpr Complex.I_ne_zero

/-- This rotation acts on the original variable z_g by multiplication by i,
as in the Gaussian quotient group. -/
theorem gaussianAuxiliaryQuarticDeck_gaussianCoordinate :
    gaussianAuxiliaryQuarticDeck gaussianCoordinate = ι * gaussianCoordinate := by
  rw [gaussianCoordinate,map_div₀,map_mul,map_sub,map_one,gaussianAuxiliaryQuarticDeck_parameter,
    gaussianAuxiliaryQuarticDeck_root]
  change s * (s - 1) / (-ι * u) = ι * (s * (s - 1) / u)
  have hInv : (-ι : W)⁻¹ = ι := by
    apply inv_eq_of_mul_eq_one_right
    rw [neg_mul, ← pow_two, iota_square,neg_neg]
  rw [div_eq_mul_inv,mul_inv_rev,hInv,div_eq_mul_inv]
  ring

private theorem gaussianAuxiliaryQuarticDeck_elliptic_x :
    gaussianAuxiliaryQuarticDeck gX = -gX := by
  have h : gaussianAuxiliaryQuarticDeck ι = ι := gaussianAuxiliaryQuarticDeck.commutes Complex.I
  have hSq : (-ι)^2 = -1 := by simpa only [neg_sq] using iota_square
  rw [gX,map_mul,h,quarticX,map_div₀,map_pow,gaussianAuxiliaryQuarticDeck_parameter,
    gaussianAuxiliaryQuarticDeck_root,mul_pow,hSq,neg_one_mul,div_neg,mul_neg]

private theorem gaussianAuxiliaryQuarticDeck_elliptic_y :
    gaussianAuxiliaryQuarticDeck gY = -ι * gY := by
  rw [gY,map_mul,AlgEquiv.commutes,quarticY,map_div₀,map_pow,gaussianAuxiliaryQuarticDeck_parameter,
    gaussianAuxiliaryQuarticDeck_root,mul_pow,show (-ι)^3 = ι by linear_combination -ι * iota_square]
  have hInv : (ι : W)⁻¹ = -ι := by
    apply inv_eq_of_mul_eq_one_right
    rw [mul_neg, ← pow_two, iota_square,neg_neg]
  rw [div_eq_mul_inv,mul_inv_rev,hInv,div_eq_mul_inv]
  ring

/-- The rotation on the quartic corresponds on the specified Weierstrass
model to (x₀,y₀) ↦ (−x₀,−iy₀), the inverse of ε. -/
def gaussianAuxiliaryWeierstrassDeck : CurveField .E₀ ≃ₐ[ℂ] CurveField .E₀ :=
  gaussianAuxiliaryEllipticFieldEquiv.trans
    (gaussianAuxiliaryQuarticDeck.trans gaussianAuxiliaryEllipticFieldEquiv.symm)

theorem gaussianAuxiliaryWeierstrassDeck_parameter :
    gaussianAuxiliaryWeierstrassDeck (parameter .E₀) = -parameter .E₀ := by
  apply gaussianAuxiliaryEllipticFieldEquiv.injective
  rw [map_neg]
  change gaussianAuxiliaryEllipticFieldEquiv
    (gaussianAuxiliaryEllipticFieldEquiv.symm
      (gaussianAuxiliaryQuarticDeck (gaussianAuxiliaryEllipticPullback (parameter .E₀)))) =
    -gaussianAuxiliaryEllipticPullback (parameter .E₀)
  rw [AlgEquiv.apply_symm_apply,gaussianAuxiliaryEllipticPullback_parameter,
    gaussianAuxiliaryQuarticDeck_elliptic_x]

theorem gaussianAuxiliaryWeierstrassDeck_root :
    gaussianAuxiliaryWeierstrassDeck (root .E₀) = -algebraMap ℂ (CurveField .E₀) Complex.I * root .E₀ := by
  apply gaussianAuxiliaryEllipticFieldEquiv.injective
  rw [map_mul,map_neg,AlgEquiv.commutes]
  change gaussianAuxiliaryEllipticFieldEquiv
    (gaussianAuxiliaryEllipticFieldEquiv.symm
      (gaussianAuxiliaryQuarticDeck (gaussianAuxiliaryEllipticPullback (root .E₀)))) =
    -ι * gaussianAuxiliaryEllipticPullback (root .E₀)
  rw [AlgEquiv.apply_symm_apply,gaussianAuxiliaryEllipticPullback_root,
    gaussianAuxiliaryQuarticDeck_elliptic_y]

#print axioms gaussianAuxiliaryEllipticPullback_parameter
#print axioms gaussianAuxiliaryEllipticPullback_root
#print axioms gaussianAuxiliaryEllipticFieldEquiv
#print axioms gaussianAuxiliaryQuarticDeck_gaussianCoordinate
#print axioms gaussianAuxiliaryWeierstrassDeck_parameter
#print axioms gaussianAuxiliaryWeierstrassDeck_root

end

end MumfordUpstream.GaussianAuxiliaryCurves
