import MumfordUpstream.GaussianOrderedAffineScheme
import Mumford.GaussianInvariantField

/-! The Gaussian Weierstrass map on the branch-free affine schemes. -/

namespace MumfordUpstream.GaussianWeierstrassScheme

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
open Mumford.Cubic Mumford.CyclicPeriodField
open MumfordUpstream.GaussianAuxiliaryCurves MumfordUpstream.CyclicPeriodCompactCurve
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open scoped BigOperators

noncomputable section

set_option backward.defeqAttrib.useBackward false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 250000
set_option synthInstance.maxSize 5000

/-- The three elementary symmetric coordinates together with the auxiliary
base coordinate and the Weierstrass coordinate `x`. -/
abbrev WeierstrassBase := MvPolynomial (Fin 5) ℂ

private abbrev b (i : Fin 5) : WeierstrassBase := MvPolynomial.X i
private abbrev s : WeierstrassBase := b 3
private abbrev x : WeierstrassBase := b 4

/-- Evaluate the universal monic cubic at one of the incidence parameters. -/
def incidence (z : ℂ) : WeierstrassBase :=
  MvPolynomial.C z ^ 3 - b 0 * MvPolynomial.C z ^ 2 +
    b 1 * MvPolynomial.C z - b 2

def incidenceProduct (p : IncidenceIndex → ℂ) : WeierstrassBase :=
  ∏ j, incidence (p j)

/-- The Weierstrass equation as a monic equation in the coordinate `y`. -/
def weierstrassEquation (p : IncidenceIndex → ℂ) : WeierstrassBase[X] :=
  X ^ 2 - C (x ^ 3 + (incidenceProduct p * (s ^ 3 * (s - 1) ^ 3)) * x)

abbrev WeierstrassRing (p : IncidenceIndex → ℂ) := AdjoinRoot (weierstrassEquation p)

def weierstrassDenominator (p : IncidenceIndex → ℂ) : WeierstrassRing p :=
  AdjoinRoot.of (weierstrassEquation p) (incidenceProduct p * (s * (s - 1)) * x)

abbrev WeierstrassOpenRing (p : IncidenceIndex → ℂ) := Localization.Away (weierstrassDenominator p)

variable (p : IncidenceIndex → ℂ)

private abbrev T := OrderedAffineRing p

def sourceT (i : Fin 3) : T p :=
  orderedCurveAffineInclusion p i (unbranchedParameterCoordinate .gaussian p)

def sourceS : T p :=
  gaussianAffineInclusion p (openCoordinateMap .E_g (finiteParameterCoordinate .E_g))

def sourceEllipticX : T p :=
  ellipticAffineInclusion p (openCoordinateMap .E₀ (finiteParameterCoordinate .E₀))

def sourceEllipticY : T p :=
  ellipticAffineInclusion p (openCoordinateMap .E₀ (finiteRootCoordinate .E₀))

theorem sourceEllipticEquation : sourceEllipticY p ^ 2 = sourceEllipticX p ^ 3 + sourceEllipticX p := by
  have h : AdjoinRoot.mk (affinePolynomial .E₀) (X ^ 2 - C ((X : ℂ[X]) * (X ^ 2 + 1))) = 0 :=
    AdjoinRoot.mk_self
  rw [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, map_mul, map_add, map_pow, map_one] at h
  let f := (ellipticAffineInclusion p).toRingHom.comp (openCoordinateMap .E₀)
  have h' := congrArg f (sub_eq_zero.mp h)
  change f (finiteRootCoordinate .E₀ ^ 2) =
    f (finiteParameterCoordinate .E₀ * (finiteParameterCoordinate .E₀ ^ 2 + 1)) at h'
  simp only [map_add, map_mul, map_pow, map_one] at h'
  change sourceEllipticY p ^ 2 = sourceEllipticX p * (sourceEllipticX p ^ 2 + 1) at h'
  rw [h']
  ring

def normalizedRoot : T p :=
  gaussianAffineInclusion p (openCoordinateMap .E_g (finiteRootCoordinate .E_g))

private theorem gaussianOpenRoot_pow :
    openCoordinateMap .E_g (finiteRootCoordinate .E_g) ^ 4 =
      openCoordinateMap .E_g (finiteParameterCoordinate .E_g) *
        (openCoordinateMap .E_g (finiteParameterCoordinate .E_g) - 1) := by
  have h : AdjoinRoot.mk (affinePolynomial .E_g) (X ^ 4 - C ((X : ℂ[X]) * (X - 1))) = 0 :=
    AdjoinRoot.mk_self
  rw [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, map_mul, map_sub, map_one] at h
  have h' := congrArg (openCoordinateMap .E_g) (sub_eq_zero.mp h)
  simpa only [map_pow, map_mul, map_sub, map_one] using h'

private theorem normalizedRoot_pow : normalizedRoot p ^ 4 = sourceS p * (sourceS p - 1) := by
  simpa only [map_pow, map_mul, map_sub, map_one, normalizedRoot, sourceS] using
    congrArg (gaussianAffineInclusion p) gaussianOpenRoot_pow

private theorem sourceSProduct_isUnit : IsUnit (sourceS p * (sourceS p - 1)) := by
  have h := (IsLocalization.Away.algebraMap_isUnit (S := AuxiliaryOpenRing .E_g)
    (auxiliaryOpenDenominator .E_g)).map (gaussianAffineInclusion p)
  simpa only [auxiliaryOpenDenominator, map_mul, map_sub, map_one, sourceS] using h

def sourceSProductUnit : (T p)ˣ := (sourceSProduct_isUnit p).unit

def normalizedRootUnit : (T p)ˣ :=
  ((isUnit_pow_iff (by decide : 4 ≠ 0)).mp
    (normalizedRoot_pow p ▸ sourceSProduct_isUnit p)).unit

private theorem normalizedRootUnit_pow : normalizedRootUnit p ^ 4 = sourceSProductUnit p := by
  apply Units.ext
  change ((normalizedRootUnit p : T p) ^ 4) = (sourceSProductUnit p : T p)
  unfold normalizedRootUnit sourceSProductUnit
  rw [IsUnit.unit_spec, IsUnit.unit_spec, normalizedRoot_pow]

/-- The original branch-free auxiliary coordinate `z_g=s(s−1)/u`. -/
def sourceOriginalRoot : (T p)ˣ :=
  sourceSProductUnit p * (normalizedRootUnit p)⁻¹

private theorem sourceOriginalRoot_eq :
    sourceOriginalRoot p = Units.map (gaussianAffineInclusion p).toMonoidHom gaussianOriginalRootUnit := by
  let s₀ := openCoordinateMap .E_g (finiteParameterCoordinate .E_g)
  let u₀ := openCoordinateMap .E_g (finiteRootCoordinate .E_g)
  have hs₀ : IsUnit (s₀ * (s₀ - 1)) := by
    simpa only [auxiliaryOpenDenominator, map_mul, map_sub, map_one, s₀] using
      IsLocalization.Away.algebraMap_isUnit (S := AuxiliaryOpenRing .E_g) (auxiliaryOpenDenominator .E_g)
  have hu₀ : IsUnit u₀ := (isUnit_pow_iff (by decide : 4 ≠ 0)).mp (gaussianOpenRoot_pow ▸ hs₀)
  let f := (gaussianAffineInclusion p).toMonoidHom
  change sourceSProductUnit p * (normalizedRootUnit p)⁻¹ =
    Units.map f ((isUnit_of_mul_isUnit_left hs₀).unit *
      (isUnit_of_mul_isUnit_right hs₀).unit * hu₀.unit⁻¹)
  rw [map_mul, map_inv]
  congr 1
  · apply Units.ext
    simp only [sourceSProductUnit, IsUnit.unit_spec, Units.coe_map, Units.val_mul]
    change sourceS p * (sourceS p - 1) = gaussianAffineInclusion p (s₀ * (s₀ - 1))
    rw [map_mul, map_sub, map_one]
    rfl
  · congr 1
    apply Units.ext
    simp only [normalizedRootUnit, IsUnit.unit_spec, Units.coe_map]
    rfl

theorem sourceOriginalRoot_pow :
    (sourceOriginalRoot p : T p) ^ 4 = sourceS p ^ 3 * (sourceS p - 1) ^ 3 := by
  have hz : sourceOriginalRoot p ^ 4 = sourceSProductUnit p ^ 3 := by
    rw [sourceOriginalRoot, mul_pow, inv_pow, normalizedRootUnit_pow, show (4 : ℕ) = 3 + 1 by decide,
      pow_succ, mul_assoc, mul_inv_cancel, mul_one]
  have he := congrArg (fun u : (T p)ˣ => (u : T p)) hz
  simpa only [Units.val_pow_eq_pow_val, sourceSProductUnit, IsUnit.unit_spec, mul_pow] using he

def sourceCurveRoot (i : Fin 3) : (T p)ˣ :=
  Units.map (orderedCurveAffineInclusion p i).toMonoidHom (unbranchedCoveringUnit .gaussian p)

theorem sourceCurveRoot_pow (i : Fin 3) :
    (sourceCurveRoot p i : T p) ^ 4 = ∏ j : IncidenceIndex, (sourceT p i - algebraMap ℂ (T p) (p j)) := by
  let R := UnbranchedBaseRing .gaussian p
  let A := OrderedCurveRing p
  let f := orderedCurveAffineInclusion p i
  let g : ℂ[X] →ₐ[ℂ] T p := f.comp (Algebra.algHom ℂ ℂ[X] A)
  have hroot : unbranchedCoveringCoordinate .gaussian p ^ 4 =
      algebraMap R A (unbranchedRadicand .gaussian p : R) := by
    have h : AdjoinRoot.mk (unbranchedEquation .gaussian p) (unbranchedEquation .gaussian p) = 0 :=
      AdjoinRoot.mk_self
    change AdjoinRoot.mk (unbranchedEquation .gaussian p)
      (X ^ 4 - C (unbranchedRadicand .gaussian p : R)) = 0 at h
    rw [map_sub, map_pow, AdjoinRoot.mk_C] at h
    exact sub_eq_zero.mp h
  have hEval : g = Polynomial.aeval (sourceT p i) := by
    apply Polynomial.algHom_ext
    rw [Polynomial.aeval_X]
    change f (algebraMap ℂ[X] A X) = sourceT p i
    rw [IsScalarTower.algebraMap_apply ℂ[X] R A]
    rfl
  have hmain : (sourceCurveRoot p i : T p) ^ 4 = g (coverBranchPolynomial .gaussian p) := by
    change (f ((unbranchedCoveringUnit .gaussian p : A))) ^ 4 = _
    rw [← map_pow, unbranchedCoveringUnit_val, hroot]
    change f (algebraMap R A (algebraMap ℂ[X] R (coverBranchPolynomial .gaussian p))) =
      f (algebraMap ℂ[X] A (coverBranchPolynomial .gaussian p))
    rw [IsScalarTower.algebraMap_apply ℂ[X] R A]
  rw [hmain, hEval, Fintype.prod_sum_type]
  unfold coverBranchPolynomial firstBranchPolynomial lastBranchPolynomial
  simp only [CoverType.firstExponent, pow_one]
  let ev : ℂ[X] →ₐ[ℂ] T p := Polynomial.aeval (sourceT p i)
  change ev (_ * _) = _
  rw [map_mul]
  simp only [ev, map_prod, map_sub, aeval_X, aeval_C] <;> rfl

def rootProductUnit : (T p)ˣ := (∏ i, sourceCurveRoot p i) * sourceOriginalRoot p

def sourceXUnit : (T p)ˣ :=
  rootProductUnit p ^ 2 *
    Units.map (ellipticAffineInclusion p).toMonoidHom ellipticParameterFactor

def sourceY : T p := (rootProductUnit p : T p) ^ 3 * sourceEllipticY p

theorem sourceXUnit_val : (sourceXUnit p : T p) = (rootProductUnit p : T p) ^ 2 * sourceEllipticX p := by
  simp only [sourceXUnit, Units.val_mul, Units.val_pow_eq_pow_val, Units.coe_map,
    ellipticParameterFactor_val, sourceEllipticX]
  rfl

private def sourceBase : WeierstrassBase →ₐ[ℂ] T p :=
  let t := sourceT p
  MvPolynomial.aeval ![t 0 + t 1 + t 2, t 0 * t 1 + t 0 * t 2 + t 1 * t 2,
    t 0 * t 1 * t 2, sourceS p, (sourceXUnit p : T p)]

private theorem sourceBase_incidence (z : ℂ) :
    sourceBase p (incidence z) = ∏ i : Fin 3, (algebraMap ℂ (T p) z - sourceT p i) := by
  simp only [sourceBase, incidence, b, map_pow, map_sub, map_add, map_mul,
    MvPolynomial.aeval_C, MvPolynomial.aeval_X, Matrix.cons_val, Matrix.cons_val_zero, Fin.prod_univ_three]
  ring

private theorem sourceBase_incidenceProduct :
    sourceBase p (incidenceProduct p) = ∏ i, (sourceCurveRoot p i : T p) ^ 4 := by
  simp only [incidenceProduct, map_prod, sourceBase_incidence, sourceCurveRoot_pow]
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro i _
  calc
    _ = ∏ j : IncidenceIndex, (-1 : T p) * (sourceT p i - algebraMap ℂ (T p) (p j)) := by
      apply Finset.prod_congr rfl
      intro j _
      ring
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
      norm_num [Fintype.card_sum]

private theorem sourceBase_s : sourceBase p s = sourceS p := by
  simp [sourceBase, s, b, Matrix.cons_val]

private theorem sourceBase_x : sourceBase p x = (sourceXUnit p : T p) := by
  simp [sourceBase, x, b, Matrix.cons_val]

private theorem rootProductUnit_pow_four :
    (rootProductUnit p : T p) ^ 4 =
      sourceBase p (incidenceProduct p) * (sourceS p ^ 3 * (sourceS p - 1) ^ 3) := by
  rw [sourceBase_incidenceProduct]
  simp only [rootProductUnit, Units.val_mul, Units.coe_prod, mul_pow, Finset.prod_pow, sourceOriginalRoot_pow]

private theorem sourceEquation :
    (weierstrassEquation p).eval₂ (sourceBase p).toRingHom (sourceY p) = 0 := by
  rw [weierstrassEquation, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C]
  change sourceY p ^ 2 - sourceBase p (x ^ 3 + (incidenceProduct p * (s ^ 3 * (s - 1) ^ 3)) * x) = 0
  simp only [map_add, map_mul, map_pow, map_sub, map_one, sourceBase_x, sourceBase_s]
  rw [← rootProductUnit_pow_four, sourceXUnit_val, sourceY, mul_pow, sourceEllipticEquation]
  ring

def weierstrassMapAlgHom : WeierstrassRing p →ₐ[ℂ] T p :=
  AdjoinRoot.liftAlgHom (weierstrassEquation p) (sourceBase p) (sourceY p) (sourceEquation p)

private theorem weierstrassMap_denominator_isUnit :
    IsUnit (weierstrassMapAlgHom p (weierstrassDenominator p)) := by
  have hOf (x : WeierstrassBase) : weierstrassMapAlgHom p (AdjoinRoot.of (weierstrassEquation p) x) =
      sourceBase p x := AdjoinRoot.liftAlgHom_of (p := weierstrassEquation p) (sourceBase p) _ _ _
  simp only [weierstrassDenominator, map_mul, map_sub, map_one, hOf,
    sourceBase_incidenceProduct, sourceBase_x, sourceBase_s]
  have hcurve : IsUnit (∏ i, (sourceCurveRoot p i : T p) ^ 4) := by
    refine ⟨∏ i, sourceCurveRoot p i ^ 4, ?_⟩
    simp only [Units.coe_prod, Units.val_pow_eq_pow_val]
  exact (hcurve.mul (sourceSProduct_isUnit p)).mul (sourceXUnit p).isUnit

def weierstrassOpenMapAlgHom : WeierstrassOpenRing p →ₐ[ℂ] T p :=
  IsLocalization.Away.liftAlgHom (weierstrassDenominator p) (weierstrassMap_denominator_isUnit p)

/-- The morphism to the actual localized Weierstrass scheme. -/
def gaussianWeierstrassOpenMap :
    affineSchemeOver ℂ (T p) ⟶ affineSchemeOver ℂ (WeierstrassOpenRing p) :=
  affineAlgHomOverSpecEquiv ℂ _ _ (weierstrassOpenMapAlgHom p)

def firstIncidenceProduct : WeierstrassBase :=
  ∏ j : Fin 4, incidence (p (.inl j))

/-- A function of the five base coordinates viewed on the open
Weierstrass scheme. -/
def openBase : WeierstrassBase →+* WeierstrassOpenRing p :=
  (algebraMap (WeierstrassRing p) (WeierstrassOpenRing p)).comp (AdjoinRoot.of (weierstrassEquation p))

private theorem weierstrassOpenMap_openBase (f : WeierstrassBase) :
    weierstrassOpenMapAlgHom p (openBase p f) = sourceBase p f := by
  unfold weierstrassOpenMapAlgHom openBase
  rw [RingHom.comp_apply, IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
  change weierstrassMapAlgHom p (AdjoinRoot.of (weierstrassEquation p) f) = sourceBase p f
  exact AdjoinRoot.liftAlgHom_of _ _ _ _ _

theorem weierstrassOpenMap_baseCoordinates :
    (fun i : Fin 5 => weierstrassOpenMapAlgHom p (openBase p (MvPolynomial.X i))) =
      ![sourceT p 0 + sourceT p 1 + sourceT p 2,
        sourceT p 0 * sourceT p 1 + sourceT p 0 * sourceT p 2 + sourceT p 1 * sourceT p 2,
        sourceT p 0 * sourceT p 1 * sourceT p 2,
        sourceS p, (sourceXUnit p : T p)] := by
  funext i
  rw [weierstrassOpenMap_openBase]
  exact MvPolynomial.aeval_X _ _

/-- The Weierstrass coordinate `y` on the localized target. -/
def openRoot : WeierstrassOpenRing p :=
  algebraMap (WeierstrassRing p) (WeierstrassOpenRing p) (AdjoinRoot.root (weierstrassEquation p))

theorem weierstrassOpenMap_root : weierstrassOpenMapAlgHom p (openRoot p) = sourceY p := by
  unfold weierstrassOpenMapAlgHom openRoot
  rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
  change weierstrassMapAlgHom p (AdjoinRoot.root (weierstrassEquation p)) = sourceY p
  exact AdjoinRoot.liftAlgHom_root _ _ _ _

private theorem openBase_denominator_isUnit :
    IsUnit (openBase p (incidenceProduct p * (s * (s - 1)) * x)) :=
  IsLocalization.Away.algebraMap_isUnit (weierstrassDenominator p)

private theorem openBase_firstIncidence_isUnit :
    IsUnit (openBase p (firstIncidenceProduct p)) := by
  have he : incidenceProduct p = firstIncidenceProduct p * ∏ j : Fin 4, incidence (p (.inr j)) :=
    Fintype.prod_sum_type _
  have h := openBase_denominator_isUnit p
  rw [he, map_mul, map_mul, map_mul] at h
  exact isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left h))

private theorem openBase_auxiliaryProduct_isUnit :
    IsUnit (openBase p (s * (s - 1))) := by
  have h := openBase_denominator_isUnit p
  rw [map_mul, map_mul] at h
  exact isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left h)

private theorem openBase_parameterDenominator_isUnit :
    IsUnit (openBase p (firstIncidenceProduct p * s ^ 2 * (s - 1))) := by
  rw [show firstIncidenceProduct p * s ^ 2 * (s - 1) =
    (firstIncidenceProduct p * s) * (s * (s - 1)) by ring, map_mul, map_mul]
  have hs := openBase_auxiliaryProduct_isUnit p
  rw [map_mul] at hs
  exact ((openBase_firstIncidence_isUnit p).mul (isUnit_of_mul_isUnit_left hs)).mul
    (openBase_auxiliaryProduct_isUnit p)

private theorem openBase_x_isUnit : IsUnit (openBase p x) := by
  have h := openBase_denominator_isUnit p
  rw [map_mul] at h
  exact isUnit_of_mul_isUnit_right h

/-- The invertible Gaussian coefficient `P₄Q₄ s³(s−1)³` on the target. -/
def weierstrassCoefficientUnit : (WeierstrassOpenRing p)ˣ := by
  have h := openBase_denominator_isUnit p
  rw [map_mul, map_mul] at h
  let d := (isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left h)).unit
  exact d * (openBase_auxiliaryProduct_isUnit p).unit ^ 3

theorem weierstrassCoefficientUnit_pullback :
    Units.map (weierstrassOpenMapAlgHom p).toMonoidHom (weierstrassCoefficientUnit p) =
      rootProductUnit p ^ 4 := by
  apply Units.ext
  have h : (weierstrassCoefficientUnit p : WeierstrassOpenRing p) =
      openBase p (incidenceProduct p * (s * (s - 1)) ^ 3) := by
    simp only [weierstrassCoefficientUnit, Units.val_mul, Units.val_pow_eq_pow_val,
      IsUnit.unit_spec, map_mul, map_pow]
  change weierstrassOpenMapAlgHom p ↑(weierstrassCoefficientUnit p) =
    (rootProductUnit p : T p) ^ 4
  rw [h, weierstrassOpenMap_openBase, map_mul, map_pow, map_mul, map_sub, map_one,
    sourceBase_s, mul_pow, rootProductUnit_pow_four]

/-- The Weierstrass coordinate `x` is invertible on the target open. -/
def weierstrassXUnit : (WeierstrassOpenRing p)ˣ := (openBase_x_isUnit p).unit

theorem weierstrassXUnit_pullback :
    Units.map (weierstrassOpenMapAlgHom p).toMonoidHom (weierstrassXUnit p) = sourceXUnit p := by
  apply Units.ext
  change weierstrassOpenMapAlgHom p ↑(weierstrassXUnit p) = (sourceXUnit p : T p)
  rw [weierstrassXUnit, IsUnit.unit_spec, weierstrassOpenMap_openBase, sourceBase_x]

/-- The auxiliary product `s(s−1)` is invertible on the target open. -/
def weierstrassAuxiliaryUnit : (WeierstrassOpenRing p)ˣ :=
  (openBase_auxiliaryProduct_isUnit p).unit

theorem weierstrassAuxiliaryUnit_pullback :
    Units.map (weierstrassOpenMapAlgHom p).toMonoidHom (weierstrassAuxiliaryUnit p) =
      sourceSProductUnit p := by
  apply Units.ext
  change weierstrassOpenMapAlgHom p ↑(weierstrassAuxiliaryUnit p) = (sourceSProductUnit p : T p)
  rw [weierstrassAuxiliaryUnit, IsUnit.unit_spec, weierstrassOpenMap_openBase,
    map_mul, map_sub, map_one, sourceBase_s, sourceSProductUnit, IsUnit.unit_spec]

theorem sourceOriginalRoot_mul_normalized :
    sourceOriginalRoot p * normalizedRootUnit p = sourceSProductUnit p := by
  rw [sourceOriginalRoot, mul_assoc, inv_mul_cancel, mul_one]

theorem normalizedRootUnit_val : (normalizedRootUnit p : T p) = normalizedRoot p :=
  IsUnit.unit_spec _

theorem sourceSProductUnit_val : (sourceSProductUnit p : T p) = sourceS p * (sourceS p - 1) :=
  IsUnit.unit_spec _

/-- The regular target parameter is the original `X_W/(P₄s²(s−1))`. -/
def weierstrassParameterUnit : (WeierstrassOpenRing p)ˣ :=
  (openBase_x_isUnit p).unit * (openBase_parameterDenominator_isUnit p).unit⁻¹

theorem weierstrassParameterUnit_mul_denominator :
    (weierstrassParameterUnit p : WeierstrassOpenRing p) *
      openBase p (firstIncidenceProduct p * s ^ 2 * (s - 1)) = openBase p x := by
  have h : weierstrassParameterUnit p * (openBase_parameterDenominator_isUnit p).unit =
      (openBase_x_isUnit p).unit := by
    rw [weierstrassParameterUnit, mul_assoc, inv_mul_cancel, mul_one]
  simpa only [Units.val_mul, IsUnit.unit_spec] using
    congrArg (fun u : (WeierstrassOpenRing p)ˣ => (u : WeierstrassOpenRing p)) h

private theorem firstBlock_at_orderedT (i : Fin 3) :
    orderedCurveAffineInclusion p i (↑(orderedCurveFirstBlock p) : OrderedCurveRing p) =
      ∏ j : Fin 4, (sourceT p i - algebraMap ℂ (T p) (p (.inl j))) := by
  let R := UnbranchedBaseRing .gaussian p
  let A := OrderedCurveRing p
  let f := orderedCurveAffineInclusion p i
  let g : ℂ[X] →ₐ[ℂ] T p := f.comp (Algebra.algHom ℂ ℂ[X] A)
  have hEval : g = Polynomial.aeval (sourceT p i) := by
    apply Polynomial.algHom_ext
    rw [Polynomial.aeval_X]
    change f (algebraMap ℂ[X] A X) = sourceT p i
    rw [IsScalarTower.algebraMap_apply ℂ[X] R A]
    rfl
  rw [orderedCurveFirstBlock_val]
  change f (algebraMap R A (algebraMap ℂ[X] R (firstBranchPolynomial p))) = _
  rw [← IsScalarTower.algebraMap_apply ℂ[X] R A]
  change g (firstBranchPolynomial p) = _
  rw [hEval]
  simp only [firstBranchPolynomial, map_prod, map_sub, aeval_X, aeval_C]

private theorem sourceBase_firstIncidenceProduct :
    sourceBase p (firstIncidenceProduct p) =
      (↑(∏ i : Fin 3, Units.map (orderedCurveAffineInclusion p i).toMonoidHom
        (orderedCurveFirstBlock p)) : T p) := by
  simp only [firstIncidenceProduct, map_prod, sourceBase_incidence, Units.coe_prod, Units.coe_map]
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro i _
  change (∏ j : Fin 4, (algebraMap ℂ (T p) (p (.inl j)) - sourceT p i)) =
    orderedCurveAffineInclusion p i ↑(orderedCurveFirstBlock p)
  rw [firstBlock_at_orderedT]
  rw [Fin.prod_univ_four, Fin.prod_univ_four]
  ring

private theorem parameter_pullback :
    Units.map (weierstrassOpenMapAlgHom p).toMonoidHom (weierstrassParameterUnit p) =
      gaussianOrderedAffineParameterUnit p := by
  let f := weierstrassOpenMapAlgHom p
  let d := Units.map (gaussianAffineInclusion p).toMonoidHom gaussianParameterDenominatorUnit *
      ∏ i : Fin 3, Units.map (orderedCurveAffineInclusion p i).toMonoidHom (orderedCurveFirstBlock p)
  have hg : (↑(Units.map (gaussianAffineInclusion p).toMonoidHom gaussianParameterDenominatorUnit) : T p) =
      sourceS p ^ 2 * (sourceS p - 1) := by
    change gaussianAffineInclusion p (↑gaussianParameterDenominatorUnit) = _
    simp only [gaussianParameterDenominatorUnit_val, map_mul, map_sub, map_pow, map_one, sourceS]
  have hden : f (openBase p (firstIncidenceProduct p * s ^ 2 * (s - 1))) = (d : T p) := by
    rw [weierstrassOpenMap_openBase]
    simp only [map_mul, map_pow, map_sub, map_one, sourceBase_s, sourceBase_firstIncidenceProduct,
      d, Units.val_mul, hg]
    ac_rfl
  have hx : f (openBase p x) = (sourceXUnit p : T p) :=
    (weierstrassOpenMap_openBase p x).trans (sourceBase_x p)
  have hw := congrArg f (weierstrassParameterUnit_mul_denominator p)
  rw [map_mul, hden, hx] at hw
  have h₁ : Units.map f.toMonoidHom (weierstrassParameterUnit p) * d = sourceXUnit p := by
    apply Units.ext
    exact hw
  have h₂ : gaussianOrderedAffineParameterUnit p * d = sourceXUnit p := by
    simpa only [d, gaussianOrderedAffineParameterUnit, sourceXUnit, rootProductUnit, sourceCurveRoot,
      sourceOriginalRoot_eq] using orderedParameterUnit_mul_denominator p
      (orderedCurveAffineInclusion p) (ellipticAffineInclusion p) (gaussianAffineInclusion p)
  exact mul_right_cancel (h₁.trans h₂.symm)

def gaussianWeierstrassParameter :
    affineSchemeOver ℂ (WeierstrassOpenRing p) ⟶ compactPeriodParameterLine :=
  unitParameterMorphism (weierstrassParameterUnit p)

/-- The Weierstrass map takes place over the original parameter line. -/
theorem gaussianWeierstrassOpenMap_parameter :
    gaussianWeierstrassOpenMap p ≫ gaussianWeierstrassParameter p =
      gaussianOrderedAffineParameter p := by
  unfold gaussianWeierstrassOpenMap gaussianWeierstrassParameter gaussianOrderedAffineParameter
  rw [unitParameterMorphism_eq_finite, unitParameterMorphism_eq_finite, ← Category.assoc]
  congr 1
  apply Over.OverMorphism.ext
  simp only [Over.comp_left, affineAlgHomOverSpecEquiv_left]
  let a : ℂ[X] →ₐ[ℂ] WeierstrassOpenRing p := Polynomial.aeval (weierstrassParameterUnit p : WeierstrassOpenRing p)
  let b := weierstrassOpenMapAlgHom p
  have h : b.comp a = Polynomial.aeval (gaussianOrderedAffineParameterUnit p : T p) := by
    apply Polynomial.algHom_ext
    simp only [AlgHom.comp_apply, a, Polynomial.aeval_X]
    exact congrArg (fun u : (T p)ˣ => (u : T p)) (parameter_pullback p)
  calc
    _ = Spec.map (CommRingCat.ofHom (b.comp a).toRingHom) :=
      (Spec.map_comp (CommRingCat.ofHom a.toRingHom) (CommRingCat.ofHom b.toRingHom)).symm
    _ = _ := congrArg (fun f : ℂ[X] →ₐ[ℂ] T p => Spec.map (CommRingCat.ofHom f.toRingHom)) h

/-- The induced map of the branch-free scheme fibres over a value of the
original Gaussian parameter. -/
def gaussianWeierstrassFixedOpenMap (c : schemeComplexPoints compactPeriodParameterLine) :
    pullback (gaussianOrderedAffineParameter p) c ⟶
      pullback (gaussianWeierstrassParameter p) c :=
  pullback.map _ _ _ _ (gaussianWeierstrassOpenMap p) (𝟙 _) (𝟙 _)
    ((Category.comp_id _).trans (gaussianWeierstrassOpenMap_parameter p).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm)

#print axioms gaussianWeierstrassOpenMap
#print axioms weierstrassParameterUnit_mul_denominator
#print axioms gaussianWeierstrassOpenMap_parameter
#print axioms gaussianWeierstrassFixedOpenMap

end

end MumfordUpstream.GaussianWeierstrassScheme
