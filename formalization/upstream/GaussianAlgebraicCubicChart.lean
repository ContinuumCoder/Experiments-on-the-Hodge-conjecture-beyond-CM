import MumfordUpstream.GaussianCompactCubicChart
import MumfordUpstream.ComplexCharacterDetection
import OAI.ArithmeticGeometry.OrdinaryLocus.Openness.SmoothReduced

/-! Regular affine coordinates of the compact cubic from the original
Gaussian chart after its finite étale square-root base change. -/

namespace MumfordUpstream.GaussianCompactCubicChart

open AlgebraicGeometry CategoryTheory Polynomial
open Mumford.Cubic Mumford.CubicPlaneConfiguration Mumford.CubicDivisorTransition
open Mumford.GaussianCubicInfinityChart
open MumfordUpstream.GaussianWeierstrassScheme
open MumfordUpstream.GaussianWeierstrassPointQuotient
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints

noncomputable section

set_option maxHeartbeats 550000

variable (p : IncidenceIndex → ℂ)

private abbrev B := WeierstrassOpenRing p
private abbrev T := GaussianSqrtRing p
private abbrev q := algebraMap (B p) (T p)
private abbrev i := algebraMap ℂ (T p)
private abbrev c := branchPlaneRows p

private abbrev x (j : Fin 4) := openBase p (incidence (p (.inl j)))
private abbrev s := openBase p (MvPolynomial.X 3)

private abbrev pointV (w : BranchFreeWeierstrass p) (j : Fin 4) := w.val.cubic.eval (p (.inl j))
private abbrev pointA (w : BranchFreeWeierstrass p) := pointV p w 0 / (w.val.s - 1)
private abbrev pointD (w : BranchFreeWeierstrass p) := (∏ j, pointV p w j) * w.val.s ^ 2 * (w.val.s - 1)

private theorem baseFactors_units :
    IsUnit (openBase p (incidenceProduct p)) ∧ IsUnit (s p) ∧ IsUnit (s p - 1) := by
  have h := IsLocalization.Away.algebraMap_isUnit (S := B p) (weierstrassDenominator p)
  change IsUnit (openBase p
    (incidenceProduct p * (MvPolynomial.X 3 * (MvPolynomial.X 3 - 1)) * MvPolynomial.X 4)) at h
  simp only [map_mul, map_sub, map_one] at h
  have h₀ := isUnit_of_mul_isUnit_left h
  have h₁ := isUnit_of_mul_isUnit_right h₀
  exact ⟨isUnit_of_mul_isUnit_left h₀, isUnit_of_mul_isUnit_left h₁, isUnit_of_mul_isUnit_right h₁⟩

private theorem firstIncidence_unit (j : Fin 4) : IsUnit (x p j) := by
  have h := (baseFactors_units p).1
  rw [GaussianWeierstrassScheme.incidenceProduct, map_prod] at h
  exact isUnit_of_dvd_unit
    (Finset.dvd_prod_of_mem (fun k : IncidenceIndex => openBase p (incidence (p k)))
      (Finset.mem_univ (Sum.inl j))) h

private def sUnit : (T p)ˣ := ((baseFactors_units p).2.1.map (q p)).unit
private def sMinusUnit : (T p)ˣ := ((baseFactors_units p).2.2.map (q p)).unit
private def firstUnit : (T p)ˣ := ((firstIncidence_unit p 0).map (q p)).unit
private def aUnit : (T p)ˣ := firstUnit p * (sMinusUnit p)⁻¹

private theorem sUnit_val : (sUnit p : T p) = q p (s p) := IsUnit.unit_spec _
private theorem sMinusUnit_val : (sMinusUnit p : T p) = q p (s p - 1) := IsUnit.unit_spec _
private theorem firstUnit_val : (firstUnit p : T p) = q p (x p 0) := IsUnit.unit_spec _

private def bCoordinate : T p := q p (x p 1) * (↑(aUnit p)⁻¹ : T p)
private def uCoordinate : T p := q p (x p 2) * (↑(aUnit p)⁻¹ : T p)
private def vCoordinate : T p := q p (x p 3) * (↑(aUnit p)⁻¹ : T p)

private def baseCoordinate : T p :=
  (uCoordinate p + i p ((c p).entries 1 0 / (c p).entries 1 2) * q p (s p) -
      (i p ((c p).entries 0 0) - i p ((c p).entries 0 1) * bCoordinate p -
        i p ((c p).entries 0 3) * vCoordinate p) * i p ((c p).entries 0 2)⁻¹) *
    ((↑(sUnit p)⁻¹ : T p) * i p (determinantRatio (c p))⁻¹)

private def fibreCoordinate : T p := vCoordinate p - baseCoordinate p * q p (s p)

private def coveringCoordinate : T p :=
  gaussianSquareParameterOrdinate p *
    (↑(sUnit p * sMinusUnit p * aUnit p ^ 2)⁻¹ : T p)

/-- The six regular functions are \(k,b,f,s,z,c^2\) in the affine
patch of the infinity model with \(e_\infty=1\). -/
def affineCubicCoordinates : Fin 6 → T p :=
  ![baseCoordinate p, bCoordinate p, fibreCoordinate p, q p (s p), coveringCoordinate p,
    q p (weierstrassParameterUnit p : B p) ^ 2]

private theorem fixedUnit_inv {A : Type*} [CommRing A] [Algebra ℂ A]
    (f : A →ₐ[ℂ] A) (u : Aˣ) (h : f (u : A) = (u : A)) :
    f (↑u⁻¹ : A) = (↑u⁻¹ : A) :=
  congrArg (fun z : Aˣ => (↑z⁻¹ : A)) (Units.ext (u := Units.map f.toMonoidHom u) h)

/-- In the actual square-root ring, the involution preserves all cubic
coordinates except the covering coordinate. -/
theorem affineCubicCoordinates_odd (j : Fin 6) :
    gaussianSqrtOddAlgHom p (affineCubicCoordinates p j) =
      if j = 4 then -(affineCubicCoordinates p j) else (affineCubicCoordinates p j) := by
  let f := gaussianSqrtOddAlgHom p
  have hB (z : WeierstrassBase) : f (q p (openBase p z)) = q p (openBase p z) := by
    rw [show f (q p (openBase p z)) = q p (gaussianWeierstrassOddAlgHom p (openBase p z))
      from gaussianSqrtOdd_base p (openBase p z)]
    rw [gaussianWeierstrassOddAlgHom_base]
  have hS : f (q p (s p)) = q p (s p) := hB _
  have hX (u : Fin 4) : f (q p (x p u)) = q p (x p u) := hB _
  have h' : f (q p (s p - 1)) = q p (s p - 1) := by
    rw [map_sub, map_one, map_sub, map_one, hS]
  have hs : f (sUnit p : T p) = (sUnit p : T p) := by rw [sUnit_val, hS]
  have hs' : f (sMinusUnit p : T p) = (sMinusUnit p : T p) := by rw [sMinusUnit_val, h']
  have hf₀ : f (firstUnit p : T p) = (firstUnit p : T p) := by rw [firstUnit_val, hX]
  have ha : f (aUnit p : T p) = (aUnit p : T p) := by
    change f ((firstUnit p : T p) * (↑(sMinusUnit p)⁻¹ : T p)) = _
    rw [map_mul, hf₀, fixedUnit_inv _ _ hs']
    rfl
  have hA := fixedUnit_inv f (aUnit p) ha
  have hK : f (baseCoordinate p) = baseCoordinate p := by
    unfold baseCoordinate uCoordinate bCoordinate vCoordinate
    simp only [map_add, map_sub, map_mul, AlgHom.commutes, hX, hA, hS, fixedUnit_inv _ _ hs]
  have hCover : f (coveringCoordinate p) = -coveringCoordinate p := by
    let w := sUnit p * sMinusUnit p * aUnit p ^ 2
    have hw : f (w : T p) = (w : T p) := by
      simp only [w, Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow, hs, hs', ha]
    change f (gaussianSquareParameterOrdinate p * (↑w⁻¹ : T p)) =
      -(gaussianSquareParameterOrdinate p * (↑w⁻¹ : T p))
    rw [map_mul, show f (gaussianSquareParameterOrdinate p) = _
      from gaussianSquareParameterOrdinate_odd p, fixedUnit_inv _ _ hw, neg_mul]
  have hParameter : f (q p (weierstrassParameterUnit p : B p)) = q p (weierstrassParameterUnit p : B p) := by
    exact (gaussianSqrtOdd_base p (weierstrassParameterUnit p)).trans
      (congrArg (q p) (gaussianWeierstrassOdd_parameterUnit p))
  change f (affineCubicCoordinates p j) = _
  fin_cases j
  · simpa [affineCubicCoordinates] using hK
  · change f (bCoordinate p) = if (1 : Fin 6) = 4 then -bCoordinate p else bCoordinate p
    rw [if_neg (by decide)]
    simp only [bCoordinate, map_mul, hX, hA]
  · change f (fibreCoordinate p) = if (2 : Fin 6) = 4 then -fibreCoordinate p else fibreCoordinate p
    rw [if_neg (by decide)]
    simp only [fibreCoordinate, map_sub, map_mul, vCoordinate, hX, hA, hS, hK]
  · simpa [affineCubicCoordinates] using hS
  · simpa [affineCubicCoordinates] using hCover
  · let z := q p (weierstrassParameterUnit p : B p)
    change f (z ^ 2) = if (5 : Fin 6) = 4 then -(z ^ 2) else z ^ 2
    rw [if_neg (by decide), map_pow]
    exact congrArg (· ^ 2) hParameter

private theorem map_units_inv {R : Type*} [CommRing R] [Algebra ℂ R]
    (χ : R →ₐ[ℂ] ℂ) (u : Rˣ) : χ (↑u⁻¹ : R) = (χ (u : R))⁻¹ :=
  Units.val_inv_eq_inv_val (Units.map χ.toMonoidHom u)

private theorem originalChar_apply_native (χ : rootChar p) (z : B p) :
    (originalChar p χ) z = χ (q p z) := rfl

private theorem eval_aUnit (χ : rootChar p) :
    χ (aUnit p : T p) = pointA p (characterPoint p (originalChar p χ)) := by
  change χ ((firstUnit p : T p) * (↑(sMinusUnit p)⁻¹ : T p)) = _
  rw [map_mul, map_units_inv, firstUnit_val, sMinusUnit_val, ← originalChar_apply_native,
    ← originalChar_apply_native, map_sub, map_one, characterPoint_incidence]
  rfl

private theorem eval_scaled_incidence (χ : rootChar p) (j : Fin 4) :
    χ (q p (x p j) * (↑(aUnit p)⁻¹ : T p)) =
      pointV p (characterPoint p (originalChar p χ)) j / pointA p (characterPoint p (originalChar p χ)) := by
  rw [map_mul, map_units_inv, eval_aUnit, ← originalChar_apply_native, characterPoint_incidence, div_eq_mul_inv]

private theorem eval_bCoordinate (χ : rootChar p) :
    χ (bCoordinate p) = pointV p (characterPoint p (originalChar p χ)) 1 /
      pointA p (characterPoint p (originalChar p χ)) :=
  eval_scaled_incidence p χ 1

private theorem eval_uCoordinate (χ : rootChar p) :
    χ (uCoordinate p) = pointV p (characterPoint p (originalChar p χ)) 2 /
      pointA p (characterPoint p (originalChar p χ)) :=
  eval_scaled_incidence p χ 2

private theorem eval_vCoordinate (χ : rootChar p) :
    χ (vCoordinate p) = pointV p (characterPoint p (originalChar p χ)) 3 /
      pointA p (characterPoint p (originalChar p χ)) :=
  eval_scaled_incidence p χ 3

private theorem recoverInfinityBase_mul_inv (C : PlaneRows ℂ) (v : Fin 4 → ℂ) (s : ℂ) :
    let a := v 0 / (s - 1)
    (v 2 / a + C.entries 1 0 / C.entries 1 2 * s -
      (C.entries 0 0 - C.entries 0 1 * (v 1 / a) - C.entries 0 3 * (v 3 / a)) * (C.entries 0 2)⁻¹) *
        (s⁻¹ * (determinantRatio C)⁻¹) = recoverInfinityBase C v s := by
  simp only [recoverInfinityBase, div_eq_mul_inv, mul_inv_rev, mul_comm]

private theorem eval_baseCoordinate (χ : rootChar p) :
    χ (baseCoordinate p) = cubicBaseCoordinate (characterPoint p (originalChar p χ)) := by
  let w := characterPoint p (originalChar p χ)
  have hS : χ (q p (s p)) = w.val.s := (characterPoint_s p (originalChar p χ)).symm
  unfold baseCoordinate
  simp only [map_mul, map_add, map_sub, map_units_inv, AlgHom.commutes,
    Algebra.algebraMap_self, RingHom.id_apply, sUnit_val, hS, eval_bCoordinate, eval_uCoordinate, eval_vCoordinate]
  change _ = recoverInfinityBase (c p) (pointV p w) w.val.s
  exact recoverInfinityBase_mul_inv (c p) (pointV p w) w.val.s

private theorem eval_coveringCoordinate (χ : rootChar p) :
    χ (coveringCoordinate p) =
      cubicCoveringCoordinate (characterPoint p (originalChar p χ)) (chosenRoot p χ) := by
  let w := characterPoint p (originalChar p χ)
  have hD : (originalChar p χ) (gaussianOrdinateDenominator p) = pointD p w := by
    rw [gaussianOrdinateDenominator_val]
    simp only [map_mul, map_pow, map_sub, map_one, firstIncidenceProduct, map_prod,
      characterPoint_incidence, ← characterPoint_s]
    rfl
  have hY : (originalChar p χ) (gaussianNormalizedOrdinate p) = w.val.y / pointD p w := by
    unfold gaussianNormalizedOrdinate
    rw [map_mul, map_units_inv, hD, ← characterPoint_y, div_eq_mul_inv]
  unfold coveringCoordinate gaussianSquareParameterOrdinate
  simp only [map_mul, map_units_inv, Units.val_mul, Units.val_pow_eq_pow_val, map_pow,
    sUnit_val, sMinusUnit_val, eval_aUnit,
    gaussianSqrtRootUnit_val]
  rw [← originalChar_apply_native, ← originalChar_apply_native, ← originalChar_apply_native, hY]
  simp only [map_sub, map_one, ← characterPoint_s, cubicCoveringCoordinate, div_eq_mul_inv,
    mul_inv_rev]
  ring

theorem eval_affineCubicCoordinates (χ : rootChar p) :
    let w := characterPoint p (originalChar p χ)
    (fun j => χ (affineCubicCoordinates p j)) =
      ![cubicBaseCoordinate w, cubicLinearCoordinate w, cubicFibreCoordinate w, w.val.s,
        cubicCoveringCoordinate w (chosenRoot p χ), originalParameterValue w ^ 2] := by
  let w := characterPoint p (originalChar p χ)
  funext j
  fin_cases j
  · exact eval_baseCoordinate p χ
  · exact eval_scaled_incidence p χ 1
  · change χ (fibreCoordinate p) = cubicFibreCoordinate w
    simp only [fibreCoordinate, map_sub, map_mul, eval_baseCoordinate, ← originalChar_apply_native,
      ← characterPoint_s, eval_vCoordinate]
    rfl
  · rfl
  · exact eval_coveringCoordinate p χ
  · change χ (q p (weierstrassParameterUnit p : B p) ^ 2) = _
    rw [map_pow, ← originalChar_apply_native, ← character_originalParameterValue]
    rfl

private abbrev R := MvPolynomial (Fin 6) ℂ

def variableCoefficients : CubicCoefficients R :=
  { (coefficients (c p) 0).map (algebraMap ℂ R) with lambda := MvPolynomial.X 5 }

/-- The dehomogenization \(e_\infty=1\) of the precise projective
infinity equation, with the cubic coefficient still variable. -/
def algebraicCubicChartEquation : R :=
  infinityEquation (variableCoefficients p) (MvPolynomial.X 0) 1 (MvPolynomial.X 1)
    (MvPolynomial.X 2) (MvPolynomial.X 3) (MvPolynomial.X 4)

theorem eval_variableCoefficients (a : Fin 6 → ℂ) :
    (variableCoefficients p).map (MvPolynomial.aeval a) = coefficients (c p) (a 5) := by
  simp [variableCoefficients, CubicCoefficients.map, LinearCoefficients.map, coefficients]

theorem eval_cubicChartEquation (a : Fin 6 → ℂ) :
    MvPolynomial.aeval a (algebraicCubicChartEquation p) =
      infinityEquation (coefficients (c p) (a 5)) (a 0) 1 (a 1) (a 2) (a 3) (a 4) := by
  let F := MvPolynomial.aeval (R := ℂ) a
  calc
    _ = infinityEquation ((variableCoefficients p).map F.toRingHom) (F (MvPolynomial.X 0)) (F 1)
        (F (MvPolynomial.X 1)) (F (MvPolynomial.X 2)) (F (MvPolynomial.X 3)) (F (MvPolynomial.X 4)) :=
      map_infinityEquation F.toRingHom _ _ _ _ _ _ _
    _ = _ := by
      simp only [F, AlgHom.toRingHom_eq_coe, MvPolynomial.aeval_X, map_one]
      exact congrArg (fun A => infinityEquation A (a 0) 1 (a 1) (a 2) (a 3) (a 4))
        (eval_variableCoefficients p a)

private theorem sqrtChart_smooth :
    Smooth (affineSchemeOver ℂ (T p)).hom := by
  let f := gaussianSqrtChartMap p
  let : Etale f.left := gaussianSqrtChartMap_etale p
  let : Smooth (affineSchemeOver ℂ (B p)).hom := gaussianWeierstrassOpen_smooth p
  rw [← f.w]
  infer_instance

theorem sqrtRing_reduced : IsReduced (T p) := by
  have h : AlgebraicGeometry.IsReduced (Spec (.of (T p))) :=
    @OAI.ArithmeticGeometry.OrdinaryLocus.Openness.SmoothReduced.Construction.isReduced_smooth_over_field
      ℂ _ _ (affineSchemeOver ℂ (T p)).hom (sqrtChart_smooth p)
  exact (affine_isReduced_iff _).mp h

theorem gaussianSqrtRing_finiteType : Algebra.FiniteType ℂ (T p) := by
  let : Smooth (affineSchemeOver ℂ (T p)).hom := sqrtChart_smooth p
  exact RingHom.finiteType_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp
    (inferInstance : LocallyOfFiniteType (affineSchemeOver ℂ (T p)).hom))

/-- The specified regular functions satisfy the cubic equation in the
actual coordinate ring of the square-root chart. -/
theorem algebraicCubicChartEquation_zero (hp : Function.Injective p)
    (h₀ : (c p).entries 0 2 ≠ 0) (h₁ : (c p).entries 1 2 ≠ 0)
    (hdet : determinantRatio (c p) ≠ 0) :
    MvPolynomial.aeval (affineCubicCoordinates p) (algebraicCubicChartEquation p) = 0 := by
  let : Smooth (affineSchemeOver ℂ (T p)).hom := sqrtChart_smooth p
  let : IsReduced (T p) := sqrtRing_reduced p
  let : Algebra.FiniteType ℂ (T p) := gaussianSqrtRing_finiteType p
  apply MumfordUpstream.ComplexCharacterDetection.eq_zero_of_all_algebraHom (K := ℂ)
  intro χ
  have he : χ.comp (MvPolynomial.aeval (affineCubicCoordinates p)) =
      MvPolynomial.aeval (fun j => χ (affineCubicCoordinates p j)) := by
    apply MvPolynomial.algHom_ext
    intro j
    simp only [AlgHom.comp_apply, MvPolynomial.aeval_X]
  change (χ.comp (MvPolynomial.aeval (affineCubicCoordinates p))) (algebraicCubicChartEquation p) = 0
  rw [he, eval_affineCubicCoordinates p χ, eval_cubicChartEquation]
  exact cubicInfinityEquation_zero (characterPoint p (originalChar p χ)) hp h₀ h₁ hdet
    (chosenRoot p χ) (chosenRoot_sq p χ)

abbrev AlgebraicCubicChartRing := R ⧸ Ideal.span {algebraicCubicChartEquation p}

def cubicChartAlgHom (hp : Function.Injective p)
    (h₀ : (c p).entries 0 2 ≠ 0) (h₁ : (c p).entries 1 2 ≠ 0)
    (hdet : determinantRatio (c p) ≠ 0) : AlgebraicCubicChartRing p →ₐ[ℂ] T p :=
  Ideal.Quotient.liftₐ _
    (MvPolynomial.aeval (affineCubicCoordinates p))
    (by
      change Ideal.span {algebraicCubicChartEquation p} ≤
        RingHom.ker (MvPolynomial.aeval (affineCubicCoordinates p)).toRingHom
      rw [Ideal.span_singleton_le_iff_mem]
      exact algebraicCubicChartEquation_zero p hp h₀ h₁ hdet)

theorem cubicChartAlgHom_coordinate (hp : Function.Injective p)
    (h₀ : (c p).entries 0 2 ≠ 0) (h₁ : (c p).entries 1 2 ≠ 0)
    (hdet : determinantRatio (c p) ≠ 0) (j : Fin 6) :
    cubicChartAlgHom p hp h₀ h₁ hdet (Ideal.Quotient.mk _ (MvPolynomial.X j)) =
      affineCubicCoordinates p j :=
  MvPolynomial.aeval_X _ _

/-- The native algebraic map on the affine patch of the compact cubic
with the original Gaussian parameter squared. -/
def gaussianToAlgebraicCubicChart (hp : Function.Injective p)
    (h₀ : (c p).entries 0 2 ≠ 0) (h₁ : (c p).entries 1 2 ≠ 0)
    (hdet : determinantRatio (c p) ≠ 0) :
    affineSchemeOver ℂ (T p) ⟶ affineSchemeOver ℂ (AlgebraicCubicChartRing p) :=
  affineAlgHomOverSpecEquiv ℂ _ _ (cubicChartAlgHom p hp h₀ h₁ hdet)

def algebraicCubicChartParameter :
    affineSchemeOver ℂ (AlgebraicCubicChartRing p) ⟶ affineSchemeOver ℂ ℂ[X] :=
  affineAlgHomOverSpecEquiv ℂ _ _
    (Polynomial.aeval (Ideal.Quotient.mk _ (MvPolynomial.X 5) : AlgebraicCubicChartRing p))

/-- The square of the native Gaussian parameter is the pullback of the
cubic coefficient as an equality of scheme morphisms. -/
theorem gaussianToAlgebraicCubicChart_over_square (hp : Function.Injective p)
    (h₀ : (c p).entries 0 2 ≠ 0) (h₁ : (c p).entries 1 2 ≠ 0)
    (hdet : determinantRatio (c p) ≠ 0) :
    gaussianToAlgebraicCubicChart p hp h₀ h₁ hdet ≫ algebraicCubicChartParameter p =
      affineAlgHomOverSpecEquiv ℂ _ _ (Polynomial.aeval (q p (weierstrassParameterUnit p : B p) ^ 2)) := by
  apply Over.OverMorphism.ext
  simp only [gaussianToAlgebraicCubicChart, algebraicCubicChartParameter, Over.comp_left,
    affineAlgHomOverSpecEquiv_left]
  let g := cubicChartAlgHom p hp h₀ h₁ hdet
  let f : ℂ[X] →ₐ[ℂ] AlgebraicCubicChartRing p :=
    Polynomial.aeval (Ideal.Quotient.mk _ (MvPolynomial.X 5) : AlgebraicCubicChartRing p)
  have h : g.comp f = Polynomial.aeval (q p (weierstrassParameterUnit p : B p) ^ 2) := by
    apply Polynomial.algHom_ext
    simp only [f, AlgHom.comp_apply, Polynomial.aeval_X]
    change MvPolynomial.aeval (affineCubicCoordinates p) (MvPolynomial.X 5) = _
    rw [MvPolynomial.aeval_X]
    rfl
  calc
    _ = Spec.map (CommRingCat.ofHom (g.comp f).toRingHom) :=
      (Spec.map_comp (CommRingCat.ofHom f.toRingHom) (CommRingCat.ofHom g.toRingHom)).symm
    _ = _ := congrArg (fun k : ℂ[X] →ₐ[ℂ] T p => Spec.map (CommRingCat.ofHom k.toRingHom)) h

def gaussianWitnessToAlgebraicCubicChart :
    affineSchemeOver ℂ (T (witnessPoint ℂ)) ⟶
      affineSchemeOver ℂ (AlgebraicCubicChartRing (witnessPoint ℂ)) := by
  obtain ⟨h₀, h₁, hdet⟩ := witness_coefficients (K := ℂ)
  exact gaussianToAlgebraicCubicChart _ witnessPoint_injective h₀ h₁ hdet

#print axioms algebraicCubicChartEquation_zero
#print axioms gaussianToAlgebraicCubicChart
#print axioms gaussianToAlgebraicCubicChart_over_square
#print axioms gaussianWitnessToAlgebraicCubicChart
#print axioms affineCubicCoordinates_odd

end

end MumfordUpstream.GaussianCompactCubicChart
