import MumfordUpstream.GaussianCompactOrderedChart
import MumfordUpstream.CyclicPeriodUnbranchedDifferential
import Mathlib.RingTheory.TensorProduct.Basic

/-! The regular Gaussian parameter on the ordered affine open. -/

namespace MumfordUpstream.GaussianAuxiliaryCurves

open CategoryTheory Polynomial AlgebraicGeometry
open Mumford.Cubic Mumford.CyclicPeriodField
open MumfordUpstream.CyclicPeriodCompactCurve
open OAI.PiExponent
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section
open scoped BigOperators
open scoped TensorProduct

set_option backward.defeqAttrib.useBackward false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 160000
set_option synthInstance.maxSize 4000

abbrev OrderedCurveRing (p : IncidenceIndex → ℂ) := UnbranchedCoverRing .gaussian p

private abbrev R (p : IncidenceIndex → ℂ) := UnbranchedBaseRing .gaussian p

private theorem firstBranch_isUnit (p : IncidenceIndex → ℂ) :
    IsUnit (algebraMap ℂ[X] (R p) (firstBranchPolynomial p)) := by
  have h := IsLocalization.Away.algebraMap_isUnit (S := R p) (coverBranchPolynomial .gaussian p)
  have he : coverBranchPolynomial .gaussian p = firstBranchPolynomial p * lastBranchPolynomial p := by
    simp [coverBranchPolynomial, CoverType.firstExponent]
  have hmap : algebraMap ℂ[X] (R p) (coverBranchPolynomial .gaussian p) =
      algebraMap ℂ[X] (R p) (firstBranchPolynomial p) * algebraMap ℂ[X] (R p) (lastBranchPolynomial p) :=
    (congrArg (algebraMap ℂ[X] (R p)) he).trans (map_mul _ _ _)
  exact isUnit_of_mul_isUnit_left (hmap ▸ h)

def orderedCurveFirstBlock (p : IncidenceIndex → ℂ) : (OrderedCurveRing p)ˣ :=
  Units.map (algebraMap (R p) (OrderedCurveRing p)).toMonoidHom (firstBranch_isUnit p).unit

theorem orderedCurveFirstBlock_val (p : IncidenceIndex → ℂ) :
    (orderedCurveFirstBlock p : OrderedCurveRing p) =
      algebraMap (R p) (OrderedCurveRing p) (algebraMap ℂ[X] (R p) (firstBranchPolynomial p)) := by
  change algebraMap (R p) (OrderedCurveRing p) ((firstBranch_isUnit p).unit : R p) = _
  rw [(firstBranch_isUnit p).unit_spec]

/-- The regular unit contributed by each of the first three curve factors. -/
def curveParameterFactor (p : IncidenceIndex → ℂ) : (OrderedCurveRing p)ˣ :=
  unbranchedCoveringUnit .gaussian p ^ 2 * (orderedCurveFirstBlock p)⁻¹

def auxiliaryOpenDenominator : (b : AuxiliaryCurve) → AffineRing b
  | .E₀ => finiteParameterCoordinate .E₀
  | .E_g => finiteParameterCoordinate .E_g * (finiteParameterCoordinate .E_g - 1)

abbrev AuxiliaryOpenRing (b : AuxiliaryCurve) := Localization.Away (auxiliaryOpenDenominator b)

abbrev openCoordinateMap (b : AuxiliaryCurve) := algebraMap (AffineRing b) (AuxiliaryOpenRing b)

/-- The regular unit contributed by the Gaussian Weierstrass elliptic factor. -/
def ellipticParameterFactor : (AuxiliaryOpenRing .E₀)ˣ :=
  (IsLocalization.Away.algebraMap_isUnit (S := AuxiliaryOpenRing .E₀) (auxiliaryOpenDenominator .E₀)).unit

theorem ellipticParameterFactor_val :
    (ellipticParameterFactor : AuxiliaryOpenRing .E₀) = openCoordinateMap .E₀ (finiteParameterCoordinate .E₀) :=
  (IsLocalization.Away.algebraMap_isUnit (S := AuxiliaryOpenRing .E₀) (auxiliaryOpenDenominator .E₀)).unit_spec

private theorem gaussianProduct_isUnit :
    IsUnit (openCoordinateMap .E_g (finiteParameterCoordinate .E_g) *
      (openCoordinateMap .E_g (finiteParameterCoordinate .E_g) - 1)) := by
  simpa only [auxiliaryOpenDenominator, map_mul, map_sub, map_one] using
    (IsLocalization.Away.algebraMap_isUnit (S := AuxiliaryOpenRing .E_g) (auxiliaryOpenDenominator .E_g))

private theorem gaussianRoot_pow :
    openCoordinateMap .E_g (finiteRootCoordinate .E_g) ^ 4 =
      openCoordinateMap .E_g (finiteParameterCoordinate .E_g) *
        (openCoordinateMap .E_g (finiteParameterCoordinate .E_g) - 1) := by
  have h : AdjoinRoot.mk (affinePolynomial .E_g)
      (X ^ 4 - C ((X : ℂ[X]) * (X - 1))) = 0 := AdjoinRoot.mk_self
  rw [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, map_mul, map_sub, map_one] at h
  have he := congrArg (openCoordinateMap .E_g) (sub_eq_zero.mp h)
  simpa only [map_pow, map_mul, map_sub, map_one] using he

private def gaussianRootUnit : (AuxiliaryOpenRing .E_g)ˣ :=
  ((isUnit_pow_iff (by decide : (4 : ℕ) ≠ 0)).mp
    (by rw [gaussianRoot_pow]; exact gaussianProduct_isUnit)).unit

private def gaussianParameterMinusOneUnit : (AuxiliaryOpenRing .E_g)ˣ :=
  (isUnit_of_mul_isUnit_right gaussianProduct_isUnit).unit

private def gaussianParameterUnit : (AuxiliaryOpenRing .E_g)ˣ :=
  (isUnit_of_mul_isUnit_left gaussianProduct_isUnit).unit

def gaussianOriginalRootUnit : (AuxiliaryOpenRing .E_g)ˣ :=
  gaussianParameterUnit * gaussianParameterMinusOneUnit * gaussianRootUnit⁻¹

def gaussianParameterDenominatorUnit : (AuxiliaryOpenRing .E_g)ˣ :=
  gaussianParameterUnit ^ 2 * gaussianParameterMinusOneUnit

theorem gaussianParameterDenominatorUnit_val :
    (gaussianParameterDenominatorUnit : AuxiliaryOpenRing .E_g) =
      openCoordinateMap .E_g (finiteParameterCoordinate .E_g) ^ 2 *
        (openCoordinateMap .E_g (finiteParameterCoordinate .E_g) - 1) := by
  unfold gaussianParameterDenominatorUnit
  rw [Units.val_mul, Units.val_pow_eq_pow_val]
  congr 2

/-- The second elliptic factor contributes `(s−1)/u²`, where `u⁴=s(s−1)`.
This equals `z_g²/(s²(s−1))` in the original coordinates. -/
def gaussianParameterFactor : (AuxiliaryOpenRing .E_g)ˣ :=
  gaussianParameterMinusOneUnit * gaussianRootUnit⁻¹ ^ 2

theorem gaussianParameterFactor_mul_denominator :
    gaussianParameterFactor * gaussianParameterDenominatorUnit = gaussianOriginalRootUnit ^ 2 := by
  simp only [gaussianParameterFactor, gaussianParameterDenominatorUnit, gaussianOriginalRootUnit, pow_two]
  ac_rfl

theorem curveParameterFactor_mul_firstBlock (p : IncidenceIndex → ℂ) :
    curveParameterFactor p * orderedCurveFirstBlock p = unbranchedCoveringUnit .gaussian p ^ 2 := by
  simp [curveParameterFactor]

section ParameterMorphism

variable {T : Type} [CommRing T] [Algebra ℂ T]

/-- Multiply the five actual coordinate units after the specified affine
pullback maps. In an affine product these maps are the factor inclusions. -/
def orderedParameterUnit (p : IncidenceIndex → ℂ) (f : Fin 3 → OrderedCurveRing p →ₐ[ℂ] T)
    (g₀ : AuxiliaryOpenRing .E₀ →ₐ[ℂ] T) (g_g : AuxiliaryOpenRing .E_g →ₐ[ℂ] T) : Tˣ :=
  Units.map g₀.toMonoidHom ellipticParameterFactor * Units.map g_g.toMonoidHom gaussianParameterFactor *
    ∏ i, Units.map (f i).toMonoidHom (curveParameterFactor p)

/-- The ordered regular parameter satisfies the original homogeneous
equation `c P₄ s²(s−1) = (w₁w₂w₃z_g)² x₀` over any coefficient algebra. -/
theorem orderedParameterUnit_mul_denominator (p : IncidenceIndex → ℂ) (f : Fin 3 → OrderedCurveRing p →ₐ[ℂ] T)
    (g₀ : AuxiliaryOpenRing .E₀ →ₐ[ℂ] T) (g_g : AuxiliaryOpenRing .E_g →ₐ[ℂ] T) :
    orderedParameterUnit p f g₀ g_g * (Units.map g_g.toMonoidHom gaussianParameterDenominatorUnit *
      ∏ i, Units.map (f i).toMonoidHom (orderedCurveFirstBlock p)) =
    ((∏ i, Units.map (f i).toMonoidHom (unbranchedCoveringUnit .gaussian p)) *
      Units.map g_g.toMonoidHom gaussianOriginalRootUnit) ^ 2 * Units.map g₀.toMonoidHom ellipticParameterFactor := by
  simp only [orderedParameterUnit]
  rw [show
    Units.map g₀.toMonoidHom ellipticParameterFactor * Units.map g_g.toMonoidHom gaussianParameterFactor *
       (∏ i, Units.map (f i).toMonoidHom (curveParameterFactor p)) *
       (Units.map g_g.toMonoidHom gaussianParameterDenominatorUnit *
         ∏ i, Units.map (f i).toMonoidHom (orderedCurveFirstBlock p)) =
    (Units.map g_g.toMonoidHom gaussianParameterFactor * Units.map g_g.toMonoidHom gaussianParameterDenominatorUnit) *
      ((∏ i, Units.map (f i).toMonoidHom (curveParameterFactor p)) *
        ∏ i, Units.map (f i).toMonoidHom (orderedCurveFirstBlock p)) *
      Units.map g₀.toMonoidHom ellipticParameterFactor by ac_rfl]
  simp only [← map_mul, gaussianParameterFactor_mul_denominator, ← Finset.prod_mul_distrib,
    curveParameterFactor_mul_firstBlock, map_pow, Finset.prod_pow, mul_pow]
  ac_rfl

abbrev ParameterUnitRing := Localization.Away (X : ℂ[X])

private theorem parameter_aeval_isUnit (u : Tˣ) : IsUnit (Polynomial.aeval (↑u : T) (X : ℂ[X])) := by
  rw [Polynomial.aeval_X]
  exact u.isUnit

def unitParameterAlgHom (u : Tˣ) : ParameterUnitRing →ₐ[ℂ] T :=
  IsLocalization.Away.liftAlgHom (X : ℂ[X]) (parameter_aeval_isUnit u)

/-- The actual punctured finite parameter chart inside the projective line. -/
def parameterUnitChartOver : affineSchemeOver ℂ ParameterUnitRing ⟶ compactPeriodParameterLine :=
  affineAlgHomOverSpecEquiv ℂ ℂ[X] ParameterUnitRing (Algebra.algHom ℂ ℂ[X] ParameterUnitRing) ≫
    finiteParameterChartOver

def unitParameterMorphism (u : Tˣ) : affineSchemeOver ℂ T ⟶ compactPeriodParameterLine :=
  affineAlgHomOverSpecEquiv ℂ _ _ (unitParameterAlgHom u) ≫ parameterUnitChartOver

theorem unitParameterMorphism_eq_finite (u : Tˣ) :
    unitParameterMorphism u = affineAlgHomOverSpecEquiv ℂ ℂ[X] T (Polynomial.aeval (↑u : T)) ≫
      finiteParameterChartOver := by
  unfold unitParameterMorphism parameterUnitChartOver
  rw [← Category.assoc]
  congr 1
  apply Over.OverMorphism.ext
  simp only [Over.comp_left, affineAlgHomOverSpecEquiv_left]
  let a : ℂ[X] →+* ParameterUnitRing := algebraMap ℂ[X] ParameterUnitRing
  let b := (unitParameterAlgHom u).toRingHom
  calc
    _ = Spec.map (CommRingCat.ofHom (b.comp a)) := (Spec.map_comp (CommRingCat.ofHom a) (CommRingCat.ofHom b)).symm
    _ = _ := congrArg (fun f : ℂ[X] →+* T => Spec.map (CommRingCat.ofHom f))
      (IsLocalization.Away.lift_comp (S := ParameterUnitRing) (X : ℂ[X]) (parameter_aeval_isUnit u))

theorem unitParameterMorphism_comap_value {K : Type} [CommRing K] [Algebra ℂ K]
    (x : T →ₐ[ℂ] K) (u : Tˣ) (c : K) (hc : x ↑u = c) :
    affineAlgHomOverSpecEquiv ℂ T K x ≫ unitParameterMorphism u =
      affineAlgHomOverSpecEquiv ℂ ℂ[X] K (Polynomial.aeval c) ≫ finiteParameterChartOver := by
  rw [unitParameterMorphism_eq_finite, ← Category.assoc]
  congr 1
  apply Over.OverMorphism.ext
  simp only [Over.comp_left, affineAlgHomOverSpecEquiv_left]
  let a : ℂ[X] →ₐ[ℂ] T := Polynomial.aeval (↑u : T)
  have h : x.comp a = Polynomial.aeval c := by
    apply Polynomial.algHom_ext
    simpa only [a, AlgHom.comp_apply, Polynomial.aeval_X] using hc
  calc
    _ = Spec.map (CommRingCat.ofHom (x.comp a).toRingHom) :=
      (Spec.map_comp (CommRingCat.ofHom a.toRingHom) (CommRingCat.ofHom x.toRingHom)).symm
    _ = _ := congrArg (fun f : ℂ[X] →ₐ[ℂ] K => Spec.map (CommRingCat.ofHom f.toRingHom)) h

/-- Pullback to any field chart gives the literal quotient of the original
numerator and denominator. For a generic stalk this is the function-field
value used in the separated equality. -/
theorem orderedParameterMorphism_field_value
    {K : Type} [Field K] [Algebra ℂ K] (x : T →ₐ[ℂ] K)
    (p : IncidenceIndex → ℂ) (f : Fin 3 → OrderedCurveRing p →ₐ[ℂ] T)
    (g₀ : AuxiliaryOpenRing .E₀ →ₐ[ℂ] T) (g_g : AuxiliaryOpenRing .E_g →ₐ[ℂ] T) :
    let d := Units.map g_g.toMonoidHom gaussianParameterDenominatorUnit *
      ∏ i, Units.map (f i).toMonoidHom (orderedCurveFirstBlock p)
    let n := ((∏ i, Units.map (f i).toMonoidHom (unbranchedCoveringUnit .gaussian p)) *
      Units.map g_g.toMonoidHom gaussianOriginalRootUnit) ^ 2 * Units.map g₀.toMonoidHom ellipticParameterFactor
    affineAlgHomOverSpecEquiv ℂ T K x ≫ unitParameterMorphism (orderedParameterUnit p f g₀ g_g) =
      affineAlgHomOverSpecEquiv ℂ ℂ[X] K (Polynomial.aeval (x ↑n / x ↑d)) ≫ finiteParameterChartOver := by
  intro d n
  have h : orderedParameterUnit p f g₀ g_g * d = n := orderedParameterUnit_mul_denominator p f g₀ g_g
  have hd : x (d : T) ≠ 0 := (Units.map x.toMonoidHom d).ne_zero
  apply unitParameterMorphism_comap_value
  apply (eq_div_iff hd).mpr
  have hv := congrArg (fun u : Tˣ => x (u : T)) h
  rwa [Units.val_mul, map_mul] at hv

/-- At an ordinary point the regular parameter is the actual value of the
ordered unit, a finite and nonzero number. -/
theorem unitParameterMorphism_point (u : Tˣ) (x : affineComplexPoints T) :
    schemeComplexPoints.map (unitParameterMorphism u) (affineSchemePointEquiv T x) =
      finiteParameterPoint (x ↑u) ∧ x ↑u ≠ 0 := by
  refine ⟨?_, (Units.map x.toMonoidHom u).ne_zero⟩
  rw [unitParameterMorphism_eq_finite]
  have h : affineComplexPoints.comap (Polynomial.aeval (↑u : T)) x = Polynomial.aeval (x ↑u) := by
    apply Polynomial.algHom_ext
    simp [affineComplexPoints.comap]
  change affineSchemePointEquiv T x ≫ (_ ≫ finiteParameterChartOver) =
    affineSchemePointEquiv ℂ[X] (Polynomial.aeval (x ↑u)) ≫ finiteParameterChartOver
  rw [← Category.assoc, ← affineSchemePointEquiv_comap, h]

/-- Equality with the regular parameter map is determined at the generic
point of any integral pullback chart. -/
theorem eq_unitParameterMorphism_of_generic
    {X : Over OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace.complexBase} [IsIntegral X.left]
    (a : X ⟶ affineSchemeOver ℂ T) (φ : X ⟶ compactPeriodParameterLine) (u : Tˣ)
    (h : X.left.fromSpecStalk (genericPoint X.left) ≫ φ.left =
      X.left.fromSpecStalk (genericPoint X.left) ≫ (a ≫ unitParameterMorphism u).left) :
    φ = a ≫ unitParameterMorphism u := by
  apply Over.OverMorphism.ext
  let j := X.left.fromSpecStalk (genericPoint X.left)
  let : IsDominant j := ⟨by
    have hden : Dense ({genericPoint X.left} : Set X.left) := dense_iff_closure_eq.mpr (genericPoint_spec X.left)
    exact hden.mono (Set.singleton_subset_iff.mpr ⟨_, X.left.fromSpecStalk_closedPoint⟩)⟩
  let : IsSeparated (ProjectiveLine.structureMap ℂ) := inferInstance
  exact ext_of_isDominant_of_isSeparated (ProjectiveLine.structureMap ℂ)
    ((Over.w φ).trans (Over.w (a ≫ unitParameterMorphism u)).symm) j h

end ParameterMorphism

private abbrev AuxTensor := AuxiliaryOpenRing .E₀ ⊗[ℂ] AuxiliaryOpenRing .E_g

private instance auxTensorCommRing : CommRing AuxTensor :=
  Algebra.TensorProduct.instCommRing (R := ℂ) (A := AuxiliaryOpenRing .E₀) (B := AuxiliaryOpenRing .E_g)

private instance auxTensorAlgebra : Algebra ℂ AuxTensor :=
  Algebra.TensorProduct.instAlgebra (R := ℂ) (A := AuxiliaryOpenRing .E₀) (B := AuxiliaryOpenRing .E_g)

private abbrev FirstTensor (p : IncidenceIndex → ℂ) := OrderedCurveRing p ⊗[ℂ] AuxTensor

private instance firstTensorCommRing (p : IncidenceIndex → ℂ) : CommRing (FirstTensor p) :=
  Algebra.TensorProduct.instCommRing (R := ℂ) (A := OrderedCurveRing p) (B := AuxTensor)

private instance firstTensorAlgebra (p : IncidenceIndex → ℂ) : Algebra ℂ (FirstTensor p) :=
  Algebra.TensorProduct.instAlgebra (R := ℂ) (A := OrderedCurveRing p) (B := AuxTensor)

private abbrev SecondTensor (p : IncidenceIndex → ℂ) := OrderedCurveRing p ⊗[ℂ] FirstTensor p

private instance secondTensorCommRing (p : IncidenceIndex → ℂ) : CommRing (SecondTensor p) :=
  Algebra.TensorProduct.instCommRing (R := ℂ) (A := OrderedCurveRing p) (B := FirstTensor p)

private instance secondTensorAlgebra (p : IncidenceIndex → ℂ) : Algebra ℂ (SecondTensor p) :=
  Algebra.TensorProduct.instAlgebra (R := ℂ) (A := OrderedCurveRing p) (B := FirstTensor p)

/-- The iterated affine product of the five original open curve factors. -/
abbrev OrderedAffineRing (p : IncidenceIndex → ℂ) := OrderedCurveRing p ⊗[ℂ] SecondTensor p

instance orderedAffineRingCommRing (p : IncidenceIndex → ℂ) : CommRing (OrderedAffineRing p) :=
  Algebra.TensorProduct.instCommRing (R := ℂ) (A := OrderedCurveRing p) (B := SecondTensor p)

instance orderedAffineRingAlgebra (p : IncidenceIndex → ℂ) : Algebra ℂ (OrderedAffineRing p) :=
  Algebra.TensorProduct.instAlgebra (R := ℂ) (A := OrderedCurveRing p) (B := SecondTensor p)

open Algebra.TensorProduct in
private def firstTwoRightInclusion (p : IncidenceIndex → ℂ) : FirstTensor p →ₐ[ℂ] OrderedAffineRing p :=
  (includeRight : SecondTensor p →ₐ[ℂ] OrderedAffineRing p).comp includeRight

open Algebra.TensorProduct in
def orderedCurveAffineInclusion (p : IncidenceIndex → ℂ) : Fin 3 → OrderedCurveRing p →ₐ[ℂ] OrderedAffineRing p :=
  ![includeLeft, (includeRight : SecondTensor p →ₐ[ℂ] OrderedAffineRing p).comp includeLeft,
    (firstTwoRightInclusion p).comp includeLeft]

open Algebra.TensorProduct in
private def auxiliaryAffineInclusion (p : IncidenceIndex → ℂ) : AuxTensor →ₐ[ℂ] OrderedAffineRing p :=
  (firstTwoRightInclusion p).comp includeRight

open Algebra.TensorProduct in
def ellipticAffineInclusion (p : IncidenceIndex → ℂ) : AuxiliaryOpenRing .E₀ →ₐ[ℂ] OrderedAffineRing p :=
  (auxiliaryAffineInclusion p).comp includeLeft

open Algebra.TensorProduct in
def gaussianAffineInclusion (p : IncidenceIndex → ℂ) : AuxiliaryOpenRing .E_g →ₐ[ℂ] OrderedAffineRing p :=
  (auxiliaryAffineInclusion p).comp includeRight

def gaussianOrderedAffineParameterUnit (p : IncidenceIndex → ℂ) : (OrderedAffineRing p)ˣ :=
  orderedParameterUnit p (orderedCurveAffineInclusion p) (ellipticAffineInclusion p) (gaussianAffineInclusion p)

/-- The regular parameter morphism on the native product of the ordered
affine factors. It factors through the punctured finite parameter line. -/
def gaussianOrderedAffineParameter (p : IncidenceIndex → ℂ) :
    affineSchemeOver ℂ (OrderedAffineRing p) ⟶ compactPeriodParameterLine :=
  unitParameterMorphism (gaussianOrderedAffineParameterUnit p)

private theorem character_unit_inv {A : Type} [CommRing A] [Algebra ℂ A]
    (x : affineComplexPoints A) (u : Aˣ) : x (↑u⁻¹ : A) = (x ↑u)⁻¹ := by
  change ((Units.map x.toMonoidHom u⁻¹ : ℂˣ) : ℂ) = _
  rw [map_inv, Units.val_inv_eq_inv_val]
  rfl

/-- The first-block unit evaluates to the product of the four actual
ordered branch differences. -/
theorem orderedCurveFirstBlock_eval (p : IncidenceIndex → ℂ) (x : affineComplexPoints (OrderedCurveRing p)) :
    x ↑(orderedCurveFirstBlock p) = ∏ j : Fin 4, (x (unbranchedParameterCoordinate .gaussian p) - p (.inl j)) := by
  let t := x (unbranchedParameterCoordinate .gaussian p)
  have h : x.comp (Algebra.algHom ℂ ℂ[X] (OrderedCurveRing p)) = Polynomial.aeval t := by
    apply Polynomial.algHom_ext
    rw [Polynomial.aeval_X]
    change x (algebraMap ℂ[X] (OrderedCurveRing p) X) = _
    rw [IsScalarTower.algebraMap_apply ℂ[X] (R p) (OrderedCurveRing p)]
    rfl
  have he := congrArg (fun f : ℂ[X] →ₐ[ℂ] ℂ => f (firstBranchPolynomial p)) h
  change x (algebraMap ℂ[X] (OrderedCurveRing p) (firstBranchPolynomial p)) =
    Polynomial.aeval t (firstBranchPolynomial p) at he
  rw [IsScalarTower.algebraMap_apply ℂ[X] (R p) (OrderedCurveRing p), ← orderedCurveFirstBlock_val] at he
  simpa [firstBranchPolynomial, Polynomial.aeval_def, Polynomial.eval₂_id, Polynomial.eval_prod, t] using he

theorem curveParameterFactor_eval (p : IncidenceIndex → ℂ) (x : affineComplexPoints (OrderedCurveRing p)) :
    x ↑(curveParameterFactor p) = x (unbranchedCoveringCoordinate .gaussian p) ^ 2 /
      ∏ j : Fin 4, (x (unbranchedParameterCoordinate .gaussian p) - p (.inl j)) := by
  unfold curveParameterFactor
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow, character_unit_inv,
    unbranchedCoveringUnit_val, orderedCurveFirstBlock_eval, div_eq_mul_inv]

theorem gaussianParameterFactor_eval (x : affineComplexPoints (AuxiliaryOpenRing .E_g)) :
    let s := x (openCoordinateMap .E_g (finiteParameterCoordinate .E_g))
    let u := x (openCoordinateMap .E_g (finiteRootCoordinate .E_g))
    let z_g := s * (s - 1) / u
    x ↑gaussianParameterFactor = z_g ^ 2 / (s ^ 2 * (s - 1)) := by
  dsimp only
  let s := x (openCoordinateMap .E_g (finiteParameterCoordinate .E_g))
  let u := x (openCoordinateMap .E_g (finiteRootCoordinate .E_g))
  have hminus : (gaussianParameterMinusOneUnit : AuxiliaryOpenRing .E_g) =
      openCoordinateMap .E_g (finiteParameterCoordinate .E_g) - 1 :=
    (isUnit_of_mul_isUnit_right gaussianProduct_isUnit).unit_spec
  have hroot : (gaussianRootUnit : AuxiliaryOpenRing .E_g) = openCoordinateMap .E_g (finiteRootCoordinate .E_g) := by
    unfold gaussianRootUnit
    exact IsUnit.unit_spec _
  have hunit : s * (s - 1) ≠ 0 := by
    simpa only [map_mul, map_sub, map_one, s] using (gaussianProduct_isUnit.map x).ne_zero
  have hu : u ≠ 0 := by
    have hz : x (↑gaussianRootUnit : AuxiliaryOpenRing .E_g) ≠ 0 :=
      (Units.map x.toMonoidHom gaussianRootUnit).ne_zero
    rwa [hroot] at hz
  have hs : s ≠ 0 := fun h => hunit (by rw [h, zero_mul])
  have hs₁ : s - 1 ≠ 0 := fun h => hunit (by rw [h, mul_zero])
  unfold gaussianParameterFactor
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow, character_unit_inv, hminus, hroot, map_sub,
    map_one]
  change (s - 1) * u⁻¹ ^ 2 = (s * (s - 1) / u) ^ 2 / (s ^ 2 * (s - 1))
  field_simp [hu, hs, hs₁]

/-- The regular native unit has precisely the factorized coordinate formula
of the Gaussian quotient, evaluated at the five actual affine projections. -/
theorem gaussianOrderedAffineParameterUnit_eval (p : IncidenceIndex → ℂ)
    (x : affineComplexPoints (OrderedAffineRing p)) :
    let C (i : Fin 3) := x.comp (orderedCurveAffineInclusion p i)
    let E₀ := x.comp (ellipticAffineInclusion p)
    let E_g := x.comp (gaussianAffineInclusion p)
    let x₀ := E₀ (openCoordinateMap .E₀ (finiteParameterCoordinate .E₀))
    let s := E_g (openCoordinateMap .E_g (finiteParameterCoordinate .E_g))
    let u := E_g (openCoordinateMap .E_g (finiteRootCoordinate .E_g))
    let z_g := s * (s - 1) / u
    x ↑(gaussianOrderedAffineParameterUnit p) =
      x₀ * (z_g ^ 2 / (s ^ 2 * (s - 1))) * ∏ i : Fin 3,
        C i (unbranchedCoveringCoordinate .gaussian p) ^ 2 /
          ∏ j : Fin 4, (C i (unbranchedParameterCoordinate .gaussian p) - p (.inl j)) := by
  dsimp only
  unfold gaussianOrderedAffineParameterUnit orderedParameterUnit
  have hprod := map_prod ((Units.coeHom ℂ).comp (Units.map x.toMonoidHom))
    (fun i : Fin 3 => Units.map (orderedCurveAffineInclusion p i).toMonoidHom (curveParameterFactor p)) Finset.univ
  change x ↑(∏ i : Fin 3, Units.map (orderedCurveAffineInclusion p i).toMonoidHom (curveParameterFactor p)) =
    ∏ i : Fin 3, (x.comp (orderedCurveAffineInclusion p i)) ↑(curveParameterFactor p) at hprod
  simp only [Units.val_mul, map_mul, hprod, curveParameterFactor_eval, Units.coe_map]
  rw [ellipticParameterFactor_val, ← gaussianParameterFactor_eval (x.comp (gaussianAffineInclusion p))]
  rfl

#print axioms orderedParameterUnit
#print axioms orderedParameterUnit_mul_denominator
#print axioms orderedParameterMorphism_field_value
#print axioms unitParameterMorphism_point
#print axioms eq_unitParameterMorphism_of_generic
#print axioms gaussianOrderedAffineParameter
#print axioms gaussianOrderedAffineParameterUnit_eval

end

end MumfordUpstream.GaussianAuxiliaryCurves
