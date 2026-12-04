import MumfordUpstream.GaussianNativeCubicPoints
import MumfordUpstream.ComplexCharacterDetection

/-! The precise open of the algebraic cubic chart reached by the
original regular Gaussian coordinates. -/

namespace MumfordUpstream.GaussianCompactCubicChart

open AlgebraicGeometry CategoryTheory Limits Polynomial
open Mumford.Cubic Mumford.CubicPlaneConfiguration Mumford.CubicDivisorTransition
open Mumford.GaussianCubicInfinityChart MumfordUpstream.GaussianWeierstrassScheme
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints

noncomputable section

set_option maxHeartbeats 440000

variable (p : IncidenceIndex → ℂ)

private abbrev S := AlgebraicCubicChartRing p
private abbrev R := MvPolynomial (Fin 6) ℂ
private abbrev I := Ideal.span {algebraicCubicChartEquation p}
private abbrev J := Ideal.Quotient.mkₐ ℂ (I p)

private def incidenceCoordinates (j : Fin 4) : S p :=
  let C := variableCoefficients p
  let v : Fin 4 → R :=
    ![MvPolynomial.X 3 - 1, MvPolynomial.X 1,
      infinityLinear C.u (MvPolynomial.X 0) 1 (MvPolynomial.X 1) (MvPolynomial.X 2) (MvPolynomial.X 3),
      infinityLinear C.v (MvPolynomial.X 0) 1 (MvPolynomial.X 1) (MvPolynomial.X 2) (MvPolynomial.X 3)]
  J p (v j)

private def cubicInterpolation : (S p)[X] :=
  ∑ j : Fin 4, C (incidenceCoordinates p j) *
    (Lagrange.basis Finset.univ (p ∘ Sum.inl) j).map (algebraMap ℂ (S p))

/-- The actual polynomial defining the marked open inside the cubic
chart. It inverts the original incidence products, the two auxiliary
branch coordinates, and the leading coefficient used to make the
interpolated cubic monic. -/
def markedCubicDenominator : S p :=
  (cubicInterpolation p).coeff 3 *
    (∏ j : IncidenceIndex, (cubicInterpolation p).eval (algebraMap ℂ (S p) (p j))) *
    J p (MvPolynomial.X 3) * (J p (MvPolynomial.X 3) - 1)

abbrev MarkedAlgebraicCubicChartRing := Localization.Away (markedCubicDenominator p)

def markedAlgebraicCubicChartOpen :
    affineSchemeOver ℂ (MarkedAlgebraicCubicChartRing p) ⟶ affineSchemeOver ℂ (S p) :=
  affineAlgHomOverSpecEquiv ℂ _ _ (Algebra.algHom ℂ (S p) (MarkedAlgebraicCubicChartRing p))

theorem markedAlgebraicCubicChartOpen_isOpenImmersion :
    IsOpenImmersion (markedAlgebraicCubicChartOpen p).left := by
  change IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap (S p) (MarkedAlgebraicCubicChartRing p))))
  exact Scheme.isOpenImmersion_SpecMap_localizationAway (R := .of (S p)) (markedCubicDenominator p)

private theorem map_infinityLinear {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (C : LinearCoefficients A) (k e b v s : A) :
    f (infinityLinear C k e b v s) = infinityLinear (C.map f) (f k) (f e) (f b) (f v) (f s) := by
  simp only [infinityLinear, LinearCoefficients.map, map_add, map_mul]

private theorem eval_incidenceCoordinates (χ : S p →ₐ[ℂ] ℂ) (j : Fin 4) :
    let x (k : Fin 6) := χ (J p (MvPolynomial.X k))
    χ (incidenceCoordinates p j) =
      infinityIncidence (branchPlaneRows p) (x 0) (x 1) (x 2) (x 3) j := by
  let f := χ.comp (J p)
  let x (k : Fin 6) := χ (J p (MvPolynomial.X k))
  have hx : ∀ j : Fin 6, f (MvPolynomial.X j) = x j := fun _ => rfl
  have hf₀ : f = MvPolynomial.aeval x := MvPolynomial.algHom_ext fun j =>
    (hx j).trans (MvPolynomial.aeval_X x j).symm
  have hf : (variableCoefficients p).map f.toRingHom = coefficients (branchPlaneRows p) (x 5) :=
    (congrArg (fun g : R →ₐ[ℂ] ℂ => (variableCoefficients p).map g) hf₀).trans
      (eval_variableCoefficients p x)
  fin_cases j
  · change f (MvPolynomial.X 3 - 1) = x 3 - 1
    simp only [map_sub, map_one]
    rfl
  · rfl
  · change f (infinityLinear (variableCoefficients p).u (MvPolynomial.X 0) 1
      (MvPolynomial.X 1) (MvPolynomial.X 2) (MvPolynomial.X 3)) =
      infinityLinear (uCoefficients (branchPlaneRows p)) (x 0) 1 (x 1) (x 2) (x 3)
    have h := map_infinityLinear f.toRingHom (variableCoefficients p).u (MvPolynomial.X 0) 1
      (MvPolynomial.X 1) (MvPolynomial.X 2) (MvPolynomial.X 3)
    change f (infinityLinear (variableCoefficients p).u _ _ _ _ _) =
      infinityLinear ((variableCoefficients p).map f.toRingHom).u
        (f (MvPolynomial.X 0)) (f 1) (f (MvPolynomial.X 1)) (f (MvPolynomial.X 2)) (f (MvPolynomial.X 3)) at h
    rw [hf, hx, hx, hx, hx, map_one] at h
    exact h
  · change f (infinityLinear (variableCoefficients p).v (MvPolynomial.X 0) 1
      (MvPolynomial.X 1) (MvPolynomial.X 2) (MvPolynomial.X 3)) =
      infinityLinear vCoefficients (x 0) 1 (x 1) (x 2) (x 3)
    have h := map_infinityLinear f.toRingHom (variableCoefficients p).v (MvPolynomial.X 0) 1
      (MvPolynomial.X 1) (MvPolynomial.X 2) (MvPolynomial.X 3)
    change f (infinityLinear (variableCoefficients p).v _ _ _ _ _) =
      infinityLinear ((variableCoefficients p).map f.toRingHom).v
        (f (MvPolynomial.X 0)) (f 1) (f (MvPolynomial.X 1)) (f (MvPolynomial.X 2)) (f (MvPolynomial.X 3)) at h
    rw [hf, hx, hx, hx, hx, map_one] at h
    exact h

private theorem map_interpolation_sum {A : Type*} [CommRing A] [Algebra ℂ A]
    (χ : A →ₐ[ℂ] ℂ) (t : Fin 4 → ℂ) (a : Fin 4 → A) :
    (∑ j, C (a j) * (Lagrange.basis Finset.univ t j).map (algebraMap ℂ A)).map χ.toRingHom =
      Lagrange.interpolate Finset.univ t (fun j => χ (a j)) := by
  classical
  change _ = ∑ j, C (χ (a j)) * Lagrange.basis Finset.univ t j
  rw [Polynomial.map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_map]
  have h : χ.toRingHom.comp (algebraMap ℂ A) = RingHom.id ℂ :=
    RingHom.ext (fun a => χ.commutes a)
  rw [h, Polynomial.map_id]
  rfl

private theorem eval_cubicInterpolation (χ : S p →ₐ[ℂ] ℂ) :
    let x (k : Fin 6) := χ (J p (MvPolynomial.X k))
    (cubicInterpolation p).map χ.toRingHom =
      Lagrange.interpolate Finset.univ (p ∘ Sum.inl)
        (infinityIncidence (branchPlaneRows p) (x 0) (x 1) (x 2) (x 3)) := by
  let x (k : Fin 6) := χ (J p (MvPolynomial.X k))
  change (cubicInterpolation p).map χ.toRingHom =
      Lagrange.interpolate Finset.univ (p ∘ Sum.inl)
        (infinityIncidence (branchPlaneRows p) (x 0) (x 1) (x 2) (x 3))
  have h := map_interpolation_sum χ (p ∘ Sum.inl) (incidenceCoordinates p)
  change (cubicInterpolation p).map χ.toRingHom =
    Lagrange.interpolate Finset.univ (p ∘ Sum.inl) (fun j => χ (incidenceCoordinates p j)) at h
  have hv : (fun j => χ (incidenceCoordinates p j)) =
      infinityIncidence (branchPlaneRows p) (x 0) (x 1) (x 2) (x 3) :=
    funext (eval_incidenceCoordinates p χ)
  exact h.trans (congrArg (Lagrange.interpolate Finset.univ (p ∘ Sum.inl)) hv)

private theorem eval_cubicInterpolation_at (χ : S p →ₐ[ℂ] ℂ) (j : IncidenceIndex) :
    ((cubicInterpolation p).map χ.toRingHom).eval (p j) =
      χ ((cubicInterpolation p).eval (algebraMap ℂ (S p) (p j))) := by
  calc
    _ = (cubicInterpolation p).eval₂ χ.toRingHom (χ (algebraMap ℂ (S p) (p j))) := by
      rw [Polynomial.eval_map, χ.commutes, Algebra.algebraMap_self, RingHom.id_apply]
    _ = _ := Polynomial.eval₂_hom _ _

/-- A character of the marked principal open has all the exact coordinate
inequalities used in the inverse formulas. -/
theorem markedCubicCharacter_nonvanishing (χ : MarkedAlgebraicCubicChartRing p →ₐ[ℂ] ℂ) :
    let θ := χ.comp (Algebra.algHom ℂ (S p) (MarkedAlgebraicCubicChartRing p))
    let x (k : Fin 6) := θ (J p (MvPolynomial.X k))
    let F := Lagrange.interpolate Finset.univ (p ∘ Sum.inl)
      (infinityIncidence (branchPlaneRows p) (x 0) (x 1) (x 2) (x 3))
    (∀ j, F.eval (p j) ≠ 0) ∧ F.coeff 3 ≠ 0 ∧ x 3 ≠ 0 ∧ x 3 ≠ 1 := by
  let θ := χ.comp (Algebra.algHom ℂ (S p) (MarkedAlgebraicCubicChartRing p))
  let x (k : Fin 6) := θ (J p (MvPolynomial.X k))
  let F := Lagrange.interpolate Finset.univ (p ∘ Sum.inl)
    (infinityIncidence (branchPlaneRows p) (x 0) (x 1) (x 2) (x 3))
  have hUnit := IsLocalization.Away.algebraMap_pow_isUnit (S := MarkedAlgebraicCubicChartRing p)
    (markedCubicDenominator p) 1
  rw [pow_one] at hUnit
  have hD : θ (markedCubicDenominator p) ≠ 0 := (hUnit.map χ).ne_zero
  unfold markedCubicDenominator at hD
  simp only [map_mul, map_prod, map_sub, map_one, mul_ne_zero_iff] at hD
  have h := eval_cubicInterpolation p θ
  change (cubicInterpolation p).map θ.toRingHom = F at h
  change (∀ j, F.eval (p j) ≠ 0) ∧ F.coeff 3 ≠ 0 ∧ x 3 ≠ 0 ∧ x 3 ≠ 1
  refine ⟨fun j => ?_, ?_, hD.1.2, sub_ne_zero.mp hD.2⟩
  · rw [← h, eval_cubicInterpolation_at]
    exact (Finset.prod_ne_zero_iff.mp hD.1.1.2) j (Finset.mem_univ j)
  · rw [← h, Polynomial.coeff_map]
    exact hD.1.1.1

/-- The marked interpolation makes the second homogeneous fibre coordinate
nonzero on every complex point of the marked chart. -/
theorem markedCubicCharacter_second_ne_zero (hp : Function.Injective p)
    (χ : MarkedAlgebraicCubicChartRing p →ₐ[ℂ] ℂ) :
    χ (algebraMap (S p) (MarkedAlgebraicCubicChartRing p) (J p (MvPolynomial.X 1))) ≠ 0 := by
  let θ := χ.comp (Algebra.algHom ℂ (S p) (MarkedAlgebraicCubicChartRing p))
  let x (k : Fin 6) := θ (J p (MvPolynomial.X k))
  let v := infinityIncidence (branchPlaneRows p) (x 0) (x 1) (x 2) (x 3)
  have hn := (markedCubicCharacter_nonvanishing p χ).1 (.inl (1 : Fin 4))
  change (Lagrange.interpolate Finset.univ (p ∘ Sum.inl) v).eval (p (.inl (1 : Fin 4))) ≠ 0 at hn
  have hE := Lagrange.eval_interpolate_at_node v (hp.comp Sum.inl_injective).injOn
    (Finset.mem_univ (1 : Fin 4))
  change (Lagrange.interpolate Finset.univ (p ∘ Sum.inl) v).eval (p (.inl (1 : Fin 4))) = v 1 at hE
  rw [hE] at hn
  exact hn

private theorem cubicLeading_isUnit :
    IsUnit (algebraMap (S p) (MarkedAlgebraicCubicChartRing p) ((cubicInterpolation p).coeff 3)) := by
  have h := IsLocalization.Away.algebraMap_isUnit (S := MarkedAlgebraicCubicChartRing p)
    (markedCubicDenominator p)
  simp only [markedCubicDenominator, map_mul] at h
  exact isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left h))

/-- The monic cubic recovered by dividing the native interpolation by
its invertible leading coefficient. -/
def markedCubicScale : MarkedAlgebraicCubicChartRing p := ↑(cubicLeading_isUnit p).unit⁻¹

def markedMonicCubic : (MarkedAlgebraicCubicChartRing p)[X] :=
  C (markedCubicScale p) *
    (cubicInterpolation p).map (algebraMap (S p) (MarkedAlgebraicCubicChartRing p))

theorem eval_markedMonicCubic (η : MarkedAlgebraicCubicChartRing p →ₐ[ℂ] ℂ) :
    let θ := η.comp (Algebra.algHom ℂ (S p) (MarkedAlgebraicCubicChartRing p))
    let x (k : Fin 6) := θ (J p (MvPolynomial.X k))
    let F := Lagrange.interpolate Finset.univ (p ∘ Sum.inl)
      (infinityIncidence (branchPlaneRows p) (x 0) (x 1) (x 2) (x 3))
    (markedMonicCubic p).map η.toRingHom = C (F.coeff 3)⁻¹ * F ∧
      η (markedCubicScale p) = (F.coeff 3)⁻¹ := by
  let θ := η.comp (Algebra.algHom ℂ (S p) (MarkedAlgebraicCubicChartRing p))
  let x (k : Fin 6) := θ (J p (MvPolynomial.X k))
  let F := Lagrange.interpolate Finset.univ (p ∘ Sum.inl)
    (infinityIncidence (branchPlaneRows p) (x 0) (x 1) (x 2) (x 3))
  have h : (cubicInterpolation p).map θ.toRingHom = F := eval_cubicInterpolation p θ
  let a := (cubicLeading_isUnit p).unit
  have ha : η (a : MarkedAlgebraicCubicChartRing p) = F.coeff 3 := by
    have h₀ := congrArg (fun G : ℂ[X] => G.coeff 3) h
    rw [Polynomial.coeff_map] at h₀
    change η (↑(cubicLeading_isUnit p).unit : MarkedAlgebraicCubicChartRing p) = _
    rw [(cubicLeading_isUnit p).unit_spec]
    exact h₀
  have hi : η (↑a⁻¹ : MarkedAlgebraicCubicChartRing p) = (F.coeff 3)⁻¹ := by
    rw [← ha]
    exact Units.val_inv_eq_inv_val (Units.map η.toMonoidHom a)
  refine ⟨?_, hi⟩
  change (C (↑a⁻¹ : MarkedAlgebraicCubicChartRing p) *
    (cubicInterpolation p).map (algebraMap (S p) (MarkedAlgebraicCubicChartRing p))).map η.toRingHom = _
  rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_map]
  change C (η (↑a⁻¹ : MarkedAlgebraicCubicChartRing p)) * (cubicInterpolation p).map θ.toRingHom = _
  rw [hi, h]

theorem markedDenominator_isUnit_after_pullback (hp : Function.Injective p)
    (h₀ : (branchPlaneRows p).entries 0 2 ≠ 0) (h₁ : (branchPlaneRows p).entries 1 2 ≠ 0)
    (hdet : determinantRatio (branchPlaneRows p) ≠ 0) :
    IsUnit (cubicChartAlgHom p hp h₀ h₁ hdet (markedCubicDenominator p)) := by
  let T := GaussianSqrtRing p
  let g := cubicChartAlgHom p hp h₀ h₁ hdet
  let : Algebra.FiniteType ℂ T := gaussianSqrtRing_finiteType p
  apply MumfordUpstream.ComplexCharacterDetection.isUnit_of_all_algebraHom_nonzero (K := ℂ)
  intro χ
  let θ := χ.comp g
  let w := characterPoint p (originalChar p χ)
  have he := eval_affineCubicCoordinates p χ
  dsimp only at he
  have hX (j : Fin 6) : θ (J p (MvPolynomial.X j)) = χ (affineCubicCoordinates p j) :=
    congrArg χ (cubicChartAlgHom_coordinate p hp h₀ h₁ hdet j)
  have h₀' : θ (J p (MvPolynomial.X 0)) = cubicBaseCoordinate w := (hX 0).trans (congrFun he 0)
  have h₁' : θ (J p (MvPolynomial.X 1)) = cubicLinearCoordinate w := (hX 1).trans (congrFun he 1)
  have h₂' : θ (J p (MvPolynomial.X 2)) = cubicFibreCoordinate w := (hX 2).trans (congrFun he 2)
  have hs : θ (J p (MvPolynomial.X 3)) = w.val.s := (hX 3).trans (congrFun he 3)
  have H := eval_cubicInterpolation p θ
  dsimp only at H
  rw [h₀', h₁', h₂', hs] at H
  have hm := recoveredChartMarkers hp hdet w
  dsimp only at hm
  rw [← H] at hm
  change θ (markedCubicDenominator p) ≠ 0
  unfold markedCubicDenominator
  simp only [map_mul, map_sub, map_one, map_prod, hs]
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) w.property.2.2.2.1)
    (sub_ne_zero.mpr w.property.2.2.2.2.1)
  · have h := hm.2
    rw [Polynomial.coeff_map] at h
    exact h
  · apply Finset.prod_ne_zero_iff.mpr
    intro j _
    have h : ((cubicInterpolation p).map θ.toRingHom).eval (p j) ≠ 0 := hm.1 j
    exact eval_cubicInterpolation_at p θ j ▸ h

def markedCubicChartAlgHom (hp : Function.Injective p)
    (h₀ : (branchPlaneRows p).entries 0 2 ≠ 0) (h₁ : (branchPlaneRows p).entries 1 2 ≠ 0)
    (hdet : determinantRatio (branchPlaneRows p) ≠ 0) :
    MarkedAlgebraicCubicChartRing p →ₐ[ℂ] GaussianSqrtRing p :=
  IsLocalization.Away.liftAlgHom (markedCubicDenominator p)
    (markedDenominator_isUnit_after_pullback p hp h₀ h₁ hdet)

theorem markedCubicChartAlgHom_map (hp : Function.Injective p)
    (h₀ : (branchPlaneRows p).entries 0 2 ≠ 0) (h₁ : (branchPlaneRows p).entries 1 2 ≠ 0)
    (hdet : determinantRatio (branchPlaneRows p) ≠ 0) (x : S p) :
    markedCubicChartAlgHom p hp h₀ h₁ hdet (algebraMap (S p) (MarkedAlgebraicCubicChartRing p) x) =
      cubicChartAlgHom p hp h₀ h₁ hdet x := by
  rw [markedCubicChartAlgHom, IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
  rfl

/-- The actual Gaussian map lands in the scheme-theoretic marked
principal open of the cubic chart. -/
def gaussianToMarkedAlgebraicCubicChart (hp : Function.Injective p)
    (h₀ : (branchPlaneRows p).entries 0 2 ≠ 0) (h₁ : (branchPlaneRows p).entries 1 2 ≠ 0)
    (hdet : determinantRatio (branchPlaneRows p) ≠ 0) :
    affineSchemeOver ℂ (GaussianSqrtRing p) ⟶ affineSchemeOver ℂ (MarkedAlgebraicCubicChartRing p) :=
  affineAlgHomOverSpecEquiv ℂ _ _ (markedCubicChartAlgHom p hp h₀ h₁ hdet)

theorem gaussianToMarkedCubic_inclusion (hp : Function.Injective p)
    (h₀ : (branchPlaneRows p).entries 0 2 ≠ 0) (h₁ : (branchPlaneRows p).entries 1 2 ≠ 0)
    (hdet : determinantRatio (branchPlaneRows p) ≠ 0) :
    gaussianToMarkedAlgebraicCubicChart p hp h₀ h₁ hdet ≫ markedAlgebraicCubicChartOpen p =
      gaussianToAlgebraicCubicChart p hp h₀ h₁ hdet := by
  apply Over.OverMorphism.ext
  simp only [gaussianToMarkedAlgebraicCubicChart, markedAlgebraicCubicChartOpen, Over.comp_left,
    affineAlgHomOverSpecEquiv_left, gaussianToAlgebraicCubicChart]
  let f := Algebra.algHom ℂ (S p) (MarkedAlgebraicCubicChartRing p)
  let g := markedCubicChartAlgHom p hp h₀ h₁ hdet
  have h : g.comp f = cubicChartAlgHom p hp h₀ h₁ hdet := by
    apply AlgHom.ext
    intro x
    exact markedCubicChartAlgHom_map p hp h₀ h₁ hdet x
  calc
    _ = Spec.map (CommRingCat.ofHom (g.comp f).toRingHom) :=
      (Spec.map_comp (CommRingCat.ofHom f.toRingHom) (CommRingCat.ofHom g.toRingHom)).symm
    _ = _ := congrArg (fun h : S p →ₐ[ℂ] GaussianSqrtRing p => Spec.map (CommRingCat.ofHom h.toRingHom)) h

/-- Over the common square-root parameter line, the target is the
pullback of this exact marked open. -/
abbrev markedBaseChangedCubicChart :=
  pullback (markedAlgebraicCubicChartOpen p ≫ algebraicCubicChartParameter p).left
    squareRootParameterToCubic

def gaussianToMarkedBaseChangedCubicChart (hp : Function.Injective p)
    (h₀ : (branchPlaneRows p).entries 0 2 ≠ 0) (h₁ : (branchPlaneRows p).entries 1 2 ≠ 0)
    (hdet : determinantRatio (branchPlaneRows p) ≠ 0) :
    (affineSchemeOver ℂ (GaussianSqrtRing p)).left ⟶ markedBaseChangedCubicChart p :=
  pullback.lift (gaussianToMarkedAlgebraicCubicChart p hp h₀ h₁ hdet).left
    (gaussianSqrtChartToPuncturedRoot p) (by
      have h := congrArg Over.Hom.left (gaussianToMarkedCubic_inclusion p hp h₀ h₁ hdet)
      change (gaussianToMarkedAlgebraicCubicChart p hp h₀ h₁ hdet).left ≫
        (markedAlgebraicCubicChartOpen p).left = (gaussianToAlgebraicCubicChart p hp h₀ h₁ hdet).left at h
      change _ ≫ ((markedAlgebraicCubicChartOpen p).left ≫ (algebraicCubicChartParameter p).left) = _
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ (algebraicCubicChartParameter p).left) h).trans
        ((congrArg Over.Hom.left (gaussianToAlgebraicCubicChart_over_square p hp h₀ h₁ hdet)).trans
          (gaussianSqrtChart_rootSquare p).symm)))

#print axioms markedDenominator_isUnit_after_pullback
#print axioms gaussianToMarkedAlgebraicCubicChart
#print axioms gaussianToMarkedBaseChangedCubicChart

end

end MumfordUpstream.GaussianCompactCubicChart
