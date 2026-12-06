import Mumford.AffineConicPointInterpolation
import MumfordUpstream.GaussianNodeConicCoordinates

/-! The marked conic maps to the original Weierstrass quotient on the
open where the plane parameter, conic discriminant and branch
denominators are defined. -/

namespace MumfordUpstream.GaussianWeierstrassScheme

open Mumford Mumford.Cubic Mumford.DoubleSolid Mumford.QuadraticCover
open scoped Polynomial

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

private abbrev B := GaussianNodeConicBase
private abbrev A := MvPolynomial (Option (Fin 4)) ℂ
private abbrev X := (MvPolynomial.X none : A)
private abbrev j : B →ₐ[ℂ] A := MvPolynomial.rename (some : Fin 4 → Option (Fin 4))

abbrev gaussianNodeConicQuadratic (p : IncidenceIndex → ℂ) := (gaussianNodeConicPolynomial p).coeff 2
abbrev gaussianNodeConicLinear (p : IncidenceIndex → ℂ) := (gaussianNodeConicPolynomial p).coeff 1
abbrev gaussianNodeConicConstant (p : IncidenceIndex → ℂ) := (gaussianNodeConicPolynomial p).coeff 0

abbrev gaussianNodeConicDiscriminant (p : IncidenceIndex → ℂ) : B :=
  quadraticCoefficientDiscriminant (gaussianNodeConicPolynomial p)

abbrev gaussianNodeConicRadicand (p : IncidenceIndex → ℂ) : A := affineConicRadicand
  (gaussianNodeConicQuadratic p) (gaussianNodeConicLinear p) (gaussianNodeConicConstant p)

abbrev gaussianNodeConicBranchDenominator (p : IncidenceIndex → ℂ) (z : ℂ) : A :=
  (gaussianNodeBranchPolynomial p z).eval₂ j.toRingHom X

/-- Every factor in this product is required to be invertible on the
open of the conic used in the quotient map. -/
def gaussianNodeConicBoundary (p : IncidenceIndex → ℂ) : A :=
  (j (gaussianNodeDenominator p) * j (MvPolynomial.X 0) *
    (j (MvPolynomial.X 1) * (j (MvPolynomial.X 1) - 1)) * j (gaussianNodeConicDiscriminant p)) *
      ∏ z : IncidenceIndex, gaussianNodeConicBranchDenominator p (p z)

abbrev GaussianNodeConicRing (p : IncidenceIndex → ℂ) := LocalizedRootAlgebra
  (gaussianNodeConicRadicand p) (gaussianNodeConicBoundary p)

private theorem eval₂_quadratic_of_degree_le {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (x : S) (q : R[X]) (h : q.natDegree ≤ 2) :
    q.eval₂ f x = f (q.coeff 2)*x^2 + f (q.coeff 1)*x + f (q.coeff 0) := by
  have H : q = Polynomial.C (q.coeff 0) + Polynomial.C (q.coeff 1) * Polynomial.X +
      Polynomial.C (q.coeff 2) * Polynomial.X ^ 2 := by
    simpa only [Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,zero_add,pow_zero,pow_one,mul_one]
      using q.as_sum_range_C_mul_X_pow' (n := 3) (by omega)
  calc
    _ = (Polynomial.C (q.coeff 0) + Polynomial.C (q.coeff 1) * Polynomial.X +
          Polynomial.C (q.coeff 2) * Polynomial.X ^ 2).eval₂ f x := congrArg (Polynomial.eval₂ f x) H
    _ = _ := by simp only [Polynomial.eval₂_add,Polynomial.eval₂_mul,Polynomial.eval₂_pow,
      Polynomial.eval₂_C,Polynomial.eval₂_X]; ring

theorem gaussianNodeConicRadicand_eq (p : IncidenceIndex → ℂ) :
    gaussianNodeConicRadicand p = (gaussianNodeConicPolynomial p).eval₂ j.toRingHom X :=
  (eval₂_quadratic_of_degree_le j.toRingHom X _ (gaussianNodeConicPolynomial_degree p)).symm

theorem gaussianNode_eval₂_rename_some {R : Type} [CommRing R] [Algebra ℂ R] (φ : A →ₐ[ℂ] R) (q : B[X]) :
    φ (q.eval₂ j.toRingHom X) =
      q.eval₂ (MvPolynomial.aeval fun i => φ (MvPolynomial.X (some i))).toRingHom (φ X) := by
  have hComp : φ.comp j = MvPolynomial.aeval (fun i => φ (MvPolynomial.X (some i))) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply,MvPolynomial.rename_X,MvPolynomial.aeval_X]
  change φ.toRingHom (q.eval₂ j.toRingHom X) = _
  rw [Polynomial.hom_eval₂]
  exact congrArg (fun ψ : B →ₐ[ℂ] R => q.eval₂ ψ.toRingHom (φ X)) hComp

private abbrev T := GaussianNodeConicRing
private abbrev φ (p : IncidenceIndex → ℂ) : A →ₐ[ℂ] T p := Algebra.algHom ℂ A (T p)
private abbrev v (p : IncidenceIndex → ℂ) (i : Fin 4) : T p := φ p (MvPolynomial.X (some i))
private abbrev x (p : IncidenceIndex → ℂ) : T p := φ p X
private abbrev D (p : IncidenceIndex → ℂ) : T p := φ p (j (gaussianNodeDenominator p))
private abbrev N (p : IncidenceIndex → ℂ) : T p := φ p (j (gaussianNodeNumerator p))

private theorem gaussianNodeConicBoundary_image_isUnit (p : IncidenceIndex → ℂ) :
    IsUnit (φ p (gaussianNodeConicBoundary p)) :=
  localizedBase_isUnit _ _

private theorem markedFactors_isUnit {R : Type} [CommRing R] [Algebra ℂ R]
    (p : IncidenceIndex → ℂ) (f : A →ₐ[ℂ] R) (hM : IsUnit (f (gaussianNodeConicBoundary p))) :
    IsUnit (f (j (gaussianNodeDenominator p))) ∧ IsUnit (f (MvPolynomial.X (some 0))) ∧
      IsUnit (f (MvPolynomial.X (some 1)) * (f (MvPolynomial.X (some 1)) - 1)) ∧
      IsUnit (f (j (gaussianNodeConicDiscriminant p))) ∧
      ∀ z : IncidenceIndex, IsUnit (f (gaussianNodeConicBranchDenominator p (p z))) := by
  have h := hM
  simp only [gaussianNodeConicBoundary,map_mul,map_sub,map_one,MvPolynomial.rename_X] at h
  have h₀ := isUnit_of_mul_isUnit_left h
  have h₁ := isUnit_of_mul_isUnit_left h₀
  have h₂ := isUnit_of_mul_isUnit_left h₁
  refine ⟨isUnit_of_mul_isUnit_left h₂,isUnit_of_mul_isUnit_right h₂,
    isUnit_of_mul_isUnit_right h₁,isUnit_of_mul_isUnit_right h₀,fun z => ?_⟩
  have hBranch : IsUnit (f (∏ i : IncidenceIndex, gaussianNodeConicBranchDenominator p (p i))) :=
    isUnit_of_mul_isUnit_right h
  have hDiv := Finset.dvd_prod_of_mem
    (fun i : IncidenceIndex => gaussianNodeConicBranchDenominator p (p i)) (Finset.mem_univ z)
  exact isUnit_of_dvd_unit (map_dvd f hDiv) hBranch

private abbrev blockUnits (p : IncidenceIndex → ℂ) :=
  markedFactors_isUnit p (φ p) (gaussianNodeConicBoundary_image_isUnit p)

private def denUnit (p : IncidenceIndex → ℂ) : (T p)ˣ := (blockUnits p).1.unit

private theorem denUnit_val (p : IncidenceIndex → ℂ) : (denUnit p : T p) = D p :=
  (blockUnits p).1.unit_spec

private def planeParam (p : IncidenceIndex → ℂ) : T p := N p * ↑(denUnit p)⁻¹

private theorem planeParam_mul (p : IncidenceIndex → ℂ) : planeParam p * D p = N p := by
  rw [← denUnit_val p]
  unfold planeParam
  rw [mul_assoc,Units.inv_mul,mul_one]

private theorem aeval_canonical (p : IncidenceIndex → ℂ) (b : B) :
    MvPolynomial.aeval (v p) b = φ p (j b) := by
  change MvPolynomial.aeval (v p) b = ((φ p).comp j) b
  congr 1
  apply MvPolynomial.algHom_ext
  intro i
  simp only [MvPolynomial.aeval_X,AlgHom.comp_apply,MvPolynomial.rename_X]

private abbrev cubic (p : IncidenceIndex → ℂ) : Fin 4 → T p :=
  gaussianNodeSlopeCoordinates p (v p 1) (planeParam p) (v p 2) (v p 3) (x p)

private abbrev qroot (p : IncidenceIndex → ℂ) : T p :=
  localizedRoot (gaussianNodeConicRadicand p) (gaussianNodeConicBoundary p)

private def ordinate (p : IncidenceIndex → ℂ) : T p :=
  x p * qroot p * ((↑(denUnit p)⁻¹ : T p)^2)

private theorem originalBranch_isUnit (p : IncidenceIndex → ℂ) (i : IncidenceIndex) :
    IsUnit (fixedIncidenceValue (cubic p) (p i)) := by
  have h := (blockUnits p).2.2.2.2 i
  rw [gaussianNodeConicBranchDenominator, gaussianNode_eval₂_rename_some] at h
  rw [gaussianNodeBranchPolynomial_eval₂ p (v p) (planeParam p) (x p) _ (by
    rw [aeval_canonical,aeval_canonical,planeParam_mul])] at h
  exact isUnit_of_mul_isUnit_right h

private theorem gaussianNodeConic_ordinate_sq (p : IncidenceIndex → ℂ) (hp : Function.Injective p) :
    ordinate p ^ 2 = v p 0 * gaussianUntwistedRadicand (v p 0) (v p 1)
      (fixedIncidenceBlock p (cubic p) Sum.inl) (fixedIncidenceBlock p (cubic p) Sum.inr) := by
  have H := gaussianNodeConic_reconstructs_radicand p hp (v p) (planeParam p) (x p) (by
    rw [aeval_canonical,aeval_canonical,planeParam_mul])
  rw [aeval_canonical] at H
  have hQ : (qroot p)^2 =
      (gaussianNodeConicPolynomial p).eval₂ (MvPolynomial.aeval (v p)).toRingHom (x p) := by
    calc
      _ = φ p (gaussianNodeConicRadicand p) := localizedRoot_sq _ _
      _ = φ p ((gaussianNodeConicPolynomial p).eval₂ j.toRingHom X) :=
        congrArg (φ p) (gaussianNodeConicRadicand_eq p)
      _ = _ := gaussianNode_eval₂_rename_some (φ p) _
  have hInv : (↑(denUnit p)⁻¹ : T p) * D p = 1 := by
    exact (congrArg (fun y : T p => (↑(denUnit p)⁻¹ : T p)*y)
      (denUnit_val p).symm).trans (denUnit p).inv_mul
  have hW : ordinate p * D p^2 = x p*qroot p := by
    unfold ordinate
    calc
      _ = x p*qroot p*((↑(denUnit p)⁻¹ : T p)*D p)^2 := by ring
      _ = _ := by rw [hInv,one_pow,mul_one]
  apply ((blockUnits p).1.pow 4).mul_right_cancel
  calc
    _ = (ordinate p * D p^2)^2 := by ring
    _ = x p^2*(qroot p)^2 := by rw [hW,mul_pow]
    _ = _ := by rw [hQ,H]; ac_rfl

/-- The normalized equations give a homomorphism from the marked
Weierstrass chart to the affine conic. -/
theorem exists_gaussianNodeConic_chartMap (p : IncidenceIndex → ℂ) (hp : Function.Injective p) :
    ∃! F : WeierstrassOpenRing p →ₐ[ℂ] T p,
      (∀ i, F (openBase p (MvPolynomial.X i.castSucc)) = cubic p i) ∧
      F (weierstrassParameterUnit p) = v p 0 ∧ F (gaussianNormalizedOrdinate p) = ordinate p := by
  apply exists_weierstrassAffineMap p (v p 0) (blockUnits p).2.1 (cubic p) (ordinate p)
  · have h (b : Fin 4 → IncidenceIndex) : IsUnit (fixedIncidenceBlock p (cubic p) b) :=
      IsUnit.prod_univ_iff.mpr (fun i => originalBranch_isUnit p (b i))
    exact ((h _).mul (h _)).mul (blockUnits p).2.2.1
  · exact gaussianNodeConic_ordinate_sq p hp

/-- The morphism to the original affine quotient in the marked conic coordinates. -/
def gaussianNodeConicChartMap (p : IncidenceIndex → ℂ) (hp : Function.Injective p) :
    WeierstrassOpenRing p →ₐ[ℂ] T p := (exists_gaussianNodeConic_chartMap p hp).exists.choose

theorem gaussianNodeConicChartMap_coordinates (p : IncidenceIndex → ℂ) (hp : Function.Injective p) :
    (∀ i, gaussianNodeConicChartMap p hp (openBase p (MvPolynomial.X i.castSucc)) = cubic p i) ∧
    gaussianNodeConicChartMap p hp (weierstrassParameterUnit p) = v p 0 ∧
    gaussianNodeConicChartMap p hp (gaussianNormalizedOrdinate p) = ordinate p :=
  (exists_gaussianNodeConic_chartMap p hp).exists.choose_spec

abbrev gaussianNodeConicParameter (p : IncidenceIndex → ℂ) : GaussianNodeConicRing p := v p 0

theorem gaussianNodeConicChartMap_parameter (p : IncidenceIndex → ℂ) (hp : Function.Injective p) :
    gaussianNodeConicChartMap p hp (weierstrassParameterUnit p) = gaussianNodeConicParameter p :=
  (gaussianNodeConicChartMap_coordinates p hp).2.1

theorem gaussianNodeConicCharacter_discriminant (p : IncidenceIndex → ℂ) (χ : T p →ₐ[ℂ] ℂ) :
    MvPolynomial.eval (affineConicParameters χ) (gaussianNodeConicDiscriminant p) ≠ 0 := by
  have h : IsUnit (χ (φ p (j (gaussianNodeConicDiscriminant p)))) := (blockUnits p).2.2.2.1.map χ
  have hMap : (χ.comp (φ p)).comp j = MvPolynomial.aeval (affineConicParameters χ) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply,MvPolynomial.rename_X,MvPolynomial.aeval_X]
    rfl
  change IsUnit (((χ.comp (φ p)).comp j) (gaussianNodeConicDiscriminant p)) at h
  rw [hMap] at h
  exact isUnit_iff_ne_zero.mp h

theorem gaussianNodeConicChartMap_base_readout (p : IncidenceIndex → ℂ) (hp : Function.Injective p)
    (χ : T p →ₐ[ℂ] ℂ) (b : Fin 4 → ℂ) (x₀ t₀ : ℂ)
    (hb : ∀ i, χ (v p i) = b i) (hx : χ (x p) = x₀)
    (hD : MvPolynomial.eval b (gaussianNodeDenominator p) ≠ 0)
    (ht : MvPolynomial.eval b (gaussianNodeNumerator p) = t₀ * MvPolynomial.eval b (gaussianNodeDenominator p))
    (q : WeierstrassBase) :
    χ (gaussianNodeConicChartMap p hp (openBase p q)) =
      weierstrassBaseFromNormalizedCoordinates p (b 0)
        (gaussianNodeSlopeCoordinates p (b 1) t₀ (b 2) (b 3) x₀) q := by
  let F := gaussianNodeConicChartMap p hp
  have hScalar (g : B) : χ (φ p (j g)) = MvPolynomial.eval b g := by
    change ((χ.comp (φ p)).comp j) g = MvPolynomial.aeval b g
    congr 1
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply,AlgHom.comp_apply,MvPolynomial.rename_X,MvPolynomial.aeval_X]
    exact hb i
  have hParam : χ (planeParam p) = t₀ := by
    apply mul_right_cancel₀ hD
    have H := congrArg χ (planeParam_mul p)
    rw [map_mul,show χ (D p) = MvPolynomial.eval b (gaussianNodeDenominator p) from hScalar _,
      show χ (N p) = MvPolynomial.eval b (gaussianNodeNumerator p) from hScalar _,ht] at H
    exact H
  apply weierstrass_base_eq_from_normalized_coordinates p (χ.comp F)
  · intro i
    change χ (F (openBase p (MvPolynomial.X i.castSucc))) = _
    rw [(gaussianNodeConicChartMap_coordinates p hp).1 i]
    change χ (gaussianNodeSlopeCoordinates p (v p 1) (planeParam p) (v p 2) (v p 3) (x p) i) = _
    rw [gaussianNodeSlopeCoordinates_map,hParam,hx,hb,hb,hb]
  · change χ (F (weierstrassParameterUnit p)) = _
    rw [(gaussianNodeConicChartMap_coordinates p hp).2.1,hb]

#print axioms exists_gaussianNodeConic_chartMap

end
end MumfordUpstream.GaussianWeierstrassScheme
