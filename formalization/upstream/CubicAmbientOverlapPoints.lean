import MumfordUpstream.CubicProjectivePointDiagonal
import MumfordUpstream.CubicAlgebraicBaseProjection

/-! The compact ambient scheme's actual overlap has the parameter inversion
and homogeneous coordinate scaling used in the analytic construction. -/

namespace MumfordUpstream.CubicAlgebraicAmbient

open AlgebraicGeometry CategoryTheory Limits
open CubicProjectiveBaseTransition CubicProjectiveTopology
open OAI.AlgebraicGeometry.Foundations.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open OAI.AlgebraicGeometry.ComplexPoints.Analytic
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

abbrev baseEval (h : ℂ) : chartBase →+* ℂ :=
  (Polynomial.aeval h).toRingHom

private abbrev overlapEval (k : ℂˣ) : overlapBase →+* ℂ :=
  LaurentPolynomial.eval₂ (RingHom.id ℂ) k

private theorem baseEval_constants (h : ℂ) :
    (baseEval h).comp (algebraMap ℂ chartBase) = RingHom.id ℂ :=
  RingHom.ext (Polynomial.aeval h).commutes

private theorem overlapEval_infinity (k : ℂˣ) :
    (overlapEval k).comp (algebraMap chartBase overlapBase) = baseEval (k : ℂ) := by
  apply Polynomial.ringHom_ext
  · intro a
    simp [baseEval, overlapEval, LaurentPolynomial.algebraMap_eq_toLaurent]
  · simp [baseEval, overlapEval, LaurentPolynomial.algebraMap_eq_toLaurent,
      LaurentPolynomial.eval₂_T_n (n := 1)]

private theorem overlapEval_finite (k : ℂˣ) :
    ((overlapEval k).comp baseInversion.toRingHom).comp (algebraMap chartBase overlapBase) =
      baseEval (↑k⁻¹ : ℂ) := by
  apply Polynomial.ringHom_ext
  · intro a
    simp [baseEval, overlapEval, baseInversion, LaurentPolynomial.algebraMap_eq_toLaurent]
  · change overlapEval k (baseInversion (algebraMap chartBase overlapBase Polynomial.X)) = _
    rw [finiteBaseCoordinate]
    simp [baseEval, overlapEval, LaurentPolynomial.eval₂_T_neg_n (n := 1)]

private theorem specializedScale (k : ℂˣ) (v : Fibre) :
    diagonalVector (fun j => Units.map (overlapEval k) (finiteCoordinateScales j)) v =
      fibreChange (k : ℂ) v := by
  funext j
  fin_cases j <;>
    simp [diagonalVector, finiteCoordinateScales,
      fibreChange, overlapEval, LaurentPolynomial.eval₂_T_n (n := 1),
      LaurentPolynomial.eval₂_T_neg_n (n := 1), div_eq_mul_inv, mul_comm]

/-- The actual point of the affine-base model having prescribed base and
projective coordinates. -/
def affineBaseVectorPoint (h : ℂ) (v : Fibre) (hv : v ≠ 0) :
    schemeComplexPoints affineBaseModelOver :=
  Over.homMk
    (ProjectiveVectorPoint.projectiveVectorPoint v hv ≫ coefficientProjectiveMap (baseEval h)) (by
      change _ ≫ projectiveStructure chartBase ≫ ambientAffineLine.hom = _
      rw [Category.assoc, ← Category.assoc (coefficientProjectiveMap (baseEval h)),
        coefficientProjectiveMap_over, Category.assoc]
      change _ ≫ projectiveStructure ℂ ≫ Spec.map (CommRingCat.ofHom (baseEval h)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap ℂ chartBase)) = _
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, baseEval_constants]
      change _ ≫ projectiveStructure ℂ ≫ Spec.map (𝟙 (CommRingCat.of ℂ)) = _
      rw [Spec.map_id, Category.comp_id]
      exact ProjectiveVectorPoint.projectiveVectorPoint_over_base v hv)

theorem affineBaseModelAnalyticProduct_vectorPoint (h : ℂ) (v : Fibre) (hv : v ≠ 0) :
    affineBaseModelAnalyticProduct (affineBaseVectorPoint h v hv) =
      (h, Projectivization.mk ℂ v hv) := by
  apply Prod.ext
  · rw [affineBaseModelAnalyticProduct_fst]
    have he : affineBaseVectorPoint h v hv ≫ affineBaseModelProductIso.hom ≫ prod.snd =
        affineSchemePointHomeomorph chartBase (Polynomial.aeval h) := by
      apply Over.OverMorphism.ext
      change (ProjectiveVectorPoint.projectiveVectorPoint v hv ≫ coefficientProjectiveMap (baseEval h)) ≫
        (affineBaseModelProductIso.hom ≫ prod.snd).left = _
      rw [affineBaseModelProductIso_snd, Category.assoc, coefficientProjectiveMap_over, ← Category.assoc]
      change (ProjectiveVectorPoint.projectiveVectorPoint v hv ≫ ProjectiveSpace.projectiveSpaceToBase 4) ≫
        Spec.map (CommRingCat.ofHom (baseEval h)) = _
      rw [ProjectiveVectorPoint.projectiveVectorPoint_over_base, Category.id_comp]
      rfl
    rw [he]
    exact ambientAffineLinePoints.apply_symm_apply h
  · rw [affineBaseModelAnalyticProduct_snd]
    apply (ProjectiveScheme.projectiveSchemePointHomeomorph 4).injective
    rw [Homeomorph.apply_symm_apply]
    apply Over.OverMorphism.ext
    change (ProjectiveVectorPoint.projectiveVectorPoint v hv ≫ coefficientProjectiveMap (baseEval h)) ≫
      (affineBaseModelProductIso.hom ≫ prod.fst).left = _
    rw [affineBaseModelProductIso_fst, Category.assoc, coefficientProjectiveMap_comp,
      baseEval_constants, coefficientProjectiveMap_id, Category.comp_id]
    rfl

/-- The point on the actual Laurent overlap with base parameter `k`
and homogeneous coordinates `v`. -/
def overlapVectorPoint (k : ℂˣ) (v : Fibre) (hv : v ≠ 0) :
    Spec (.of ℂ) ⟶ puncturedBaseModel :=
  ProjectiveVectorPoint.projectiveVectorPoint v hv ≫ coefficientProjectiveMap (overlapEval k)

theorem overlapVectorPoint_infinity (k : ℂˣ) (v : Fibre) (hv : v ≠ 0) :
    overlapVectorPoint k v hv ≫ overlapToInfinity = (affineBaseVectorPoint k v hv).left := by
  change (ProjectiveVectorPoint.projectiveVectorPoint v hv ≫ coefficientProjectiveMap (overlapEval k)) ≫
    coefficientProjectiveMap (algebraMap chartBase overlapBase) = _
  rw [Category.assoc, coefficientProjectiveMap_comp, overlapEval_infinity]
  rfl

theorem overlapVectorPoint_finite (k : ℂˣ) (v : Fibre) (hv : v ≠ 0) :
    overlapVectorPoint k v hv ≫ overlapToFinite =
      (affineBaseVectorPoint (↑k⁻¹ : ℂ) (fibreChange (k : ℂ) v)
        (fibreChange_ne_zero ⟨k, k.ne_zero⟩ ⟨v, hv⟩)).left := by
  let d : Fin 5 → ℂˣ := fun j => Units.map (overlapEval k) (finiteCoordinateScales j)
  have hs : diagonalVector d v = fibreChange (k : ℂ) v := specializedScale k v
  have hw : diagonalVector d v ≠ 0 := hs ▸ fibreChange_ne_zero ⟨k, k.ne_zero⟩ ⟨v, hv⟩
  unfold overlapVectorPoint overlapToFinite
  rw [Category.assoc, ← Category.assoc (coefficientProjectiveMap _),
    coefficientProjectiveMap_diagonal, Category.assoc, ← Category.assoc
      (ProjectiveVectorPoint.projectiveVectorPoint v hv),
    projectiveVectorPoint_diagonal _ v hv hw]
  change ProjectiveVectorPoint.projectiveVectorPoint (diagonalVector d v) hw ≫
    coefficientProjectiveMap (overlapEval k) ≫ coefficientProjectiveMap baseInversion.toRingHom ≫
    coefficientProjectiveMap (algebraMap chartBase overlapBase) = _
  rw [← Category.assoc (coefficientProjectiveMap _), coefficientProjectiveMap_comp,
    coefficientProjectiveMap_comp, overlapEval_finite]
  have he : ProjectiveVectorPoint.projectiveVectorPoint (diagonalVector d v) hw =
      ProjectiveVectorPoint.projectiveVectorPoint (fibreChange (k : ℂ) v)
        (fibreChange_ne_zero ⟨k, k.ne_zero⟩ ⟨v, hv⟩) := by congr
  rw [he]
  rfl

/-- A point lifted from the Laurent overlap cannot have zero infinity
parameter. -/
theorem overlapToInfinity_vectorPoint_ne_zero (q : Spec (.of ℂ) ⟶ puncturedBaseModel)
    (k : ℂ) (v : Fibre) (hv : v ≠ 0)
    (hq : q ≫ overlapToInfinity = (affineBaseVectorPoint k v hv).left) : k ≠ 0 := by
  have h : (affineBaseVectorPoint k v hv).left ≫ projectiveStructure chartBase =
      Spec.map (CommRingCat.ofHom (baseEval k)) := by
    change (ProjectiveVectorPoint.projectiveVectorPoint v hv ≫ coefficientProjectiveMap (baseEval k)) ≫
      projectiveStructure chartBase = _
    rw [Category.assoc, coefficientProjectiveMap_over, ← Category.assoc]
    change (ProjectiveVectorPoint.projectiveVectorPoint v hv ≫ ProjectiveSpace.projectiveSpaceToBase 4) ≫
      Spec.map (CommRingCat.ofHom (baseEval k)) = _
    rw [ProjectiveVectorPoint.projectiveVectorPoint_over_base, Category.id_comp]
  rw [← hq, Category.assoc, overlapToInfinity, coefficientProjectiveMap_over, ← Category.assoc] at h
  have hp (z : Spec (.of overlapBase)) :
      (Spec.map (CommRingCat.ofHom (algebraMap chartBase overlapBase))) z ∈
        PrimeSpectrum.basicOpen (Polynomial.X : chartBase) := by
    change (algebraMap chartBase overlapBase) Polynomial.X ∉ z.asIdeal
    rw [LaurentPolynomial.algebraMap_eq_toLaurent, Polynomial.toLaurent_X]
    exact Ideal.notMem_of_isUnit z.asIdeal cubicParameterUnit.isUnit
  let z : Spec (.of ℂ) := default
  have he := congrArg (fun f : Spec (.of ℂ) ⟶ Spec (.of chartBase) => f z) h
  have hx := hp ((q ≫ projectiveStructure overlapBase) z)
  change ((q ≫ projectiveStructure overlapBase) ≫ Spec.map (CommRingCat.ofHom
    (algebraMap chartBase overlapBase))) z ∈ PrimeSpectrum.basicOpen (Polynomial.X : chartBase) at hx
  rw [he] at hx
  change baseEval k Polynomial.X ∉ z.asIdeal at hx
  intro hk
  apply hx
  have hz : baseEval k Polynomial.X = 0 := (Polynomial.aeval_X k).trans hk
  exact hz.symm ▸ z.asIdeal.zero_mem

#print axioms affineBaseModelAnalyticProduct_vectorPoint
#print axioms overlapVectorPoint_finite
#print axioms overlapVectorPoint_infinity
#print axioms overlapToInfinity_vectorPoint_ne_zero

end

end MumfordUpstream.CubicAlgebraicAmbient
