import MumfordUpstream.GaussianSquareRootChart
import Mathlib.Algebra.Category.Ring.Constructions
import Mathlib.AlgebraicGeometry.Pullbacks

/-! The square-root extension of the Gaussian affine model is the actual
scheme pullback from the punctured parameter line. -/

namespace MumfordUpstream.GaussianWeierstrassScheme

open AlgebraicGeometry CategoryTheory Limits Polynomial Algebra.TensorProduct
open Mumford.Cubic MumfordUpstream.GaussianAuxiliaryCurves
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open scoped TensorProduct

noncomputable section

set_option maxHeartbeats 400000

private abbrev A := ParameterUnitRing
private abbrev B (p : IncidenceIndex → ℂ) := WeierstrassOpenRing p

def puncturedParameterCoordinate : A := algebraMap ℂ[X] A X

def puncturedSquareRootPolynomial : A[X] := X ^ 2 - C puncturedParameterCoordinate

abbrev PuncturedSquareRootRing := AdjoinRoot puncturedSquareRootPolynomial

private abbrev param (p : IncidenceIndex → ℂ) := unitParameterAlgHom (weierstrassParameterUnit p)

local instance (p : IncidenceIndex → ℂ) : Algebra A (B p) := (param p).toRingHom.toAlgebra

theorem coordinate_pullback (p : IncidenceIndex → ℂ) :
    (param p) puncturedParameterCoordinate = weierstrassParameterUnit p := by
  change unitParameterAlgHom (weierstrassParameterUnit p) (algebraMap ℂ[X] A X) =
    (weierstrassParameterUnit p : B p)
  unfold unitParameterAlgHom
  rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
  exact Polynomial.aeval_X _

private def parameterRid (p : IncidenceIndex → ℂ) : B p ⊗[A] A ≃ₐ[B p] B p :=
  Algebra.TensorProduct.rid A (B p) (B p)

/-- The square root in the Gaussian coordinate ring is the native
adjoin-root base change, with all base morphisms specified. -/
def gaussianSqrtBaseChange (p : IncidenceIndex → ℂ) :
    B p ⊗[A] PuncturedSquareRootRing ≃ₐ[B p] GaussianSqrtRing p := by
  let f := puncturedSquareRootPolynomial
  let g := f.map (includeRight : A →ₐ[A] B p ⊗[A] A).toRingHom
  let e := parameterRid p
  have h : g.map e.toRingHom = gaussianSqrtPolynomial p := by
    have he : e.toRingHom.comp (includeRight : A →ₐ[A] B p ⊗[A] A).toRingHom =
        (param p).toRingHom := by
      apply RingHom.ext
      intro a
      change e (1 ⊗ₜ[A] a) = _
      rw [show e (1 ⊗ₜ[A] a) = a • (1 : B p) from rfl, Algebra.smul_def, mul_one]
      rfl
    rw [show g = f.map (includeRight : A →ₐ[A] B p ⊗[A] A).toRingHom from rfl,
      Polynomial.map_map, he]
    simp only [f, puncturedSquareRootPolynomial, Polynomial.map_sub, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_C]
    exact congrArg (fun x : B p => X ^ 2 - C x) (coordinate_pullback p)
  exact (AdjoinRoot.tensorAlgEquiv f g rfl).trans
    (AdjoinRoot.mapAlgEquiv e g (gaussianSqrtPolynomial p) (h ▸ Associated.refl _))

theorem gaussianSqrtBaseChange_root (p : IncidenceIndex → ℂ) :
    gaussianSqrtBaseChange p (1 ⊗ₜ[A] AdjoinRoot.root puncturedSquareRootPolynomial) =
      AdjoinRoot.root (gaussianSqrtPolynomial p) := by
  unfold gaussianSqrtBaseChange
  rw [AlgEquiv.trans_apply, AdjoinRoot.tensorAlgEquiv_root, AdjoinRoot.coe_mapAlgEquiv]
  exact AdjoinRoot.map_root _ _ _ _

private abbrev f (p : IncidenceIndex → ℂ) : CommRingCat.of A ⟶ CommRingCat.of (B p) :=
  CommRingCat.ofHom (param p).toRingHom

private abbrev g : CommRingCat.of A ⟶ CommRingCat.of PuncturedSquareRootRing :=
  CommRingCat.ofHom (algebraMap _ _)

private abbrev extIso (p : IncidenceIndex → ℂ) :=
  (gaussianSqrtBaseChange p).toCommRingCatIso

/-- The second projection of the actual square-root base change. -/
def gaussianSqrtChartToPuncturedRoot (p : IncidenceIndex → ℂ) :
    Spec (.of (GaussianSqrtRing p)) ⟶ Spec (.of PuncturedSquareRootRing) :=
  Spec.map (CommRingCat.ofHom (includeRight : PuncturedSquareRootRing →ₐ[A]
    B p ⊗[A] PuncturedSquareRootRing).toRingHom ≫ (extIso p).hom)

theorem gaussianSqrtChartToPuncturedRoot_preimage_root (p : IncidenceIndex → ℂ) :
    (Spec.preimage (gaussianSqrtChartToPuncturedRoot p)).hom
      (AdjoinRoot.root puncturedSquareRootPolynomial) = AdjoinRoot.root (gaussianSqrtPolynomial p) := by
  have h := Spec.map_injective (Spec.map_preimage (gaussianSqrtChartToPuncturedRoot p))
  have he := RingHom.congr_fun (congrArg CommRingCat.Hom.hom h) (AdjoinRoot.root puncturedSquareRootPolynomial)
  exact he.trans (gaussianSqrtBaseChange_root p)

/-- The actual marked Weierstrass chart is pulled back by (r^2=c) on
the punctured parameter line. -/
theorem gaussianSqrtChart_isPullback (p : IncidenceIndex → ℂ) :
    IsPullback (gaussianSqrtChartMap p).left (gaussianSqrtChartToPuncturedRoot p)
      (Spec.map (f p)) (Spec.map g) := by
  let T := B p ⊗[A] PuncturedSquareRootRing
  let e := extIso p
  let i : CommRingCat.of (B p) ⟶ CommRingCat.of T := CommRingCat.ofHom (algebraMap (B p) T)
  let j : CommRingCat.of PuncturedSquareRootRing ⟶ CommRingCat.of T :=
    CommRingCat.ofHom (includeRight : PuncturedSquareRootRing →ₐ[A] T).toRingHom
  let i' : CommRingCat.of (B p) ⟶ CommRingCat.of (GaussianSqrtRing p) :=
    CommRingCat.ofHom (algebraMap (B p) _)
  have hi : i ≫ e.hom = i' := by
    apply CommRingCat.hom_ext
    exact RingHom.ext (fun z => (gaussianSqrtBaseChange p).commutes z)
  have h := CommRingCat.isPushout_tensorProduct A (B p) PuncturedSquareRootRing
  change IsPushout (f p) g i j at h
  have hp : IsPushout (f p) g i' (j ≫ e.hom) :=
    h.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) e
      (by simp) (by simp) (by
        change i ≫ e.hom = 𝟙 _ ≫ i'
        rw [Category.id_comp]
        exact hi)
      (by simp)
  exact isPullback_SpecMap_of_isPushout _ _ _ _ hp

#print axioms gaussianSqrtBaseChange
#print axioms gaussianSqrtBaseChange_root
#print axioms gaussianSqrtChart_isPullback

end

end MumfordUpstream.GaussianWeierstrassScheme
