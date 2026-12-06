import MumfordUpstream.NativePolynomialCoordinates
import MumfordUpstream.GaussianPrincipalParameterPoints

/-! Native affine charts read regular functions, including the original branch-line parameter. -/

namespace MumfordUpstream

open AlgebraicGeometry CategoryTheory
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.PolynomialEvaluation
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {T : Over complexBase} {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]

/-- Evaluate the particular affine function at the image of the native point. -/
def nativeAffineCoordinate (f : T ⟶ affineSchemeOver ℂ A) (a : A) (x : schemeComplexPoints T) : ℂ :=
  (affineSchemePointHomeomorph A).symm (schemeComplexPoints.map f x) a

theorem continuous_nativeAffineCoordinate (f : T ⟶ affineSchemeOver ℂ A) (a : A) :
    Continuous (nativeAffineCoordinate f a) := by
  have h := (affineComplexPoints.continuous_iff _).mp continuous_id a
  exact h.comp ((affineSchemePointHomeomorph A).symm.continuous.comp (schemeComplexPointsFunctor.map f).hom.continuous)

theorem nativeAffineCoordinate_comp (f : T ⟶ affineSchemeOver ℂ B) (g : A →ₐ[ℂ] B)
    (a : A) (x : schemeComplexPoints T) :
    nativeAffineCoordinate (f ≫ affineAlgHomOverSpecEquiv ℂ A B g) a x = nativeAffineCoordinate f (g a) x := by
  let p := schemeComplexPoints.map f x
  obtain ⟨z,hz⟩ := (affineSchemePointHomeomorph B).surjective p
  have h := affineSchemePointEquiv_comap g z
  change (affineSchemePointEquiv A (z.comp g)) =
    schemeComplexPoints.map (affineAlgHomOverSpecEquiv ℂ A B g) (affineSchemePointEquiv B z) at h
  rw [nativeAffineCoordinate,nativeAffineCoordinate,schemeComplexPoints.map_comp]
  change (affineSchemePointHomeomorph A).symm (schemeComplexPoints.map (affineAlgHomOverSpecEquiv ℂ A B g) p) a =
    (affineSchemePointHomeomorph B).symm p (g a)
  rw [← hz]
  change (affineSchemePointHomeomorph A).symm
      (schemeComplexPoints.map (affineAlgHomOverSpecEquiv ℂ A B g) (affineSchemePointEquiv B z)) a = _
  rw [← h]
  exact congrArg (fun w : affineComplexPoints A => w a)
    ((affineSchemePointHomeomorph A).symm_apply_apply (z.comp g)) |>.trans
    (congrArg (fun w : affineComplexPoints B => w (g a)) ((affineSchemePointHomeomorph B).symm_apply_apply z).symm)

theorem nativePolynomialCoordinates_eq_readout {σ : Type} [Fintype σ]
    (f : T ⟶ nativePolynomialSpace σ) (x : schemeComplexPoints T) (i : σ) :
    nativePolynomialCoordinates σ (schemeComplexPoints.map f x) i = nativeAffineCoordinate f (MvPolynomial.X i) x := by
  change polynomialPointHomeomorph σ ((affineSchemePointHomeomorph (MvPolynomial σ ℂ)).symm
    (schemeComplexPoints.map f x)) i = _
  exact polynomialPointHomeomorph_apply _ _

theorem principalParameter_eq_readout (d : Polynomial ℂ)
    (f : T ⟶ affineSchemeOver ℂ (Localization.Away d)) (x : schemeComplexPoints T) :
    (GaussianWeierstrassGraphComparison.gaussianPrincipalParameterHomeomorph d (schemeComplexPoints.map f x)).val =
      nativeAffineCoordinate f (algebraMap (Polynomial ℂ) (Localization.Away d) Polynomial.X) x := rfl

theorem nativeAffineCoordinate_underlying_mem_basicOpen (f : T ⟶ affineSchemeOver ℂ A)
    (a : A) (x : schemeComplexPoints T) :
    schemeComplexPoints.underlying (schemeComplexPoints.map f x) ∈ PrimeSpectrum.basicOpen a ↔
      nativeAffineCoordinate f a x ≠ 0 := by
  let p := schemeComplexPoints.map f x
  obtain ⟨z,hz⟩ := (affineSchemePointHomeomorph A).surjective p
  change schemeComplexPoints.underlying p ∈ PrimeSpectrum.basicOpen a ↔
    ((affineSchemePointHomeomorph A).symm p) a ≠ 0
  rw [← hz,Homeomorph.symm_apply_apply]
  change (affineComplexPointsOverEquiv A z).left schemeComplexPoints.basePoint ∈ PrimeSpectrum.basicOpen a ↔ _
  rw [affineComplexPointsOverEquiv_left]
  change schemeComplexPoints.basePoint ∈
    (Spec.map (CommRingCat.ofHom z.toRingHom)) ⁻¹ᵁ PrimeSpectrum.basicOpen a ↔ _
  rw [SpecMap_preimage_basicOpen]
  have hBase : schemeComplexPoints.basePoint = IsLocalRing.closedPoint ℂ := Subsingleton.elim _ _
  rw [hBase]
  change z a ∉ IsLocalRing.maximalIdeal ℂ ↔ _
  rw [IsLocalRing.maximalIdeal_eq_bot,Ideal.mem_bot]

#print axioms nativeAffineCoordinate_comp
#print axioms nativeAffineCoordinate_underlying_mem_basicOpen

end
end MumfordUpstream
