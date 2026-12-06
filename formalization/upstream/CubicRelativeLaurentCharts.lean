import MumfordUpstream.CubicRelativeProjectiveCharts
import MumfordUpstream.CubicRelativeHomogeneousEquations
import Mathlib.RingTheory.Localization.BaseChange

/-! The actual Laurent overlap also commutes with coefficient base change. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open CubicAlgebraicAmbient CubicAlgebraicEquations CubicAlgebraicFormsModel CubicProjectiveBaseTransition

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

def laurentCoefficientMap {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) :
    LaurentPolynomial A →+* LaurentPolynomial B :=
  LaurentPolynomial.eval₂ (LaurentPolynomial.C.comp f) (relativeParameterUnit (R := B))

theorem laurentCoefficientMap_toLaurent {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) :
    (laurentCoefficientMap f).comp Polynomial.toLaurent = Polynomial.toLaurent.comp (Polynomial.mapRingHom f) := by
  apply Polynomial.ringHom_ext
  · intro a
    change laurentCoefficientMap f (Polynomial.toLaurent (Polynomial.C a)) =
      Polynomial.toLaurent (Polynomial.map f (Polynomial.C a))
    rw [Polynomial.toLaurent_C,Polynomial.map_C,Polynomial.toLaurent_C]
    exact LaurentPolynomial.eval₂_C _ _ _
  · change laurentCoefficientMap f (Polynomial.toLaurent Polynomial.X) =
        Polynomial.toLaurent (Polynomial.map f (Polynomial.X : Polynomial A))
    rw [Polynomial.toLaurent_X,Polynomial.map_X,Polynomial.toLaurent_X]
    change LaurentPolynomial.eval₂ _ _ (LaurentPolynomial.T 1) = _
    rw [LaurentPolynomial.eval₂_T,zpow_one]
    rfl

theorem laurentCoefficient_isPullback_overPolynomial {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) :
    IsPullback (Spec.map (CommRingCat.ofHom (laurentCoefficientMap f)))
      (Spec.map (CommRingCat.ofHom (Polynomial.toLaurent : Polynomial B →+* LaurentPolynomial B)))
      (Spec.map (CommRingCat.ofHom (Polynomial.toLaurent : Polynomial A →+* LaurentPolynomial A)))
      (Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom f))) := by
  let e := Polynomial.mapRingHom f
  let e' := laurentCoefficientMap f
  letI : Algebra (Polynomial A) (Polynomial B) := e.toAlgebra
  letI : Algebra (LaurentPolynomial A) (LaurentPolynomial B) := e'.toAlgebra
  letI : Algebra (Polynomial A) (LaurentPolynomial B) := (Polynomial.toLaurent.comp e).toAlgebra
  letI : IsScalarTower (Polynomial A) (Polynomial B) (LaurentPolynomial B) := IsScalarTower.of_algebraMap_eq' rfl
  letI : IsScalarTower (Polynomial A) (LaurentPolynomial A) (LaurentPolynomial B) :=
    IsScalarTower.of_algebraMap_eq' (laurentCoefficientMap_toLaurent f).symm
  let M := Submonoid.powers (Polynomial.X : Polynomial A)
  letI : IsLocalization (Algebra.algebraMapSubmonoid (Polynomial B) M) (LaurentPolynomial B) := by
    change IsLocalization (M.map e) (LaurentPolynomial B)
    rw [show M.map e = Submonoid.powers (Polynomial.X : Polynomial B) by
      rw [Submonoid.map_powers]
      change Submonoid.powers (Polynomial.map f (Polynomial.X : Polynomial A)) = _
      rw [Polynomial.map_X]]
    infer_instance
  have hPush : Algebra.IsPushout (Polynomial A) (Polynomial B) (LaurentPolynomial A) (LaurentPolynomial B) :=
    Algebra.isPushout_of_isLocalization M (LaurentPolynomial A) (Polynomial B) (LaurentPolynomial B)
  let : Algebra.IsPushout (Polynomial A) (LaurentPolynomial A) (Polynomial B) (LaurentPolynomial B) :=
    (Algebra.IsPushout.comm (Polynomial A) (Polynomial B) (LaurentPolynomial A) (LaurentPolynomial B)).mp hPush
  exact isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_of_isPushout (Polynomial A) (LaurentPolynomial A) (Polynomial B) (LaurentPolynomial B))

theorem laurentCoefficient_isPullback {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) :
    IsPullback (Spec.map (CommRingCat.ofHom (laurentCoefficientMap f)))
      (Spec.map (CommRingCat.ofHom (LaurentPolynomial.C : B →+* LaurentPolynomial B)))
      (Spec.map (CommRingCat.ofHom (LaurentPolynomial.C : A →+* LaurentPolynomial A)))
      (Spec.map (CommRingCat.ofHom f)) := by
  have h := (laurentCoefficient_isPullback_overPolynomial f).paste_vert (polynomialCoefficient_isPullback f)
  rwa [← Spec.map_comp,← Spec.map_comp,← CommRingCat.ofHom_comp,← CommRingCat.ofHom_comp,
    show Polynomial.toLaurent.comp (Polynomial.C : A →+* Polynomial A) = LaurentPolynomial.C from
      RingHom.ext Polynomial.toLaurent_C,
    show Polynomial.toLaurent.comp (Polynomial.C : B →+* Polynomial B) = LaurentPolynomial.C from
      RingHom.ext Polynomial.toLaurent_C] at h

attribute [local instance] MvPolynomial.gradedAlgebra

variable (R : Type) [CommRing R] [Algebra ℂ R]

abbrev relativeOverlap := Proj (gradedCoordinates (LaurentPolynomial R))

def relativeOverlapToBase : relativeOverlap R ⟶ Spec (CommRingCat.of R) :=
  projectiveStructure (LaurentPolynomial R) ≫ Spec.map (CommRingCat.ofHom LaurentPolynomial.C)

def relativeOverlapToOriginal : relativeOverlap R ⟶ puncturedBaseModel :=
  coefficientProjectiveMap (laurentCoefficientMap (algebraMap ℂ R))

private theorem relativeOverlap_outerPullback :
    IsPullback (relativeOverlapToOriginal R) (relativeOverlapToBase R)
      (overlapImmersion ≫ cubicAmbientToComplex) (Spec.map (CommRingCat.ofHom (algebraMap ℂ R))) := by
  letI : Algebra (LaurentPolynomial ℂ) (LaurentPolynomial R) := (laurentCoefficientMap (algebraMap ℂ R)).toAlgebra
  have h := (coefficientProjectiveMap_isPullback (LaurentPolynomial ℂ) (LaurentPolynomial R)).paste_vert
    (laurentCoefficient_isPullback (algebraMap ℂ R))
  rw [show overlapImmersion ≫ cubicAmbientToComplex = puncturedStructure from puncturedModelEmbedding.w]
  exact h

def cubicRelativeOverlapEmbedding : relativeOverlap R ⟶ cubicRelativeAmbient R :=
  pullback.lift (relativeOverlapToOriginal R ≫ overlapImmersion) (relativeOverlapToBase R)
    ((Category.assoc _ _ _).trans (relativeOverlap_outerPullback R).w)

theorem cubicRelativeOverlapEmbedding_isPullback :
    IsPullback (relativeOverlapToOriginal R) (cubicRelativeOverlapEmbedding R) overlapImmersion
      (pullback.fst cubicAmbientToComplex (Spec.map (CommRingCat.ofHom (algebraMap ℂ R)))) := by
  have h := relativeOverlap_outerPullback R
  have hS : cubicRelativeOverlapEmbedding R ≫ cubicRelativeAmbientProjection R = relativeOverlapToBase R :=
    pullback.lift_snd _ _ _
  rw [← hS] at h
  exact h.of_bot (pullback.lift_fst _ _ _).symm (IsPullback.of_hasPullback _ _)

instance : IsOpenImmersion (cubicRelativeOverlapEmbedding R) :=
  MorphismProperty.of_isPullback (cubicRelativeOverlapEmbedding_isPullback R) inferInstance

theorem cubicRelativeOverlapEmbedding_range :
    (cubicRelativeOverlapEmbedding R).opensRange =
      (cubicRelativeChartEmbedding R false).opensRange ⊓ (cubicRelativeChartEmbedding R true).opensRange := by
  let q := pullback.fst cubicAmbientToComplex (Spec.map (CommRingCat.ofHom (algebraMap ℂ R)))
  have h (j : Bool) : (cubicRelativeChartEmbedding R j).opensRange = q ⁻¹ᵁ (chartImmersion j).opensRange := by
    simpa only [Scheme.Hom.preimage_top,Scheme.Hom.image_top_eq_opensRange] using
      IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback (cubicRelativeChartEmbedding_isPullback R j) (⊤ : affineBaseModel.Opens)
  have h' : (cubicRelativeOverlapEmbedding R).opensRange = q ⁻¹ᵁ overlapImmersion.opensRange := by
    simpa only [Scheme.Hom.preimage_top,Scheme.Hom.image_top_eq_opensRange] using
      IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback (cubicRelativeOverlapEmbedding_isPullback R) (⊤ : puncturedBaseModel.Opens)
  rw [h',h,h,← Scheme.Hom.preimage_inf,overlap_opensRange]

#print axioms laurentCoefficient_isPullback
#print axioms cubicRelativeOverlapEmbedding_isPullback
#print axioms cubicRelativeOverlapEmbedding_range

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
