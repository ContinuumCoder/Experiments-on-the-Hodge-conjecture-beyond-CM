import MumfordUpstream.CubicRelativeAmbient
import MumfordUpstream.CubicProjectiveCoefficientBaseChange
import Mathlib.Algebra.MvPolynomial.Equiv

/-! Both relative homogeneous charts are identified with their actual open subschemes of the compact ambient. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open CubicAlgebraicAmbient CubicAlgebraicFormsModel CubicProjectiveBaseTransition

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000

private theorem pUnitAlgEquiv_map {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) :
    (MvPolynomial.uniqueAlgEquiv (R := B) PUnit).toRingHom.comp (MvPolynomial.map f) =
      (Polynomial.mapRingHom f).comp (MvPolynomial.uniqueAlgEquiv (R := A) PUnit).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [MvPolynomial.uniqueAlgEquiv]
  · intro i
    simp [MvPolynomial.uniqueAlgEquiv]

/-- The ordinary coefficient change of the univariate polynomial ring
is cartesian on spectra. -/
theorem polynomialCoefficient_isPullback {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) :
    IsPullback (Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom f)))
      (Spec.map (CommRingCat.ofHom (Polynomial.C : B →+* Polynomial B)))
      (Spec.map (CommRingCat.ofHom (Polynomial.C : A →+* Polynomial A)))
      (Spec.map (CommRingCat.ofHom f)) := by
  let eA := MvPolynomial.uniqueAlgEquiv (R := A) PUnit
  let eB := MvPolynomial.uniqueAlgEquiv (R := B) PUnit
  let i := Scheme.Spec.mapIso eB.symm.toRingEquiv.toCommRingCatIso.op
  let j := Scheme.Spec.mapIso eA.symm.toRingEquiv.toCommRingCatIso.op
  refine (affinePolynomialCoefficient_isPullback PUnit f).of_iso i j (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · change Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := PUnit) f)) ≫
        Spec.map (CommRingCat.ofHom eA.symm.toRingHom) =
      Spec.map (CommRingCat.ofHom eB.symm.toRingHom) ≫ Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom f))
    rw [← Spec.map_comp,← Spec.map_comp,← CommRingCat.ofHom_comp,← CommRingCat.ofHom_comp]
    congr 2
    apply RingHom.ext
    intro p
    apply eB.injective
    have hm := DFunLike.congr_fun (pUnitAlgEquiv_map f) (eA.symm p)
    change eB (MvPolynomial.map f (eA.symm p)) = Polynomial.mapRingHom f (eA (eA.symm p)) at hm
    change eB (MvPolynomial.map f (eA.symm p)) = eB (eB.symm (Polynomial.mapRingHom f p))
    simpa only [AlgEquiv.apply_symm_apply] using hm
  · simp only [Iso.refl_hom,Category.comp_id]
    change Spec.map (CommRingCat.ofHom (C : B →+* MvPolynomial PUnit B)) =
      Spec.map (CommRingCat.ofHom eB.symm.toRingHom) ≫ Spec.map (CommRingCat.ofHom Polynomial.C)
    rw [← Spec.map_comp,← CommRingCat.ofHom_comp]
    congr 2
    exact (RingHom.ext eB.symm.commutes).symm
  · simp only [Iso.refl_hom,Category.comp_id]
    change Spec.map (CommRingCat.ofHom (C : A →+* MvPolynomial PUnit A)) =
      Spec.map (CommRingCat.ofHom eA.symm.toRingHom) ≫ Spec.map (CommRingCat.ofHom Polynomial.C)
    rw [← Spec.map_comp,← CommRingCat.ofHom_comp]
    congr 2
    exact (RingHom.ext eA.symm.commutes).symm
  · simp

attribute [local instance] MvPolynomial.gradedAlgebra

variable (R : Type) [CommRing R] [Algebra ℂ R]

abbrev relativeBaseChart := Proj (gradedCoordinates (Polynomial R))

def relativeChartToBase : relativeBaseChart R ⟶ Spec (CommRingCat.of R) :=
  projectiveStructure (Polynomial R) ≫ Spec.map (CommRingCat.ofHom Polynomial.C)

def relativeChartToOriginalChart : relativeBaseChart R ⟶ affineBaseModel :=
  coefficientProjectiveMap (Polynomial.mapRingHom (algebraMap ℂ R))

private theorem relativeChart_outerPullback (j : Bool) :
    IsPullback (relativeChartToOriginalChart R) (relativeChartToBase R)
      (chartImmersion j ≫ cubicAmbientToComplex) (Spec.map (CommRingCat.ofHom (algebraMap ℂ R))) := by
  letI : Algebra (Polynomial ℂ) (Polynomial R) := (Polynomial.mapRingHom (algebraMap ℂ R)).toAlgebra
  have h := (coefficientProjectiveMap_isPullback (Polynomial ℂ) (Polynomial R)).paste_vert
    (polynomialCoefficient_isPullback (algebraMap ℂ R))
  change IsPullback (relativeChartToOriginalChart R) (relativeChartToBase R)
    (chartImmersion j ≫ cubicAmbientToComplex) (Spec.map (CommRingCat.ofHom (algebraMap ℂ R)))
  rw [show chartImmersion j ≫ cubicAmbientToComplex = affineStructure from (affineModelEmbedding j).w]
  exact h

def cubicRelativeChartEmbedding (j : Bool) : relativeBaseChart R ⟶ cubicRelativeAmbient R :=
  pullback.lift (relativeChartToOriginalChart R ≫ chartImmersion j) (relativeChartToBase R)
    ((Category.assoc _ _ _).trans (relativeChart_outerPullback R j).w)

theorem cubicRelativeChartEmbedding_isPullback (j : Bool) :
    IsPullback (relativeChartToOriginalChart R) (cubicRelativeChartEmbedding R j) (chartImmersion j)
      (pullback.fst cubicAmbientToComplex (Spec.map (CommRingCat.ofHom (algebraMap ℂ R)))) := by
  have h := relativeChart_outerPullback R j
  have hS : cubicRelativeChartEmbedding R j ≫ cubicRelativeAmbientProjection R = relativeChartToBase R :=
    pullback.lift_snd _ _ _
  rw [← hS] at h
  exact h.of_bot (pullback.lift_fst _ _ _).symm (IsPullback.of_hasPullback _ _)

instance (j : Bool) : IsOpenImmersion (cubicRelativeChartEmbedding R j) :=
  MorphismProperty.of_isPullback (cubicRelativeChartEmbedding_isPullback R j) inferInstance

theorem cubicRelativeChartEmbedding_over (j : Bool) :
    cubicRelativeChartEmbedding R j ≫ cubicRelativeAmbientProjection R = relativeChartToBase R :=
  pullback.lift_snd _ _ _

theorem cubicRelativeChartEmbedding_cover :
    (cubicRelativeChartEmbedding R false).opensRange ⊔ (cubicRelativeChartEmbedding R true).opensRange = ⊤ := by
  let a := pullback.fst cubicAmbientToComplex (Spec.map (CommRingCat.ofHom (algebraMap ℂ R)))
  have h (j : Bool) : (cubicRelativeChartEmbedding R j).opensRange = a ⁻¹ᵁ (chartImmersion j).opensRange := by
    simpa only [Scheme.Hom.preimage_top,Scheme.Hom.image_top_eq_opensRange] using
      IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback (cubicRelativeChartEmbedding_isPullback R j) (⊤ : affineBaseModel.Opens)
  rw [h,h,← Scheme.Hom.preimage_sup,baseOpens_cover,Scheme.Hom.preimage_top]

#print axioms polynomialCoefficient_isPullback
#print axioms cubicRelativeChartEmbedding_isPullback
#print axioms cubicRelativeChartEmbedding_cover

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
