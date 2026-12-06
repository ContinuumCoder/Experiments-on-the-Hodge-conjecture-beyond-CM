import MumfordUpstream.CubicRelativeLaurentCharts
import MumfordUpstream.CubicAlgebraicOverlapEquations

/-! The diagonal Laurent transition on the relative charts is the base change of the original transition. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomogeneousIdeal MvPolynomial
open CubicAlgebraicAmbient CubicAlgebraicEquations CubicAlgebraicFormsModel CubicProjectiveBaseTransition
open CubicProjectiveBaseLocalization

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4300000

variable (R : Type) [CommRing R] [Algebra ℂ R]

abbrev relativeInfinityGraded : gradedCoordinates (Polynomial R) →+*ᵍ gradedCoordinates (LaurentPolynomial R) :=
  coefficientGraded (algebraMap (Polynomial R) (LaurentPolynomial R))

abbrev relativeFiniteGraded : gradedCoordinates (Polynomial R) →+*ᵍ gradedCoordinates (LaurentPolynomial R) :=
  (coordinateScaleGraded (relativeCoordinateScales (R := R))).comp
    ((coefficientGraded LaurentPolynomial.invert.toRingHom).comp (relativeInfinityGraded R))

theorem relativeInfinityGraded_irrelevant :
    (gradedCoordinates (LaurentPolynomial R))₊ ≤ (gradedCoordinates (Polynomial R))₊.map (relativeInfinityGraded R) :=
  coefficientGraded_irrelevant_le (algebraMap _ _)

theorem relativeFiniteGraded_irrelevant :
    (gradedCoordinates (LaurentPolynomial R))₊ ≤ (gradedCoordinates (Polynomial R))₊.map (relativeFiniteGraded R) := by
  let I := gradedCoordinates (Polynomial R)
  let J := gradedCoordinates (LaurentPolynomial R)
  let a : I →+*ᵍ J := relativeInfinityGraded R
  let b : J →+*ᵍ J := coefficientGraded LaurentPolynomial.invert.toRingHom
  let c : J →+*ᵍ J := coordinateScaleGraded (relativeCoordinateScales (R := R))
  have hb : J₊ ≤ J₊.map b := coefficientGraded_irrelevant_le ((LaurentPolynomial.invert (R := R)).toRingHom)
  have hc : J₊ ≤ J₊.map c := coordinateScale_irrelevant_le (relativeCoordinateScales (R := R))
  have hba : J₊ ≤ I₊.map (b.comp a) := irrelevant_le_map_comp (relativeInfinityGraded_irrelevant R) hb
  exact irrelevant_le_map_comp hba hc

def relativeOverlapToInfinity : relativeOverlap R ⟶ relativeBaseChart R :=
  coefficientProjectiveMap (algebraMap (Polynomial R) (LaurentPolynomial R))

def relativeOverlapToFinite : relativeOverlap R ⟶ relativeBaseChart R :=
  (projectiveDiagonalIso (relativeCoordinateScales (R := R))).hom ≫
    (coefficientProjectiveIso LaurentPolynomial.invert.toRingEquiv).hom ≫ relativeOverlapToInfinity R

theorem relativeOverlapToFinite_eq_projMap :
    relativeOverlapToFinite R = Proj.map (relativeFiniteGraded R) (relativeFiniteGraded_irrelevant R) := by
  change Proj.map (coordinateScaleGraded (relativeCoordinateScales (R := R))) (coordinateScale_irrelevant_le _) ≫
    Proj.map (coefficientGraded LaurentPolynomial.invert.toRingHom) (coefficientGraded_irrelevant_le _) ≫
    Proj.map (relativeInfinityGraded R) (relativeInfinityGraded_irrelevant R) = _
  rw [← Proj.map_comp,← Proj.map_comp]

instance : IsOpenImmersion (relativeOverlapToInfinity R) :=
  coefficientLocalization_openImmersion (Polynomial.X : Polynomial R)

instance : IsOpenImmersion (relativeOverlapToFinite R) := by unfold relativeOverlapToFinite; infer_instance

def relativeOverlapToChart (j : Bool) : relativeOverlap R ⟶ relativeBaseChart R :=
  if j then relativeOverlapToInfinity R else relativeOverlapToFinite R

instance (j : Bool) : IsOpenImmersion (relativeOverlapToChart R j) := by
  cases j
  · exact inferInstanceAs (IsOpenImmersion (relativeOverlapToFinite R))
  · exact inferInstanceAs (IsOpenImmersion (relativeOverlapToInfinity R))

private theorem relativeOverlapToInfinity_over :
    relativeOverlapToInfinity R ≫ relativeChartToBase R = relativeOverlapToBase R := by
  unfold relativeOverlapToInfinity relativeChartToBase relativeOverlapToBase
  rw [← Category.assoc,coefficientProjectiveMap_over,Category.assoc,← Spec.map_comp,← CommRingCat.ofHom_comp]
  have h : (algebraMap (Polynomial R) (LaurentPolynomial R)).comp Polynomial.C = LaurentPolynomial.C :=
    RingHom.ext Polynomial.toLaurent_C
  rw [h]

private theorem relativeOverlapInvert_over :
    (coefficientProjectiveIso (LaurentPolynomial.invert (R := R)).toRingEquiv).hom ≫ relativeOverlapToBase R =
      relativeOverlapToBase R := by
  change coefficientProjectiveMap LaurentPolynomial.invert.toRingHom ≫ relativeOverlapToBase R = _
  unfold relativeOverlapToBase
  rw [← Category.assoc,coefficientProjectiveMap_over,Category.assoc,← Spec.map_comp,← CommRingCat.ofHom_comp]
  have h : ((LaurentPolynomial.invert (R := R)).toRingHom).comp LaurentPolynomial.C = LaurentPolynomial.C :=
    RingHom.ext LaurentPolynomial.invert_C
  rw [h]

theorem relativeOverlapToChart_over (j : Bool) :
    relativeOverlapToChart R j ≫ relativeChartToBase R = relativeOverlapToBase R := by
  cases j
  · change ((projectiveDiagonalIso (relativeCoordinateScales (R := R))).hom ≫
       (coefficientProjectiveIso LaurentPolynomial.invert.toRingEquiv).hom ≫ relativeOverlapToInfinity R) ≫
       relativeChartToBase R = _
    rw [Category.assoc,Category.assoc,relativeOverlapToInfinity_over,relativeOverlapInvert_over]
    unfold relativeOverlapToBase
    rw [← Category.assoc,projectiveDiagonalIso_over]
  · exact relativeOverlapToInfinity_over R

private abbrev eP := Polynomial.mapRingHom (algebraMap ℂ R)
private abbrev eL := laurentCoefficientMap (algebraMap ℂ R)

private theorem laurentCoefficient_invert_commute :
    (eL R).comp (LaurentPolynomial.invert (R := ℂ)).toRingHom =
      (LaurentPolynomial.invert (R := R)).toRingHom.comp (eL R) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (Polynomial.X : Polynomial ℂ))
  change ((eL R).comp LaurentPolynomial.invert.toRingHom).comp Polynomial.toLaurent =
    (LaurentPolynomial.invert.toRingHom.comp (eL R)).comp Polynomial.toLaurent
  apply Polynomial.ringHom_ext
  · intro x
    change eL R (LaurentPolynomial.invert (Polynomial.toLaurent (Polynomial.C x))) =
      LaurentPolynomial.invert (eL R (Polynomial.toLaurent (Polynomial.C x)))
    simp [eL,laurentCoefficientMap]
  · change eL R (LaurentPolynomial.invert (Polynomial.toLaurent (Polynomial.X : Polynomial ℂ))) =
      LaurentPolynomial.invert (eL R (Polynomial.toLaurent (Polynomial.X : Polynomial ℂ)))
    rw [Polynomial.toLaurent_X,LaurentPolynomial.invert_T]
    change LaurentPolynomial.eval₂ _ _ (LaurentPolynomial.T (-1)) =
      LaurentPolynomial.invert (LaurentPolynomial.eval₂ _ _ (LaurentPolynomial.T 1))
    rw [LaurentPolynomial.eval₂_T,LaurentPolynomial.eval₂_T,zpow_one,zpow_neg_one]
    change LaurentPolynomial.T (-1) = LaurentPolynomial.invert (LaurentPolynomial.T 1)
    rw [LaurentPolynomial.invert_T]

private theorem laurentCoefficient_scales (i : Fin 5) :
    eL R (finiteCoordinateScales i : LaurentPolynomial ℂ) = (relativeCoordinateScales (R := R) i : LaurentPolynomial R) := by
  have hPos : eL R (LaurentPolynomial.T 1) = LaurentPolynomial.T 1 := by
    change LaurentPolynomial.eval₂ _ _ _ = _
    rw [LaurentPolynomial.eval₂_T,zpow_one]
    rfl
  have hNeg : eL R (LaurentPolynomial.T (-1)) = LaurentPolynomial.T (-1) := by
    change LaurentPolynomial.eval₂ _ _ _ = _
    rw [LaurentPolynomial.eval₂_T,zpow_neg_one]
    rfl
  fin_cases i
  · exact hPos
  · exact (eL R).map_one
  · exact (eL R).map_one
  · exact hPos
  · exact hNeg

private theorem relativeInfiniteGraded_natural :
    (coefficientGraded (eL R)).comp CubicAlgebraicOverlapEquations.infinityGradedPullback =
      (relativeInfinityGraded R).comp (coefficientGraded (eP R)) := by
  ext p : 1
  change (MvPolynomial.map (eL R)) ((MvPolynomial.map Polynomial.toLaurent) p) =
    (MvPolynomial.map Polynomial.toLaurent) ((MvPolynomial.map (eP R)) p)
  rw [MvPolynomial.map_map,MvPolynomial.map_map,laurentCoefficientMap_toLaurent]

private theorem relativeFiniteGraded_natural :
    (coefficientGraded (eL R)).comp CubicAlgebraicOverlapEquations.finiteGradedPullback =
      (relativeFiniteGraded R).comp (coefficientGraded (eP R)) := by
  have h : ((coefficientGraded (eL R)).comp CubicAlgebraicOverlapEquations.finiteGradedPullback).toRingHom =
      ((relativeFiniteGraded R).comp (coefficientGraded (eP R))).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro x
      simp only [GradedRingHom.coe_toRingHom,GradedRingHom.comp_apply,CubicAlgebraicOverlapEquations.finiteGradedPullback,
        relativeFiniteGraded,CubicAlgebraicOverlapEquations.infinityGradedPullback,relativeInfinityGraded,
        coefficientGraded_C,coordinateScaleGraded_C]
      congr 1
      have hi := DFunLike.congr_fun (laurentCoefficient_invert_commute R) (Polynomial.toLaurent x)
      have hl := DFunLike.congr_fun (laurentCoefficientMap_toLaurent (algebraMap ℂ R)) x
      exact hi.trans (congrArg LaurentPolynomial.invert hl)
    · intro j
      simp only [GradedRingHom.coe_toRingHom,GradedRingHom.comp_apply,CubicAlgebraicOverlapEquations.finiteGradedPullback_X,
        CubicAlgebraicOverlapEquations.finiteScalingCoefficient,relativeFiniteGraded,relativeInfinityGraded,
        coefficientGraded_X,coefficientGraded_C,map_mul,coordinateScaleGraded_X,laurentCoefficient_scales]
  ext p : 1
  exact DFunLike.congr_fun h p

private theorem originalFinite_irrelevant :
    (gradedCoordinates overlapBase)₊ ≤ (gradedCoordinates chartBase)₊.map CubicAlgebraicOverlapEquations.finiteGradedPullback :=
  irrelevant_le_map_comp (irrelevant_le_map_comp
    (coefficientGraded_irrelevant_le (algebraMap chartBase overlapBase))
    (coefficientGraded_irrelevant_le baseInversion.toRingHom)) (coordinateScale_irrelevant_le finiteCoordinateScales)

private theorem originalFinite_isProjMap :
    overlapToFinite = Proj.map CubicAlgebraicOverlapEquations.finiteGradedPullback originalFinite_irrelevant := by
  change Proj.map (coordinateScaleGraded finiteCoordinateScales) (coordinateScale_irrelevant_le _) ≫
    Proj.map (coefficientGraded baseInversion.toRingHom) (coefficientGraded_irrelevant_le _) ≫
    Proj.map CubicAlgebraicOverlapEquations.infinityGradedPullback (coefficientGraded_irrelevant_le _) = _
  rw [← Proj.map_comp,← Proj.map_comp]

private theorem projMap_congr {A B : Type} [CommRing A] [CommRing B]
    (f g : gradedCoordinates A →+*ᵍ gradedCoordinates B)
    (hf : (gradedCoordinates B)₊ ≤ (gradedCoordinates A)₊.map f)
    (hg : (gradedCoordinates B)₊ ≤ (gradedCoordinates A)₊.map g) (h : f = g) :
    Proj.map f hf = Proj.map g hg := by
  subst g
  rfl

theorem relativeOverlapToChart_natural (j : Bool) :
    relativeOverlapToChart R j ≫ relativeChartToOriginalChart R = relativeOverlapToOriginal R ≫ overlapToChart j := by
  cases j
  · change relativeOverlapToFinite R ≫ coefficientProjectiveMap (eP R) = coefficientProjectiveMap (eL R) ≫ overlapToFinite
    rw [relativeOverlapToFinite_eq_projMap,originalFinite_isProjMap]
    unfold coefficientProjectiveMap
    rw [← Proj.map_comp,← Proj.map_comp]
    exact projMap_congr _ _ _ _ (relativeFiniteGraded_natural R).symm
  · change relativeOverlapToInfinity R ≫ coefficientProjectiveMap (eP R) = coefficientProjectiveMap (eL R) ≫ overlapToInfinity
    unfold relativeOverlapToInfinity overlapToInfinity coefficientProjectiveMap
    rw [← Proj.map_comp,← Proj.map_comp]
    exact projMap_congr _ _ _ _ (relativeInfiniteGraded_natural R).symm

theorem relativeOverlapToChart_comm (j : Bool) :
    relativeOverlapToChart R j ≫ cubicRelativeChartEmbedding R j = cubicRelativeOverlapEmbedding R := by
  apply pullback.hom_ext
  · rw [Category.assoc,(cubicRelativeChartEmbedding_isPullback R j).w.symm,← Category.assoc,
      relativeOverlapToChart_natural,Category.assoc,ambientChartOverlap_comm]
    exact (cubicRelativeOverlapEmbedding_isPullback R).w
  · change (relativeOverlapToChart R j ≫ cubicRelativeChartEmbedding R j) ≫ cubicRelativeAmbientProjection R = _
    rw [Category.assoc,cubicRelativeChartEmbedding_over,relativeOverlapToChart_over]
    exact (pullback.lift_snd _ _ _).symm

#print axioms relativeOverlapToChart_comm

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
