import MumfordUpstream.CubicRelativePivotPolynomial
import MumfordUpstream.CubicRelativeClosedDivisor
import MumfordUpstream.RelativeHypersurfaceSmoothPoint
import MumfordUpstream.CubicRelativeDivisorFibre

/-! The flattened projective equations are the actual affine charts of the compact relative divisor. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory HomogeneousLocalization MvPolynomial
open CubicAlgebraicDivisorCharts CubicAlgebraicEquations CubicCompactPivotChart CubicProjectiveBaseTransition CubicProjectiveBaseLocalization
open Mumford.Cubic Mumford.CubicDivisorTransition
open OAI.AlgebraicGeometry.SheafCohomology.Projective SpaceChart.MvPolynomial

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000

variable {R : Type} [CommRing R]

private abbrev G := gradedCoordinates (Polynomial R)
private abbrev x (p : Fin 5) : MvPolynomial (Fin 5) (Polynomial R) := X p
private abbrev hx (p : Fin 5) : x (R := R) p ∈ G (R := R) 1 := X_mem_homogeneousSubmodule_one (Polynomial R) p
private abbrev F (A : CubicCoefficients R) (b : Bool) := relativeChartCubicForm A b
private abbrev I (A : CubicCoefficients R) (b : Bool) := cubicIdeal (F A b)
private abbrev q (A : CubicCoefficients R) (b : Bool) := GradedQuotient.HomogeneousIdeal.quotientGradingHom (I A b)
private abbrev G' (A : CubicCoefficients R) (b : Bool) := GradedQuotient.HomogeneousIdeal.quotientGrading (I A b)

def relativePivotReadout (p : Fin 5) : Away (G (R := R)) (x (R := R) p) ≃+* MvPolynomial (PivotIndex p) R :=
  (chartRingEquiv (Polynomial R) p).trans (relativePivotFlatten R p).symm.toRingEquiv

def relativePivotAmbientToChart (p : Fin 5) : Spec (CommRingCat.of (MvPolynomial (PivotIndex p) R)) ⟶ relativeBaseChart R :=
  Spec.map (relativePivotReadout (R := R) p).toCommRingCatIso.hom ≫ Proj.awayι G (x p) (hx p) one_pos

instance (p : Fin 5) : IsOpenImmersion (relativePivotAmbientToChart (R := R) p) := by
  unfold relativePivotAmbientToChart
  infer_instance

theorem relativePivotAmbientToChart_range (p : Fin 5) : (relativePivotAmbientToChart (R := R) p).opensRange =
    Proj.basicOpen G (x p) := by
  unfold relativePivotAmbientToChart
  rw [Scheme.Hom.opensRange_comp_of_isIso,Proj.opensRange_awayι]

private def unflattenedPivot (A : Type) [CommRing A] (p : Fin 5) :
    Spec (.of (MvPolynomial {i : Fin 5 // i ≠ p} A)) ⟶ Proj (gradedCoordinates A) :=
  Spec.map (chartRingEquiv A p).toCommRingCatIso.hom ≫
    Proj.awayι (gradedCoordinates A) (X p) (X_mem_homogeneousSubmodule_one A p) one_pos

private theorem unflattenedPivot_natural {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (p : Fin 5) :
    unflattenedPivot B p ≫ coefficientProjectiveMap f =
      Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := {i : Fin 5 // i ≠ p}) f)) ≫ unflattenedPivot A p := by
  let a := coefficientGraded f
  let T := a (X p : MvPolynomial (Fin 5) A)
  let hT := a.map_mem (X_mem_homogeneousSubmodule_one A p)
  have hP (z : MvPolynomial (Fin 5) B) (hz : z ∈ gradedCoordinates B 1) (he : z = X p) :
      Spec.map ((AwayCongr.awayCongr (𝒜 := gradedCoordinates B) he).trans (chartRingEquiv B p)).toCommRingCatIso.hom ≫
        Proj.awayι (gradedCoordinates B) z hz one_pos = unflattenedPivot B p := by
    subst z
    have hR : (AwayCongr.awayCongr (𝒜 := gradedCoordinates B) (rfl : (X p : MvPolynomial (Fin 5) B) = X p)).trans
        (chartRingEquiv B p) = chartRingEquiv B p := by ext u; rfl
    rw [hR]
    rfl
  have h₀ := hP T hT (coefficientGraded_X f p)
  have h₁ : Proj.awayι (gradedCoordinates B) T hT one_pos ≫ coefficientProjectiveMap f =
      Spec.map (CommRingCat.ofHom (Away.map a (X p))) ≫
        Proj.awayι (gradedCoordinates A) (X p) (X_mem_homogeneousSubmodule_one A p) one_pos :=
    Proj.awayι_comp_map a (coefficientGraded_irrelevant_le f) one_pos (X p) (X_mem_homogeneousSubmodule_one A p)
  rw [← h₀,Category.assoc,h₁]
  unfold unflattenedPivot
  simp only [← Category.assoc,← Spec.map_comp,← CommRingCat.ofHom_comp]
  exact congrArg (fun a => Spec.map (CommRingCat.ofHom a) ≫
    Proj.awayι (gradedCoordinates A) (X p) (X_mem_homogeneousSubmodule_one A p) one_pos) (awayMap_normalized f p)

theorem relativePivotAmbientToChart_natural {S : Type} [CommRing S] (f : R →+* S) (p : Fin 5) :
    relativePivotAmbientToChart (R := S) p ≫ coefficientProjectiveMap (Polynomial.mapRingHom f) =
      Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := PivotIndex p) f)) ≫ relativePivotAmbientToChart (R := R) p := by
  have hPivot (A : Type) [CommRing A] : relativePivotAmbientToChart (R := A) p =
      Spec.map (relativePivotFlatten A p).toRingEquiv.toCommRingCatIso.inv ≫ unflattenedPivot (Polynomial A) p := by
    unfold relativePivotAmbientToChart relativePivotReadout unflattenedPivot
    rw [← Category.assoc,← Spec.map_comp]
    rfl
  rw [hPivot S,hPivot R,Category.assoc,unflattenedPivot_natural]
  simp only [← Category.assoc,← Spec.map_comp]
  apply congrArg (· ≫ unflattenedPivot (Polynomial R) p)
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro F
  change (relativePivotFlatten S p).symm ((MvPolynomial.map (Polynomial.mapRingHom f)) F) =
    MvPolynomial.map f ((relativePivotFlatten R p).symm F)
  apply (relativePivotFlatten S p).injective
  rw [AlgEquiv.apply_symm_apply]
  have h := RingHom.congr_fun (relativePivotFlatten_natural f p) ((relativePivotFlatten R p).symm F)
  change MvPolynomial.map (Polynomial.mapRingHom f) ((relativePivotFlatten R p) ((relativePivotFlatten R p).symm F)) =
    (relativePivotFlatten S p) (MvPolynomial.map f ((relativePivotFlatten R p).symm F)) at h
  simpa only [AlgEquiv.apply_symm_apply] using h

theorem relativePivotAmbientToChart_over [Algebra ℂ R] (p : Fin 5) :
    relativePivotAmbientToChart (R := R) p ≫ relativeChartToBase R =
      Spec.map (CommRingCat.ofHom (C : R →+* MvPolynomial (PivotIndex p) R)) := by
  let j := Proj.awayι (G (R := R)) (x p) (hx p) one_pos
  let e := (relativePivotReadout (R := R) p).toCommRingCatIso
  change (Spec.map e.hom ≫ j) ≫ relativeChartToBase R = _
  unfold relativeChartToBase projectiveStructure MvPolynomialClosure.MvPolynomial.homogeneousProjπ
  simp only [← Category.assoc]
  rw [Category.assoc (Spec.map e.hom) j,Proj.awayι_toSpecZero]
  simp only [← Category.assoc,← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro y
  change (relativePivotReadout (R := R) p) (fromZeroRingHom G (Submonoid.powers (x p))
    (algebraMap (Polynomial R) (G 0) (Polynomial.C y))) = C y
  change (relativePivotFlatten R p).symm (dehomogenizeAt (Polynomial R) p (fromZeroRingHom G (Submonoid.powers (x p))
    (algebraMap (Polynomial R) (G 0) (Polynomial.C y)))) = C y
  rw [show fromZeroRingHom G (Submonoid.powers (x p)) (algebraMap (Polynomial R) (G 0) (Polynomial.C y)) =
      Away.mk G (hx p) 0 (C (Polynomial.C y)) (isHomogeneous_C (Fin 5) (Polynomial.C y)) from rfl,
    dehomogenizeAt_mk,dehomogenizeAux_C]
  exact (relativePivotFlatten R p).symm_apply_eq.mpr ((relativePivotFlatten R p).commutes y).symm

private abbrev pivotIdeal (A : CubicCoefficients R) (b : Bool) (p : Fin 5) : Ideal (MvPolynomial (PivotIndex p) R) :=
  Ideal.span {relativePivotPolynomial A b p}

private theorem relativePivotKernel (A : CubicCoefficients R) (b : Bool) (p : Fin 5) :
    (RingHom.ker (Away.map (q A b) (x p))).map (relativePivotReadout p).toRingHom = pivotIdeal A b p := by
  rw [ClosedImmersion.HomogeneousIdeal.ker_away_map_quotientGradingHom
      (hF := (F A b).property) (hs := hx p) (hI := (rfl : (I A b).toIdeal = Ideal.span {(F A b : MvPolynomial (Fin 5) (Polynomial R))})),
    Ideal.map_span,Set.image_singleton]
  congr 2
  change (relativePivotFlatten R p).symm (dehomogenizeAt (Polynomial R) p (Away.mk G (hx p) 3 (F A b) (F A b).property)) = _
  rw [dehomogenizeAt_mk]
  rfl

private def relativePivotDivisorReadout (A : CubicCoefficients R) (b : Bool) (p : Fin 5) :
    (MvPolynomial (PivotIndex p) R ⧸ pivotIdeal A b p) ≃+* Away (G' A b) (q A b (x p)) :=
  ((Ideal.quotientEquiv (RingHom.ker (Away.map (q A b) (x p))) (pivotIdeal A b p)
       (relativePivotReadout p) (relativePivotKernel A b p).symm).symm).trans
    (RingHom.quotientKerEquivOfSurjective
      (ClosedImmersion.HomogeneousIdeal.away_map_quotientGradingHom_surjective (I A b) (hx p)))

private theorem relativePivotDivisorReadout_square (A : CubicCoefficients R) (b : Bool) (p : Fin 5) :
    CommRingCat.ofHom (Away.map (q A b) (x p)) ≫ (relativePivotDivisorReadout A b p).toCommRingCatIso.inv =
      (relativePivotReadout (R := R) p).toCommRingCatIso.hom ≫ CommRingCat.ofHom (Ideal.Quotient.mk (pivotIdeal A b p)) := by
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro y
  change (relativePivotDivisorReadout A b p).symm (Away.map (q A b) (x p) y) =
    Ideal.Quotient.mk _ ((relativePivotReadout (R := R) p) y)
  apply (relativePivotDivisorReadout A b p).injective
  simp only [RingEquiv.apply_symm_apply,relativePivotDivisorReadout,RingEquiv.trans_apply,
    Ideal.quotientEquiv_symm_mk,RingHom.quotientKerEquivOfSurjective_apply_mk,RingEquiv.symm_apply_apply] <;> rfl

def relativePivotDivisorToChart (A : CubicCoefficients R) (b : Bool) (p : Fin 5) :
    Spec (CommRingCat.of (hypersurfaceRing (relativePivotPolynomial A b p))) ⟶ cubicChart (F A b) :=
  Spec.map (relativePivotDivisorReadout A b p).toCommRingCatIso.inv ≫
    Proj.awayι (G' A b) (q A b (x p)) (GradedQuotient.HomogeneousIdeal.mk_mem_quotientGrading (I A b) (hx p)) one_pos

instance (A : CubicCoefficients R) (b : Bool) (p : Fin 5) : IsOpenImmersion (relativePivotDivisorToChart A b p) := by
  unfold relativePivotDivisorToChart
  infer_instance

theorem relativePivotDivisorToChart_isPullback (A : CubicCoefficients R) (b : Bool) (p : Fin 5) :
    IsPullback (hypersurfaceInAmbient (relativePivotPolynomial A b p))
      (relativePivotDivisorToChart A b p) (relativePivotAmbientToChart p) (cubicChartImmersion (F A b)) := by
  have hComm : relativePivotDivisorToChart A b p ≫ cubicChartImmersion (F A b) =
      hypersurfaceInAmbient (relativePivotPolynomial A b p) ≫ relativePivotAmbientToChart p := by
    let j := Proj.awayι (G' A b) (q A b (x p)) (GradedQuotient.HomogeneousIdeal.mk_mem_quotientGrading (I A b) (hx p)) one_pos
    have h : j ≫ cubicChartImmersion (F A b) =
        Spec.map (CommRingCat.ofHom (Away.map (q A b) (x p))) ≫ Proj.awayι G (x p) (hx p) one_pos :=
      Proj.awayι_comp_map (q A b) (GradedQuotient.HomogeneousIdeal.quotientGradingHom_irrelevant_le (I A b)) one_pos (x p) (hx p)
    change (Spec.map (relativePivotDivisorReadout A b p).toCommRingCatIso.inv ≫ j) ≫ _ = _
    rw [Category.assoc,h,relativePivotAmbientToChart]
    change _ = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (pivotIdeal A b p))) ≫ _
    simp only [← Category.assoc,← Spec.map_comp,relativePivotDivisorReadout_square]
  apply IsOpenImmersion.isPullback _ _ _ _ hComm
  have hD : (relativePivotDivisorToChart A b p).opensRange = Proj.basicOpen (G' A b) (q A b (x p)) := by
    unfold relativePivotDivisorToChart
    rw [Scheme.Hom.opensRange_comp_of_isIso,Proj.opensRange_awayι]
  rw [relativePivotAmbientToChart_range,hD]
  exact Proj.map_preimage_basicOpen (q A b)
    (GradedQuotient.HomogeneousIdeal.quotientGradingHom_irrelevant_le (I A b)) (x p)

theorem relativeClosedCubic_pivot_isPullback [Algebra ℂ R] {A : CubicCoefficients R}
    (C₀ : RelativeClosedCubic A) (b : Bool) (p : Fin 5) :
    IsPullback (hypersurfaceInAmbient (relativePivotPolynomial A b p))
      (relativePivotDivisorToChart A b p ≫ C₀.chart b) (relativePivotAmbientToChart p ≫ cubicRelativeChartEmbedding R b) C₀.inclusion :=
  (relativePivotDivisorToChart_isPullback A b p).paste_vert (C₀.chart_pullback b).flip

#print axioms relativePivotAmbientToChart_over
#print axioms relativePivotAmbientToChart_natural
#print axioms relativePivotDivisorToChart_isPullback
#print axioms relativeClosedCubic_pivot_isPullback

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
