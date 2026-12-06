import MumfordUpstream.CubicRelativeFiniteOpen
import MumfordUpstream.CubicRelativeClosedDivisor
import MumfordUpstream.CubicCompactAffineChart

/-! The finite affine part of the compact relative cubic is the quotient by the actual finite equation. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomogeneousLocalization MvPolynomial
open CubicAlgebraicEquations CubicAlgebraicDivisorCharts CubicProjectiveBaseTransition
open Mumford.Cubic.Toric Mumford.CubicDivisorTransition
open OAI.AlgebraicGeometry.SheafCohomology.Projective SpaceChart.MvPolynomial

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3300000

variable {R : Type} [CommRing R]

private abbrev P := RelativeNewtonCoordinates R
private abbrev G := gradedCoordinates (Polynomial R)
private abbrev x : MvPolynomial (Fin 5) (Polynomial R) := X 0
private abbrev hx : x (R := R) ∈ G (R := R) 1 := X_mem_homogeneousSubmodule_one (Polynomial R) 0
private abbrev F (A : CubicCoefficients R) := relativeChartCubicForm A false
private abbrev I (A : CubicCoefficients R) := cubicIdeal (F A)
private abbrev q (A : CubicCoefficients R) := GradedQuotient.HomogeneousIdeal.quotientGradingHom (I A)
private abbrev G' (A : CubicCoefficients R) := GradedQuotient.HomogeneousIdeal.quotientGrading (I A)

def relativeFiniteDivisorEquation (A : CubicCoefficients R) : P (R := R) :=
  finiteEquation (A.map C) (X 0) 1 (X 1) (X 2) (X 3) (X 4)

abbrev relativeFiniteDivisorIdeal (A : CubicCoefficients R) : Ideal (P (R := R)) :=
  Ideal.span {relativeFiniteDivisorEquation A}

private def affineReadout : Away (G (R := R)) (x (R := R)) ≃+* P (R := R) :=
  (chartRingEquiv (Polynomial R) (0 : Fin 5)).trans (relativeAffinePolynomialEquiv R).symm.toRingEquiv

private theorem affineDivisorKernel (A : CubicCoefficients R) :
    (RingHom.ker (Away.map (q A) x)).map (affineReadout (R := R)).toRingHom = relativeFiniteDivisorIdeal A := by
  rw [ClosedImmersion.HomogeneousIdeal.ker_away_map_quotientGradingHom
      (hF := (F A).property) (hs := hx) (hI := (rfl : (I A).toIdeal = Ideal.span {(F A : MvPolynomial (Fin 5) (Polynomial R))})),
    Ideal.map_span,Set.image_singleton]
  congr 2
  change (relativeAffinePolynomialEquiv R).symm (dehomogenizeAt (Polynomial R) 0 (Away.mk G hx 3 (F A) (F A).property)) = _
  rw [dehomogenizeAt_mk]
  exact relativeFiniteCubicEquation_formula A

private def affineDivisorReadout (A : CubicCoefficients R) :
    (P (R := R) ⧸ relativeFiniteDivisorIdeal A) ≃+* Away (G' A) (q A x) :=
  ((Ideal.quotientEquiv (RingHom.ker (Away.map (q A) x)) (relativeFiniteDivisorIdeal A)
       (affineReadout (R := R)) (affineDivisorKernel A).symm).symm).trans
    (RingHom.quotientKerEquivOfSurjective
      (ClosedImmersion.HomogeneousIdeal.away_map_quotientGradingHom_surjective (I A) hx))

private theorem affineDivisorReadout_square (A : CubicCoefficients R) :
    CommRingCat.ofHom (Away.map (q A) x) ≫ (affineDivisorReadout A).toCommRingCatIso.inv =
      (affineReadout (R := R)).toCommRingCatIso.hom ≫ CommRingCat.ofHom (Ideal.Quotient.mk (relativeFiniteDivisorIdeal A)) := by
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro y
  change (affineDivisorReadout A).symm (Away.map (q A) x y) =
    Ideal.Quotient.mk _ ((affineReadout (R := R)) y)
  apply (affineDivisorReadout A).injective
  simp only [RingEquiv.apply_symm_apply,affineDivisorReadout,RingEquiv.trans_apply,
    Ideal.quotientEquiv_symm_mk,RingHom.quotientKerEquivOfSurjective_apply_mk,RingEquiv.symm_apply_apply] <;> rfl

def relativeFiniteDivisorToChart (A : CubicCoefficients R) :
    Spec (CommRingCat.of (P (R := R) ⧸ relativeFiniteDivisorIdeal A)) ⟶ cubicChart (F A) :=
  Spec.map (affineDivisorReadout A).toCommRingCatIso.inv ≫
    Proj.awayι (G' A) (q A x) (GradedQuotient.HomogeneousIdeal.mk_mem_quotientGrading (I A) hx) one_pos

private instance (A : CubicCoefficients R) : IsOpenImmersion (relativeFiniteDivisorToChart A) := by
  unfold relativeFiniteDivisorToChart
  infer_instance

private theorem relativeFiniteAffineToChart_readout :
    relativeFiniteAffineToChart R = Spec.map (affineReadout (R := R)).toCommRingCatIso.hom ≫ Proj.awayι G x hx one_pos := by
  rw [relativeFiniteAffineToChart_factor,← Category.assoc,← Spec.map_comp]
  rfl

private theorem relativeFiniteDivisorToChart_comm (A : CubicCoefficients R) :
    relativeFiniteDivisorToChart A ≫ cubicChartImmersion (F A) =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (relativeFiniteDivisorIdeal A))) ≫ relativeFiniteAffineToChart R := by
  let j := Proj.awayι (G' A) (q A x) (GradedQuotient.HomogeneousIdeal.mk_mem_quotientGrading (I A) hx) one_pos
  have h : j ≫ cubicChartImmersion (F A) =
      Spec.map (CommRingCat.ofHom (Away.map (q A) x)) ≫ Proj.awayι G x hx one_pos :=
    Proj.awayι_comp_map (q A) (GradedQuotient.HomogeneousIdeal.quotientGradingHom_irrelevant_le (I A)) one_pos x hx
  change (Spec.map (affineDivisorReadout A).toCommRingCatIso.inv ≫ j) ≫ _ = _
  rw [Category.assoc,h,relativeFiniteAffineToChart_readout]
  simp only [← Category.assoc,← Spec.map_comp,affineDivisorReadout_square]

private theorem relativeFiniteDivisorToChart_isPullback (A : CubicCoefficients R) :
    IsPullback (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (relativeFiniteDivisorIdeal A))))
      (relativeFiniteDivisorToChart A) (relativeFiniteAffineToChart R) (cubicChartImmersion (F A)) := by
  apply IsOpenImmersion.isPullback _ _ _ _ (relativeFiniteDivisorToChart_comm A)
  have hA : (relativeFiniteAffineToChart R).opensRange = Proj.basicOpen G x := by
    let g := Spec.map (affineReadout (R := R)).toCommRingCatIso.hom ≫ Proj.awayι G x hx one_pos
    have hg : relativeFiniteAffineToChart R = g := relativeFiniteAffineToChart_readout
    have hr : (relativeFiniteAffineToChart R).opensRange = g.opensRange := by
      apply SetLike.coe_injective
      simp only [Scheme.Hom.coe_opensRange]
      exact congrArg (fun t : Spec (CommRingCat.of (P (R := R))) ⟶ relativeBaseChart R => Set.range t) hg
    rw [hr,Scheme.Hom.opensRange_comp_of_isIso,Proj.opensRange_awayι]
  have hD : (relativeFiniteDivisorToChart A).opensRange = Proj.basicOpen (G' A) (q A x) := by
    unfold relativeFiniteDivisorToChart
    rw [Scheme.Hom.opensRange_comp_of_isIso,Proj.opensRange_awayι]
  rw [hA,hD]
  exact Proj.map_preimage_basicOpen (q A)
    (GradedQuotient.HomogeneousIdeal.quotientGradingHom_irrelevant_le (I A)) x

variable [Algebra ℂ R]

/-- The global compact relative divisor meets the modification's actual
affine chart in the literal quotient by the finite polynomial equation. -/
theorem relativeClosedCubic_affine_isPullback {A : CubicCoefficients R} (C : RelativeClosedCubic A) :
    IsPullback (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (relativeFiniteDivisorIdeal A))))
      (relativeFiniteDivisorToChart A ≫ C.chart false) (cubicRelativeFiniteAffineEmbedding R) C.inclusion := by
  rw [← cubicRelativeFiniteAffineEmbedding_viaProjective R]
  exact (relativeFiniteDivisorToChart_isPullback A).paste_vert (C.chart_pullback false).flip

#print axioms relativeClosedCubic_affine_isPullback

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
