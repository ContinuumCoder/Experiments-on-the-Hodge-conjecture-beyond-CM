import MumfordUpstream.CubicAlgebraicEquations
import OAI.AlgebraicGeometry.Divisors.LineBundles.Cartier.IdealBundle
import OAI.AlgebraicGeometry.SheafCohomology.Projective.MvPolynomialClosure

/-! # The effective Cartier divisors on the two affine base charts -/

namespace MumfordUpstream.CubicAlgebraicDivisorCharts

open AlgebraicGeometry CategoryTheory HomogeneousLocalization MvPolynomial
open CubicAlgebraicAmbient CubicAlgebraicEquations
open Mumford.CubicDivisorTransition
open OAI.AlgebraicGeometry.Divisors.LineBundles
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra

variable {B : Type} [CommRing B]

private abbrev grading (B : Type) [CommRing B] := homogeneousSubmodule (Fin 5) B

def cubicIdeal (F : grading B 3) : HomogeneousIdeal (grading B) :=
  ⟨Ideal.span {(F : MvPolynomial (Fin 5) B)}, Ideal.homogeneous_span _ _ fun x hx => by
    rw [Set.mem_singleton_iff] at hx
    subst x
    exact ⟨3, F.property⟩⟩

abbrev cubicChart (F : grading B 3) := Proj (GradedQuotient.HomogeneousIdeal.quotientGrading (cubicIdeal F))

def cubicChartImmersion (F : grading B 3) : cubicChart F ⟶ Proj (grading B) :=
  Proj.map (GradedQuotient.HomogeneousIdeal.quotientGradingHom (cubicIdeal F))
    (GradedQuotient.HomogeneousIdeal.quotientGradingHom_irrelevant_le (cubicIdeal F))

instance (F : grading B 3) : IsClosedImmersion (cubicChartImmersion F) :=
  ClosedImmersion.HomogeneousIdeal.isClosedImmersion_proj_map_quotientGradingHom (cubicIdeal F)

abbrev cubicCoordinateOpen (B : Type) [CommRing B] (i : Fin 5) : (Proj (grading B)).affineOpens :=
  ⟨MvPolynomialClosure.MvPolynomial.coordinateOpen (R := B) i,
    MvPolynomialClosure.MvPolynomial.coordinateOpen_isAffineOpen (R := B) i⟩

def cubicChartFraction (F : grading B 3) (i : Fin 5) : Away (grading B) (X i) :=
  Away.mk (grading B) (SpaceChart.MvPolynomial.X_mem_homogeneousSubmodule_one B i) 3
    (F : MvPolynomial (Fin 5) B) (by simpa using F.property)

private def coordinatesIso (B : Type) [CommRing B] (i : Fin 5) :=
  Proj.basicOpenIsoAway (grading B) (X i) (SpaceChart.MvPolynomial.X_mem_homogeneousSubmodule_one B i) one_pos

def cubicChartEquation (F : grading B 3) (i : Fin 5) : Γ(Proj (grading B), (cubicCoordinateOpen B i).1) :=
  (coordinatesIso B i).hom.hom (cubicChartFraction F i)

theorem cubicChartImmersion_kernel (F : grading B 3) (i : Fin 5) :
    (cubicChartImmersion F).ker.ideal (cubicCoordinateOpen B i) = Ideal.span {cubicChartEquation F i} := by
  rw [cubicChartImmersion,
    ClosedImmersion.HomogeneousIdeal.ker_ideal_proj_map_quotientGradingHom_basicOpen
      (hs := SpaceChart.MvPolynomial.X_mem_homogeneousSubmodule_one B i)]
  rw [ClosedImmersion.HomogeneousIdeal.ker_away_map_quotientGradingHom (hF := F.property)
    (hI := (rfl : (cubicIdeal F).toIdeal = Ideal.span {(F : MvPolynomial (Fin 5) B)}))
    (hs := SpaceChart.MvPolynomial.X_mem_homogeneousSubmodule_one B i), Ideal.map_span, Set.image_singleton]
  rfl

variable [IsDomain B]

theorem cubicChartFraction_ne_zero (F : grading B 3) (hF : (F : MvPolynomial (Fin 5) B) ≠ 0) (i : Fin 5) :
    cubicChartFraction F i ≠ 0 := by
  intro h
  have h' := congrArg (HomogeneousLocalization.val (𝒜 := grading B) (x := Submonoid.powers (X i))) h
  rw [cubicChartFraction, Away.val_mk, HomogeneousLocalization.val_zero, Localization.mk_eq_mk',
    IsLocalization.mk'_eq_zero_iff] at h'
  obtain ⟨a, ha⟩ := h'
  obtain ⟨n, hn⟩ := a.property
  exact (mul_ne_zero (hn ▸ pow_ne_zero n (MvPolynomial.X_ne_zero i)) hF) ha

theorem cubicChartEquation_regular (F : grading B 3) (hF : (F : MvPolynomial (Fin 5) B) ≠ 0) (i : Fin 5) :
    IsRegular (cubicChartEquation F i) := by
  let A := (coordinatesIso B i).commRingCatIsoToRingEquiv
  let E := A.symm.trans (SpaceChart.MvPolynomial.chartRingEquiv B i)
  let : IsDomain Γ(Proj (grading B), (cubicCoordinateOpen B i).1) := Function.Injective.isDomain E E.injective
  apply isRegular_iff_ne_zero.mpr
  intro h
  apply cubicChartFraction_ne_zero F hF i
  apply A.injective
  exact h.trans A.map_zero.symm

/-- Each homogeneous cubic with nonzero equation determines an actual
effective Cartier divisor on its affine-base projective chart. -/
theorem cubicChartImmersion_regularPrincipal (F : grading B 3) (hF : (F : MvPolynomial (Fin 5) B) ≠ 0) :
    Cartier.IdealBundle.Cycles.HasRegularPrincipalImageIdeals (cubicChartImmersion F) := by
  intro x
  have hCover := TopologicalSpace.IsOpenCover.mk
    (MvPolynomialClosure.MvPolynomial.iSup_coordinateOpen_eq_top (R := B) (σ := Fin 5))
  obtain ⟨i, hi⟩ := hCover.exists_mem x
  refine ⟨cubicCoordinateOpen B i, hi, cubicChartEquation F i, cubicChartEquation_regular F hF i, ?_⟩
  rw [← Scheme.Hom.ker_apply]
  exact cubicChartImmersion_kernel F i

def cubicChartForm (A : CubicCoefficients ℂ) (j : Bool) : grading chartBase 3 :=
  if j then infinityHomogeneousCubic A else finiteHomogeneousCubic A

theorem cubicChartForm_ne_zero (A : CubicCoefficients ℂ) (j : Bool) :
    (cubicChartForm A j : MvPolynomial (Fin 5) chartBase) ≠ 0 := by
  cases j
  · exact finiteHomogeneousCubic_ne_zero A
  · exact infinityHomogeneousCubic_ne_zero A

def cubicChartIdealBundle (A : CubicCoefficients ℂ) (j : Bool) :=
  Cartier.IdealBundle.Cycles.cartierIdealLineBundle (cubicChartImmersion (cubicChartForm A j))
    (cubicChartImmersion_regularPrincipal (cubicChartForm A j) (cubicChartForm_ne_zero A j))

#print axioms cubicChartImmersion_kernel
#print axioms cubicChartImmersion_regularPrincipal
#print axioms cubicChartIdealBundle

end

end MumfordUpstream.CubicAlgebraicDivisorCharts
