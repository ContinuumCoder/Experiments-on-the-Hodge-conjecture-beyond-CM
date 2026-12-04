import MumfordUpstream.CubicAlgebraicBaseProjection

/-! The affine coordinate ring of the actual compact cubic at the
intersection of the infinity base chart and the fiber chart (e_\infty=1). -/

namespace MumfordUpstream.CubicCompactAffineChart

open AlgebraicGeometry CategoryTheory HomogeneousLocalization MvPolynomial
open CubicAlgebraicAmbient CubicAlgebraicEquations CubicAlgebraicDivisorCharts
open CubicAlgebraicDivisorOverlap CubicAlgebraicDivisorGlobal
open CubicProjectiveBaseTransition
open CubicAlgebraicBaseProjection
open OAI.PiExponent.ProjectiveLine (chartMap structureMap chartMap_structureMap)
open Mumford.CubicDivisorTransition
open OAI.AlgebraicGeometry.SheafCohomology.Projective
open SpaceChart.MvPolynomial

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra

set_option maxHeartbeats 425000
set_option backward.isDefEq.respectTransparency false

abbrev FibreIndex := {j : Fin 5 // j ≠ 0}

abbrev FibreChartPolynomial := MvPolynomial FibreIndex chartBase

def compactAffineEquationAt (A : CubicCoefficients ℂ) (b : Bool) : FibreChartPolynomial :=
  dehomogenizeAux chartBase (0 : Fin 5) (cubicChartForm A b : MvPolynomial (Fin 5) chartBase)

abbrev compactAffineEquation (A : CubicCoefficients ℂ) := compactAffineEquationAt A true

abbrev CompactAffineRingAt (A : CubicCoefficients ℂ) (b : Bool) :=
  FibreChartPolynomial ⧸ Ideal.span {compactAffineEquationAt A b}

abbrev CompactAffineRing (A : CubicCoefficients ℂ) := CompactAffineRingAt A true

private abbrev grading := homogeneousSubmodule (Fin 5) chartBase
private abbrev IAt (A : CubicCoefficients ℂ) (b : Bool) := cubicIdeal (cubicChartForm A b)
private abbrev qAt (A : CubicCoefficients ℂ) (b : Bool) :=
  GradedQuotient.HomogeneousIdeal.quotientGradingHom (IAt A b)
private abbrev s : MvPolynomial (Fin 5) chartBase := X 0
private abbrev hs : s ∈ grading 1 := X_mem_homogeneousSubmodule_one chartBase 0

private theorem dehomogenizeCubicKernel (A : CubicCoefficients ℂ) (b : Bool) :
    Ideal.map (chartRingEquiv chartBase (0 : Fin 5)).toRingHom
        (RingHom.ker (Away.map (qAt A b) s)) = Ideal.span {compactAffineEquationAt A b} := by
  rw [ClosedImmersion.HomogeneousIdeal.ker_away_map_quotientGradingHom
    (hF := (cubicChartForm A b).property) (hs := hs)
    (hI := (rfl : (IAt A b).toIdeal = Ideal.span {(cubicChartForm A b :
      MvPolynomial (Fin 5) chartBase)})), Ideal.map_span, Set.image_singleton]
  congr 2
  change dehomogenizeAt chartBase 0 (Away.mk grading hs 3 _ _) = _
  rw [dehomogenizeAt_mk]
  rfl

/-- Dehomogenization identifies the affine relation ring with the degree-zero
localization of the homogeneous quotient. -/
def compactAffineRingEquivAt (A : CubicCoefficients ℂ) (b : Bool) :
    CompactAffineRingAt A b ≃+* Away (GradedQuotient.HomogeneousIdeal.quotientGrading (IAt A b)) (qAt A b s) :=
  ((Ideal.quotientEquiv (RingHom.ker (Away.map (qAt A b) s)) (Ideal.span {compactAffineEquationAt A b})
      (chartRingEquiv chartBase (0 : Fin 5)) (dehomogenizeCubicKernel A b).symm).symm).trans
    (RingHom.quotientKerEquivOfSurjective
      (ClosedImmersion.HomogeneousIdeal.away_map_quotientGradingHom_surjective (IAt A b) hs))

abbrev compactAffineRingEquiv (A : CubicCoefficients ℂ) := compactAffineRingEquivAt A true

theorem compactAffineRingEquivAt_coefficient (A : CubicCoefficients ℂ) (b : Bool) (a : chartBase) :
    compactAffineRingEquivAt A b (algebraMap chartBase (CompactAffineRingAt A b) a) =
      Away.map (qAt A b) s (awayConst chartBase (0 : Fin 5) a) := by
  have h : (chartRingEquiv chartBase (0 : Fin 5)).symm (C a) = awayConst chartBase (0 : Fin 5) a := by
    apply (chartRingEquiv chartBase (0 : Fin 5)).injective
    rw [RingEquiv.apply_symm_apply]
    change C a = dehomogenizeAt chartBase 0 (Away.mk _ _ 0 (C a) _)
    rw [dehomogenizeAt_mk, dehomogenizeAux_C]
  change compactAffineRingEquivAt A b (Ideal.Quotient.mk _ (C a)) = _
  rw [← h]
  rfl

abbrev compactAffineRingEquiv_coefficient (A : CubicCoefficients ℂ) :=
  compactAffineRingEquivAt_coefficient A true

/-- The fiber chart at the nonzero coordinate (e) in either base chart
embeds in the actual glued compact divisor. -/
def compactCubicAffineOpenAt (A : CubicCoefficients ℂ) (b : Bool) :
    Spec (.of (CompactAffineRingAt A b)) ⟶ cubicDivisorScheme A :=
  Spec.map (compactAffineRingEquivAt A b).toCommRingCatIso.inv ≫
    Proj.awayι (GradedQuotient.HomogeneousIdeal.quotientGrading (IAt A b)) (qAt A b s)
      (GradedQuotient.HomogeneousIdeal.mk_mem_quotientGrading (IAt A b) hs) one_pos ≫
    divisorChartImmersion A b

instance compactCubicAffineOpenAt_isOpenImmersion (A : CubicCoefficients ℂ) (b : Bool) :
    IsOpenImmersion (compactCubicAffineOpenAt A b) := by
  unfold compactCubicAffineOpenAt
  infer_instance

abbrev compactCubicAffineOpen (A : CubicCoefficients ℂ) := compactCubicAffineOpenAt A true

theorem compactCubicAffineOpen_isOpenImmersion (A : CubicCoefficients ℂ) :
    IsOpenImmersion (compactCubicAffineOpen A) := compactCubicAffineOpenAt_isOpenImmersion A true

private theorem degreeZero_toAway_const (a : chartBase) :
    fromZeroRingHom grading (Submonoid.powers s) (algebraMap chartBase (grading 0) a) =
      awayConst chartBase (0 : Fin 5) a := by
  apply val_injective
  rw [val_awayConst]
  rfl

theorem compactCubicAffineOpenAt_over_chartBase (A : CubicCoefficients ℂ) (b : Bool) :
    Spec.map (compactAffineRingEquivAt A b).toCommRingCatIso.inv ≫
      Proj.awayι (GradedQuotient.HomogeneousIdeal.quotientGrading (IAt A b)) (qAt A b s)
        (GradedQuotient.HomogeneousIdeal.mk_mem_quotientGrading (IAt A b) hs) one_pos ≫
      chartDivisorInclusion A b ≫ projectiveStructure chartBase =
      Spec.map (show CommRingCat.of chartBase ⟶ CommRingCat.of (CompactAffineRingAt A b) from
        CommRingCat.ofHom (algebraMap chartBase (CompactAffineRingAt A b))) := by
  let d := GradedQuotient.HomogeneousIdeal.quotientGrading (IAt A b)
  let qA := qAt A b
  let e : CommRingCat.of (CompactAffineRingAt A b) ≅ CommRingCat.of (Away d (qA s)) :=
    (compactAffineRingEquivAt A b).toCommRingCatIso
  let iA := Proj.awayι d (qA s) (GradedQuotient.HomogeneousIdeal.mk_mem_quotientGrading (IAt A b) hs) one_pos
  let j := Proj.awayι grading s hs one_pos
  let a : Spec (.of (Away d (qA s))) ⟶ Spec (.of (Away grading s)) :=
    Spec.map (CommRingCat.ofHom (Away.map qA s))
  have h : iA ≫ chartDivisorInclusion A b = a ≫ j :=
    Proj.awayι_comp_map qA (GradedQuotient.HomogeneousIdeal.quotientGradingHom_irrelevant_le (IAt A b)) one_pos s hs
  change Spec.map e.inv ≫ iA ≫ chartDivisorInclusion A b ≫ projectiveStructure chartBase = _
  rw [← Category.assoc iA, h]
  unfold projectiveStructure MvPolynomialClosure.MvPolynomial.homogeneousProjπ
  change Spec.map e.inv ≫ (a ≫ j) ≫ Proj.toSpecZero grading ≫
    Spec.map (CommRingCat.ofHom (algebraMap chartBase (grading 0))) = _
  rw [Category.assoc a, Proj.awayι_toSpecZero_assoc]
  unfold a
  rw [← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro t
  apply (compactAffineRingEquivAt A b).injective
  change compactAffineRingEquivAt A b ((compactAffineRingEquivAt A b).symm
    (Away.map qA s (fromZeroRingHom grading (Submonoid.powers s) (algebraMap chartBase (grading 0) t)))) = _
  rw [RingEquiv.apply_symm_apply, degreeZero_toAway_const]
  exact (compactAffineRingEquivAt_coefficient A b t).symm

abbrev compactCubicAffineOpen_over_chartBase (A : CubicCoefficients ℂ) :=
  compactCubicAffineOpenAt_over_chartBase A true

/-- The affine chart map is a morphism over the complex base. -/
theorem compactCubicAffineOpenAt_over (A : CubicCoefficients ℂ) (b : Bool) :
    compactCubicAffineOpenAt A b ≫ (cubicDivisorProjection A ≫ structureMap ℂ) =
      Spec.map (show CommRingCat.of ℂ ⟶ CommRingCat.of (CompactAffineRingAt A b) from
        CommRingCat.ofHom (algebraMap ℂ (CompactAffineRingAt A b))) := by
  let e : CommRingCat.of (CompactAffineRingAt A b) ≅
      CommRingCat.of (Away (GradedQuotient.HomogeneousIdeal.quotientGrading (IAt A b)) (qAt A b s)) :=
    (compactAffineRingEquivAt A b).toCommRingCatIso
  let i := Proj.awayι (GradedQuotient.HomogeneousIdeal.quotientGrading (IAt A b)) (qAt A b s)
    (GradedQuotient.HomogeneousIdeal.mk_mem_quotientGrading (IAt A b) hs) one_pos
  change (Spec.map e.inv ≫ i ≫ divisorChartImmersion A b) ≫ _ = _
  simp only [Category.assoc, cubicDivisorProjection_chart_assoc, baseCoordinateChart]
  change Spec.map e.inv ≫ i ≫ chartDivisorInclusion A b ≫ projectiveStructure chartBase ≫
    chartMap ℂ (!b) ≫ structureMap ℂ = _
  rw [chartMap_structureMap]
  simp only [← Category.assoc]
  have h := compactCubicAffineOpenAt_over_chartBase A b
  simp only [← Category.assoc] at h
  change ((Spec.map e.inv ≫ i) ≫ chartDivisorInclusion A b) ≫ projectiveStructure chartBase = _ at h
  rw [h, ← Spec.map_comp]
  rfl

abbrev compactCubicAffineOpen_over (A : CubicCoefficients ℂ) := compactCubicAffineOpenAt_over A true

/-- The affine chart in the ambient bundle containing the corresponding
affine divisor chart. -/
def compactCubicAmbientOpenAt (b : Bool) :
    Spec (.of FibreChartPolynomial) ⟶ cubicAmbientScheme :=
  Spec.map (chartRingEquiv chartBase (0 : Fin 5)).toCommRingCatIso.hom ≫
    Proj.awayι grading s hs one_pos ≫ chartImmersion b

theorem compactCubicAmbientOpenAt_isOpenImmersion (b : Bool) :
    IsOpenImmersion (compactCubicAmbientOpenAt b) := by
  unfold compactCubicAmbientOpenAt
  infer_instance

theorem compactCubicAmbientOpenAt_over (b : Bool) :
    compactCubicAmbientOpenAt b ≫ (cubicAmbientProjection ≫ structureMap ℂ) =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ FibreChartPolynomial)) := by
  let e := (chartRingEquiv chartBase (0 : Fin 5)).toCommRingCatIso
  let j := Proj.awayι grading s hs one_pos
  change (Spec.map e.hom ≫ j ≫ chartImmersion b) ≫ _ = _
  simp only [Category.assoc, cubicAmbientProjection_chart_assoc, baseCoordinateChart, chartMap_structureMap]
  unfold projectiveStructure MvPolynomialClosure.MvPolynomial.homogeneousProjπ
  simp only [← Category.assoc]
  rw [Category.assoc (Spec.map e.hom) j, Proj.awayι_toSpecZero]
  simp only [← Category.assoc, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  change chartRingEquiv chartBase (0 : Fin 5)
      (fromZeroRingHom grading (Submonoid.powers s) (algebraMap chartBase (grading 0) (Polynomial.C a))) = _
  rw [degreeZero_toAway_const]
  change dehomogenizeAt chartBase 0 (Away.mk _ _ 0 (C (Polynomial.C a)) _) = _
  rw [dehomogenizeAt_mk, dehomogenizeAux_C]
  rfl

/-- The affine divisor inclusion is the quotient by its dehomogenized
cubic polynomial within this exact ambient chart. -/
theorem compactCubicAffineOpenAt_toAmbient (A : CubicCoefficients ℂ) (b : Bool) :
    compactCubicAffineOpenAt A b ≫ cubicDivisorToAmbient A =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {compactAffineEquationAt A b}))) ≫
        compactCubicAmbientOpenAt b := by
  let d := GradedQuotient.HomogeneousIdeal.quotientGrading (IAt A b)
  let qA := qAt A b
  let e : CommRingCat.of (CompactAffineRingAt A b) ≅ CommRingCat.of (Away d (qA s)) :=
    (compactAffineRingEquivAt A b).toCommRingCatIso
  let iA := Proj.awayι d (qA s) (GradedQuotient.HomogeneousIdeal.mk_mem_quotientGrading (IAt A b) hs) one_pos
  let j := Proj.awayι grading s hs one_pos
  let a : Spec (.of (Away d (qA s))) ⟶ Spec (.of (Away grading s)) :=
    Spec.map (CommRingCat.ofHom (Away.map qA s))
  let v := (chartRingEquiv chartBase (0 : Fin 5)).toCommRingCatIso.hom
  let w : CommRingCat.of FibreChartPolynomial ⟶ CommRingCat.of (CompactAffineRingAt A b) :=
    CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {compactAffineEquationAt A b}))
  have h : iA ≫ chartDivisorInclusion A b = a ≫ j :=
    Proj.awayι_comp_map qA (GradedQuotient.HomogeneousIdeal.quotientGradingHom_irrelevant_le (IAt A b)) one_pos s hs
  have hRing : CommRingCat.ofHom (Away.map qA s) ≫ e.inv = v ≫ w := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    change (compactAffineRingEquivAt A b).symm (Away.map qA s x) =
      Ideal.Quotient.mk _ (chartRingEquiv chartBase (0 : Fin 5) x)
    apply (compactAffineRingEquivAt A b).injective
    simp only [RingEquiv.apply_symm_apply, compactAffineRingEquivAt, RingEquiv.trans_apply,
      Ideal.quotientEquiv_symm_mk, RingHom.quotientKerEquivOfSurjective_apply_mk,
      RingEquiv.symm_apply_apply] <;> rfl
  calc
    _ = Spec.map e.inv ≫ (iA ≫ chartDivisorInclusion A b) ≫ chartImmersion b := by
      change (Spec.map e.inv ≫ iA ≫ divisorChartImmersion A b) ≫ _ = _
      simp only [Category.assoc, divisorChart_comm]
    _ = (Spec.map e.inv ≫ a) ≫ j ≫ chartImmersion b := by rw [h]; simp only [Category.assoc]
    _ = (Spec.map w ≫ Spec.map v) ≫ j ≫ chartImmersion b := by
      unfold a
      rw [← Spec.map_comp, hRing, Spec.map_comp]
    _ = _ := Category.assoc _ _ _

/-- The affine quotient chart is the full scheme-theoretic inverse image
of the ambient affine chart in the compact divisor. -/
theorem compactCubicAffineOpenAt_ambient_isPullback (A : CubicCoefficients ℂ) (b : Bool) :
    IsPullback (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {compactAffineEquationAt A b}))))
      (compactCubicAffineOpenAt A b) (compactCubicAmbientOpenAt b) (cubicDivisorToAmbient A) := by
  let d := GradedQuotient.HomogeneousIdeal.quotientGrading (IAt A b)
  let qA := qAt A b
  let j := Proj.awayι grading s hs one_pos
  let : IsOpenImmersion (compactCubicAmbientOpenAt b) := compactCubicAmbientOpenAt_isOpenImmersion b
  have hQ : (chartDivisorInclusion A b) ⁻¹ᵁ Proj.basicOpen grading s = Proj.basicOpen d (qA s) :=
    Proj.map_preimage_basicOpen qA
      (GradedQuotient.HomogeneousIdeal.quotientGradingHom_irrelevant_le (IAt A b)) s
  have hA : (compactCubicAmbientOpenAt b).opensRange =
      chartImmersion b ''ᵁ Proj.basicOpen grading s := by
    change (Spec.map (chartRingEquiv chartBase (0 : Fin 5)).toCommRingCatIso.hom ≫
      j ≫ chartImmersion b).opensRange = _
    rw [Scheme.Hom.opensRange_comp_of_isIso, Scheme.Hom.opensRange_comp]
    unfold j
    rw [Proj.opensRange_awayι]
  have hD : (compactCubicAffineOpenAt A b).opensRange =
      divisorChartImmersion A b ''ᵁ Proj.basicOpen d (qA s) := by
    unfold compactCubicAffineOpenAt
    rw [Scheme.Hom.opensRange_comp_of_isIso, Scheme.Hom.opensRange_comp, Proj.opensRange_awayι]
  have hPull := IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback
    (divisorChart_isPullback A b).flip (Proj.basicOpen grading s)
  rw [hQ] at hPull
  apply IsOpenImmersion.isPullback _ _ _ _ (compactCubicAffineOpenAt_toAmbient A b)
  rw [hA, hD, hPull]

#print axioms compactAffineRingEquiv
#print axioms compactCubicAffineOpen_isOpenImmersion
#print axioms compactCubicAffineOpen_over_chartBase
#print axioms compactCubicAffineOpen_over
#print axioms compactCubicAmbientOpenAt_over
#print axioms compactCubicAffineOpenAt_toAmbient
#print axioms compactCubicAffineOpenAt_ambient_isPullback

end

end MumfordUpstream.CubicCompactAffineChart
