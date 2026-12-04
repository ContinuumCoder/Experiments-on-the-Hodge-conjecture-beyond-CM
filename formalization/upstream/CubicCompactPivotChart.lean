import MumfordUpstream.CubicAlgebraicBaseProjection

/-! The actual compact cubic on either base chart and any projective
fibre chart, as a principal quotient of the affine ambient chart. -/

namespace MumfordUpstream.CubicCompactPivotChart

open AlgebraicGeometry CategoryTheory HomogeneousLocalization MvPolynomial
open CubicAlgebraicAmbient CubicAlgebraicEquations CubicAlgebraicDivisorCharts
open CubicAlgebraicDivisorOverlap CubicAlgebraicDivisorGlobal CubicAlgebraicBaseProjection
open CubicProjectiveBaseTransition Mumford.CubicDivisorTransition
open OAI.PiExponent.ProjectiveLine (chartMap structureMap chartMap_structureMap)
open OAI.AlgebraicGeometry.SheafCohomology.Projective
open SpaceChart.MvPolynomial

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

abbrev PivotRing (p : Fin 5) := MvPolynomial {j : Fin 5 // j ≠ p} chartBase

def pivotEquation (A : CubicCoefficients ℂ) (b : Bool) (p : Fin 5) : PivotRing p :=
  dehomogenizeAux chartBase p (cubicChartForm A b : MvPolynomial (Fin 5) chartBase)

abbrev PivotDivisorRing (A : CubicCoefficients ℂ) (b : Bool) (p : Fin 5) :=
  PivotRing p ⧸ Ideal.span {pivotEquation A b p}

private abbrev grading := homogeneousSubmodule (Fin 5) chartBase
private abbrev I (A : CubicCoefficients ℂ) (b : Bool) := cubicIdeal (cubicChartForm A b)
private abbrev q (A : CubicCoefficients ℂ) (b : Bool) :=
  GradedQuotient.HomogeneousIdeal.quotientGradingHom (I A b)
private abbrev hs (p : Fin 5) := X_mem_homogeneousSubmodule_one chartBase p

private theorem pivotKernel (A : CubicCoefficients ℂ) (b : Bool) (p : Fin 5) :
    Ideal.map (chartRingEquiv chartBase p).toRingHom
      (RingHom.ker (Away.map (q A b) (X p))) = Ideal.span {pivotEquation A b p} := by
  rw [ClosedImmersion.HomogeneousIdeal.ker_away_map_quotientGradingHom
    (hF := (cubicChartForm A b).property) (hs := hs p)
    (hI := (rfl : (I A b).toIdeal = Ideal.span {(cubicChartForm A b :
      MvPolynomial (Fin 5) chartBase)})), Ideal.map_span, Set.image_singleton]
  congr 2
  change dehomogenizeAt chartBase p (Away.mk grading (hs p) 3 _ _) = _
  rw [dehomogenizeAt_mk]
  rfl

def pivotDivisorRingEquiv (A : CubicCoefficients ℂ) (b : Bool) (p : Fin 5) :
    PivotDivisorRing A b p ≃+*
      Away (GradedQuotient.HomogeneousIdeal.quotientGrading (I A b)) (q A b (X p)) :=
  ((Ideal.quotientEquiv (RingHom.ker (Away.map (q A b) (X p))) (Ideal.span {pivotEquation A b p})
    (chartRingEquiv chartBase p) (pivotKernel A b p).symm).symm).trans
      (RingHom.quotientKerEquivOfSurjective
        (ClosedImmersion.HomogeneousIdeal.away_map_quotientGradingHom_surjective (I A b) (hs p)))

private abbrev ambientProjPivot (p : Fin 5) := Proj.awayι grading (X p) (hs p) one_pos
private abbrev divisorProjPivot (A : CubicCoefficients ℂ) (b : Bool) (p : Fin 5) :=
  Proj.awayι (GradedQuotient.HomogeneousIdeal.quotientGrading (I A b)) (q A b (X p))
    (GradedQuotient.HomogeneousIdeal.mk_mem_quotientGrading (I A b) (hs p)) one_pos

def ambientPivotChart (b : Bool) (p : Fin 5) : Spec (.of (PivotRing p)) ⟶ cubicAmbientScheme :=
  Spec.map (chartRingEquiv chartBase p).toCommRingCatIso.hom ≫ ambientProjPivot p ≫ chartImmersion b

def divisorPivotChart (A : CubicCoefficients ℂ) (b : Bool) (p : Fin 5) :
    Spec (.of (PivotDivisorRing A b p)) ⟶ cubicDivisorScheme A :=
  Spec.map (pivotDivisorRingEquiv A b p).toCommRingCatIso.inv ≫
    divisorProjPivot A b p ≫ divisorChartImmersion A b

instance (b : Bool) (p : Fin 5) : IsOpenImmersion (ambientPivotChart b p) := by
  unfold ambientPivotChart
  infer_instance

instance (A : CubicCoefficients ℂ) (b : Bool) (p : Fin 5) :
    IsOpenImmersion (divisorPivotChart A b p) := by
  unfold divisorPivotChart
  infer_instance

theorem degreeZero_toAway_const (p : Fin 5) (a : chartBase) :
    fromZeroRingHom grading (Submonoid.powers (X p)) (algebraMap chartBase (grading 0) a) =
      awayConst chartBase p a := by
  apply val_injective
  rw [val_awayConst]
  rfl

theorem ambientPivotChart_over (b : Bool) (p : Fin 5) :
    ambientPivotChart b p ≫ (cubicAmbientProjection ≫ structureMap ℂ) =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (PivotRing p))) := by
  let e := (chartRingEquiv chartBase p).toCommRingCatIso
  let j := ambientProjPivot p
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
  change chartRingEquiv chartBase p
    (fromZeroRingHom grading (Submonoid.powers (X p)) (algebraMap chartBase (grading 0) (Polynomial.C a))) = _
  rw [degreeZero_toAway_const]
  change dehomogenizeAt chartBase p (Away.mk _ _ 0 (C (Polynomial.C a)) _) = _
  rw [dehomogenizeAt_mk, dehomogenizeAux_C]
  rfl

/-- The divisor chart is the actual principal closed immersion in the
chosen affine ambient chart. -/
theorem divisorPivotChart_toAmbient (A : CubicCoefficients ℂ) (b : Bool) (p : Fin 5) :
    divisorPivotChart A b p ≫ cubicDivisorToAmbient A =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {pivotEquation A b p}))) ≫
        ambientPivotChart b p := by
  let e : CommRingCat.of (PivotDivisorRing A b p) ≅ CommRingCat.of
      (Away (GradedQuotient.HomogeneousIdeal.quotientGrading (I A b)) (q A b (X p))) :=
    (pivotDivisorRingEquiv A b p).toCommRingCatIso
  let a := Spec.map (CommRingCat.ofHom (Away.map (q A b) (X p)))
  let v := (chartRingEquiv chartBase p).toCommRingCatIso.hom
  let w : CommRingCat.of (PivotRing p) ⟶ CommRingCat.of (PivotDivisorRing A b p) :=
    CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {pivotEquation A b p}))
  have h : divisorProjPivot A b p ≫ chartDivisorInclusion A b = a ≫ ambientProjPivot p :=
    Proj.awayι_comp_map (q A b)
      (GradedQuotient.HomogeneousIdeal.quotientGradingHom_irrelevant_le (I A b)) one_pos (X p) (hs p)
  have hRing : CommRingCat.ofHom (Away.map (q A b) (X p)) ≫ e.inv = v ≫ w := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    change (pivotDivisorRingEquiv A b p).symm (Away.map (q A b) (X p) x) =
      Ideal.Quotient.mk _ (chartRingEquiv chartBase p x)
    apply (pivotDivisorRingEquiv A b p).injective
    simp only [RingEquiv.apply_symm_apply, pivotDivisorRingEquiv, RingEquiv.trans_apply,
      Ideal.quotientEquiv_symm_mk, RingHom.quotientKerEquivOfSurjective_apply_mk,
      RingEquiv.symm_apply_apply]
  calc
    _ = Spec.map e.inv ≫ (divisorProjPivot A b p ≫ chartDivisorInclusion A b) ≫ chartImmersion b := by
      change (Spec.map e.inv ≫ divisorProjPivot A b p ≫ divisorChartImmersion A b) ≫ _ = _
      simp only [Category.assoc, divisorChart_comm]
    _ = (Spec.map e.inv ≫ a) ≫ ambientProjPivot p ≫ chartImmersion b := by
      rw [h]
      simp only [Category.assoc]
    _ = (Spec.map w ≫ Spec.map v) ≫ ambientProjPivot p ≫ chartImmersion b := by
      unfold a
      rw [← Spec.map_comp, hRing, Spec.map_comp]
    _ = _ := Category.assoc _ _ _

theorem divisorPivotChart_isPullback (A : CubicCoefficients ℂ) (b : Bool) (p : Fin 5) :
    IsPullback (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {pivotEquation A b p}))))
      (divisorPivotChart A b p) (ambientPivotChart b p) (cubicDivisorToAmbient A) := by
  let d := GradedQuotient.HomogeneousIdeal.quotientGrading (I A b)
  have hQ : (chartDivisorInclusion A b) ⁻¹ᵁ Proj.basicOpen grading (X p) =
      Proj.basicOpen d (q A b (X p)) :=
    Proj.map_preimage_basicOpen (q A b)
      (GradedQuotient.HomogeneousIdeal.quotientGradingHom_irrelevant_le (I A b)) (X p)
  have hA : (ambientPivotChart b p).opensRange = chartImmersion b ''ᵁ Proj.basicOpen grading (X p) := by
    unfold ambientPivotChart
    rw [Scheme.Hom.opensRange_comp_of_isIso, Scheme.Hom.opensRange_comp, Proj.opensRange_awayι]
  have hD : (divisorPivotChart A b p).opensRange =
      divisorChartImmersion A b ''ᵁ Proj.basicOpen d (q A b (X p)) := by
    unfold divisorPivotChart
    rw [Scheme.Hom.opensRange_comp_of_isIso, Scheme.Hom.opensRange_comp, Proj.opensRange_awayι]
  have hPull := IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback
    (divisorChart_isPullback A b).flip (Proj.basicOpen grading (X p))
  rw [hQ] at hPull
  apply IsOpenImmersion.isPullback _ _ _ _ (divisorPivotChart_toAmbient A b p)
  rw [hA, hD, hPull]

theorem divisorPivotChart_over (A : CubicCoefficients ℂ) (b : Bool) (p : Fin 5) :
    divisorPivotChart A b p ≫ (cubicDivisorProjection A ≫ structureMap ℂ) =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (PivotDivisorRing A b p))) := by
  change divisorPivotChart A b p ≫ ((cubicDivisorToAmbient A ≫ cubicAmbientProjection) ≫ _) = _
  rw [Category.assoc, ← Category.assoc (divisorPivotChart A b p),
    divisorPivotChart_toAmbient, Category.assoc, ambientPivotChart_over, ← Spec.map_comp]
  rfl

/-- The pivot chart into the divisor over its own affine base chart. -/
def divisorPivotBaseChart (A : CubicCoefficients ℂ) (b : Bool) (p : Fin 5) :
    Spec (.of (PivotDivisorRing A b p)) ⟶ chartDivisorScheme A b :=
  Spec.map (pivotDivisorRingEquiv A b p).toCommRingCatIso.inv ≫ divisorProjPivot A b p

/-- The projection to the affine base is induced by the coefficient map. -/
theorem divisorPivotBaseChart_over (A : CubicCoefficients ℂ) (b : Bool) (p : Fin 5) :
    divisorPivotBaseChart A b p ≫ chartDivisorInclusion A b ≫ projectiveStructure chartBase =
      Spec.map (CommRingCat.ofHom ((Ideal.Quotient.mk (Ideal.span {pivotEquation A b p})).comp
        (C (σ := {j : Fin 5 // j ≠ p})))) := by
  let e : CommRingCat.of (PivotDivisorRing A b p) ≅ CommRingCat.of
      (Away (GradedQuotient.HomogeneousIdeal.quotientGrading (I A b)) (q A b (X p))) :=
    (pivotDivisorRingEquiv A b p).toCommRingCatIso
  let a := Spec.map (CommRingCat.ofHom (Away.map (q A b) (X p)))
  let v := (chartRingEquiv chartBase p).toCommRingCatIso.hom
  let w : CommRingCat.of (PivotRing p) ⟶ CommRingCat.of (PivotDivisorRing A b p) :=
    CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {pivotEquation A b p}))
  have h : divisorProjPivot A b p ≫ chartDivisorInclusion A b = a ≫ ambientProjPivot p :=
    Proj.awayι_comp_map (q A b)
      (GradedQuotient.HomogeneousIdeal.quotientGradingHom_irrelevant_le (I A b)) one_pos (X p) (hs p)
  have hRing : CommRingCat.ofHom (Away.map (q A b) (X p)) ≫ e.inv = v ≫ w := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    change (pivotDivisorRingEquiv A b p).symm (Away.map (q A b) (X p) x) =
      Ideal.Quotient.mk _ (chartRingEquiv chartBase p x)
    apply (pivotDivisorRingEquiv A b p).injective
    simp only [RingEquiv.apply_symm_apply, pivotDivisorRingEquiv, RingEquiv.trans_apply,
      Ideal.quotientEquiv_symm_mk, RingHom.quotientKerEquivOfSurjective_apply_mk,
      RingEquiv.symm_apply_apply]
  have hBase : Spec.map v ≫ ambientProjPivot p ≫ projectiveStructure chartBase =
      Spec.map (CommRingCat.ofHom (C (σ := {j : Fin 5 // j ≠ p}))) := by
    unfold projectiveStructure MvPolynomialClosure.MvPolynomial.homogeneousProjπ
    simp only [← Category.assoc]
    rw [Category.assoc (Spec.map v) (ambientProjPivot p), Proj.awayι_toSpecZero]
    simp only [← Category.assoc, ← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro k
    change chartRingEquiv chartBase p
      (fromZeroRingHom grading (Submonoid.powers (X p)) (algebraMap chartBase (grading 0) k)) = _
    rw [degreeZero_toAway_const]
    change dehomogenizeAt chartBase p (Away.mk _ _ 0 (C k) _) = _
    rw [dehomogenizeAt_mk, dehomogenizeAux_C]
    rfl
  calc
    _ = Spec.map e.inv ≫ (divisorProjPivot A b p ≫ chartDivisorInclusion A b) ≫ projectiveStructure chartBase := by
      unfold divisorPivotBaseChart
      simp only [Category.assoc, e]
    _ = (Spec.map e.inv ≫ a) ≫ ambientProjPivot p ≫ projectiveStructure chartBase := by
      rw [h]
      simp only [Category.assoc]
    _ = Spec.map w ≫ (Spec.map v ≫ ambientProjPivot p ≫ projectiveStructure chartBase) := by
      unfold a
      rw [← Spec.map_comp, hRing, Spec.map_comp, Category.assoc]
    _ = _ := by rw [hBase, ← Spec.map_comp] <;> rfl

#print axioms ambientPivotChart_over
#print axioms divisorPivotChart_isPullback
#print axioms divisorPivotChart_over

end
end MumfordUpstream.CubicCompactPivotChart
