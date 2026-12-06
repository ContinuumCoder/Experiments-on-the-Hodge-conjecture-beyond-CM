import MumfordUpstream.CdmSmoothProjectiveHypersurface
import MumfordUpstream.CubicAmbientAlgebraicAtlas
import MumfordUpstream.CubicSingleChartJacobian
import MumfordUpstream.CanonicalHolomorphicOpenDirectImage
import MumfordUpstream.CubicMovingRegularSign
import MumfordUpstream.CubicWitnessUnframedHodgeEquations
import Mathlib.Algebra.MvPolynomial.Funext

/-! The geometric input to filtered comparison for the actual moving
cubic, with its two isolated sections and its original affine equations. -/

namespace MumfordUpstream.ProjectiveHypersurfaceFilteredPoles

open AlgebraicGeometry CategoryTheory Filter TopologicalSpace MvPolynomial Set HomogeneousLocalization
open Mumford.CubicPlaneConfiguration Mumford.CubicDivisorTransition
open Mumford.Cubic
open MumfordUpstream.CubicAmbientTopology MumfordUpstream.CubicAlgebraicAmbient
open MumfordUpstream.CubicProjectiveTopology MumfordUpstream.CubicAnalyticJets
open MumfordUpstream.CubicAlgebraicDivisorGlobal MumfordUpstream.CubicAlgebraicDivisorCharts
open MumfordUpstream.CubicRelativePurity MumfordUpstream.CubicProjectiveBaseTransition
open MumfordUpstream.CubicCompactPivotChart MumfordUpstream.CubicAlgebraicFormsModel
open MumfordUpstream.CubicAmbientScroll MumfordUpstream.CubicWitnessFiniteAffineAmbient
open MumfordUpstream.CubicAlgebraicDivisorOverlap
open MumfordUpstream.SaitoAlgebraicBettiLocalization
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open OAI.AlgebraicGeometry.Foundations.Scheme
open OAI.AlgebraicGeometry.SheafCohomology.Projective
open scoped ContDiff Topology

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000

private abbrev A (q : CubicPlaneParameter) := coefficients q.rows q.2

def movingCubicComplement (q : CubicPlaneParameter) : Opens ambientTop :=
  ⟨(cubicAnalyticLocus (A q))ᶜ,(isClosed_cubicAnalyticLocus (A q)).isOpen_compl⟩

def movingMarks (q : CubicPlaneParameter) : Set ambientTop :=
  range (movingSectionAmbientPoint q.rows q.2)

theorem movingMarks_finite (q : CubicPlaneParameter) : (movingMarks q).Finite :=
  Set.finite_range _

/-- The relative Betti pair is the complement of the actual algebraic
hypersurface in the common projective bundle. -/
def movingCubicAlgebraicPair (q : CubicPlaneParameter) :
    AlgebraicPair ambientTop (movingCubicComplement q : Set ambientTop) where
  ambient := compactAmbientSchemeOver
  support := cubicFamilyAlgebraicOver (A q)
  inclusion := cubicFamilyAlgebraicInclusion (A q)
  closed := inferInstance
  coordinates := compactAmbientPointHomeomorph
  complement := Set.ext fun x => not_congr (compactAmbientPointHomeomorph_mem_movingCubic (A q) x).symm

private theorem movingPivot_regular (q : CubicPlaneParameter) (b : Bool) (p : Fin 5) :
    IsRegular (pivotEquation (A q) b p) := by
  apply isRegular_iff_ne_zero.mpr
  intro h
  let F := cubicChartForm (A q) b
  let grading := homogeneousSubmodule (Fin 5) chartBase
  have hzero : cubicChartFraction F p = 0 := by
    apply (SpaceChart.MvPolynomial.chartRingEquiv chartBase p).injective
    rw [map_zero]
    change SpaceChart.MvPolynomial.dehomogenizeAt chartBase p (Away.mk _ _ 3 F _) = _
    rw [SpaceChart.MvPolynomial.dehomogenizeAt_mk]
    exact h
  have hz := congrArg (HomogeneousLocalization.val (𝒜 := grading) (x := Submonoid.powers (X p))) hzero
  rw [cubicChartFraction, Away.val_mk, HomogeneousLocalization.val_zero, Localization.mk_eq_mk',
    IsLocalization.mk'_eq_zero_iff] at hz
  obtain ⟨a,ha⟩ := hz
  obtain ⟨d,hd⟩ := a.property
  exact (mul_ne_zero (hd ▸ pow_ne_zero d (MvPolynomial.X_ne_zero p)) (cubicChartForm_ne_zero (A q) b)) ha

theorem movingCubicAlgebraicPair_smoothProjectiveHypersurface (q : CubicPlaneParameter)
    [IsReduced (cubicDivisorScheme (A q))] :
    SmoothProjectiveHypersurface (movingCubicAlgebraicPair q) := by
  let h : compactAmbientSchemeOver.hom = cubicAmbientToComplex := cubicAmbient_structure_eq.symm
  refine ⟨?_,?_,?_,?_⟩
  · change Smooth compactAmbientSchemeOver.hom
    rw [h]
    exact cubicAmbientToComplex_smooth
  · change Nonempty (SmoothProjective.ProjectivePresentation compactAmbientSchemeOver.left compactAmbientSchemeOver.hom)
    rw [h]
    exact cubicAmbient_projectivePresentation
  · change IsReduced (cubicDivisorScheme (A q))
    infer_instance
  · intro x
    obtain ⟨b,y,rfl⟩ := witnessAmbientBaseCover.exists_eq x
    have hCover := TopologicalSpace.IsOpenCover.mk
      (MvPolynomialClosure.MvPolynomial.iSup_coordinateOpen_eq_top (R := chartBase) (σ := Fin 5))
    obtain ⟨p,hp⟩ := hCover.exists_mem y
    have hRange : (ambientPivotChart b p).opensRange = chartImmersion b ''ᵁ
        MvPolynomialClosure.MvPolynomial.coordinateOpen (R := chartBase) p := by
      unfold ambientPivotChart
      rw [Scheme.Hom.opensRange_comp_of_isIso,Scheme.Hom.opensRange_comp,Proj.opensRange_awayι]
    have hy : chartImmersion b y ∈ (ambientPivotChart b p).opensRange := by
      rw [hRange]
      exact ⟨y,hp,rfl⟩
    exact ⟨CommRingCat.of (PivotRing p),pivotEquation (A q) b p,ambientPivotChart b p,
      divisorPivotChart (A q) b p,inferInstance,hy,movingPivot_regular q b p,
      divisorPivotChart_isPullback (A q) b p⟩

def movingCubicDivisorAtlas (q : CubicPlaneParameter) : DivisorAtlas ambientTop (movingCubicComplement q) where
  Index := AmbientChartIndex
  chart := ambientChartParametrization
  chartOpen := ambientChartParametrization_isOpenEmbedding
  chartHolomorphic := ambientChartParametrization_contMDiff
  equation := cubicAnalyticEquation (A q)
  equationHolomorphic := fun a => cubicAnalyticEquation_contDiff (A q) a ∞
  equationComplement := fun a x => (not_congr (cubicAnalyticLocus_chart (A q) a x)).symm
  covers x := by
    obtain ⟨a,ha⟩ := ambientAnalyticCharts_cover x
    rw [ambientAnalyticChart_source] at ha
    exact ⟨a,ha⟩

theorem movingCubic_chartEquations (q : CubicPlaneParameter) :
    AlgebraicDivisorChartEquations ambientTop (movingCubicComplement q) (movingCubicAlgebraicPair q)
      (movingCubicDivisorAtlas q) := by
  rintro ⟨b,p⟩
  let L := (modelToPatch p).trans (pivotCoordinatesEquiv p)
  let R := PivotRing p
  let j : affineSchemeOver ℂ R ⟶ compactAmbientSchemeOver := Over.homMk (ambientPivotChart b p) (by
    change ambientPivotChart b p ≫ compactAmbientSchemeOver.hom = _
    exact ambientPivotChart_over b p)
  let e := pivotFlatten p
  let f := pivotEquation (A q) b p
  refine ⟨PivotIndex p,inferInstance,R,inferInstance,inferInstance,L,e,f,1,j,divisorPivotChart (A q) b p,
    one_ne_zero,?_,divisorPivotChart_isPullback (A q) b p,?_⟩
  · change IsOpenImmersion (ambientPivotChart b p)
    infer_instance
  · intro x
    let y := modelToPatch p x
    let v := pivotCoordinates p y
    have hL : L x = v := pivotCoordinatesEquiv_apply p y
    have hEval : ((MvPolynomial.aeval (L x)).comp e.symm.toAlgHom).toRingHom = pivotEvaluation p v := by
      rw [hL]
      change (eval v).comp e.symm.toRingHom = pivotEvaluation p v
      have h := congrArg (fun r : MvPolynomial (PivotIndex p) ℂ →+* ℂ => r.comp e.symm.toRingHom)
        (eval_pivotFlatten p v)
      have he : e.toRingHom.comp e.symm.toRingHom = RingHom.id R := RingHom.ext e.apply_symm_apply
      rw [RingHom.comp_assoc,he,RingHom.comp_id] at h
      exact h.symm
    constructor
    · apply Over.OverMorphism.ext
      have hChart := congrArg (fun z => z.left) (ambientPivotAffineOver_point b p y)
      refine hChart.symm.trans ?_
      change Spec.map (CommRingCat.ofHom (eval (L x))) ≫
        (Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫ ambientPivotChart b p) = _
      rw [← Category.assoc, ← Spec.map_comp]
      rfl
    · change eval (Mumford.Cubic.dehomogenizedLift p y) (cubicAnalyticChartPolynomial (A q) b) =
        1 * ((MvPolynomial.aeval (L x)).comp e.symm.toAlgHom) f
      rw [one_mul,show ((MvPolynomial.aeval (L x)).comp e.symm.toAlgHom) f = pivotEvaluation p v f from
        DFunLike.congr_fun hEval f]
      have h := eval_pivotPolynomial (A q) b p y
      rw [← eval_pivotFlatten p v] at h
      change pivotEvaluation p v (e (e.symm f)) = _ at h
      rw [AlgEquiv.apply_symm_apply] at h
      exact h.symm

theorem movingCubic_pointHodgeIdealPattern (q : CertifiedCubicPlaneParameter)
    (I : LocalHodgeIdealReadout) (hNewton : NewtonHodgeIdealFormula I)
    (hCov : HodgeIdealCoordinateInvariance I) :
    PointHodgeIdealPattern I (movingCubicDivisorAtlas q.val) (movingMarks q.val) := by
  obtain ⟨h₀,h₁,hA,hdet,hOpen⟩ := q.property
  rintro _ ⟨j,rfl⟩
  let P := q.val.rows
  let s := q.val.2
  refine ⟨finiteEChart,witnessAffineToAmbientModel (actualFramedCenter P s j),
    witnessAffineToAmbientModel,1,unframedMovingChartGerm P s j,?_,one_ne_zero,?_,
    moving_original_hodge_ideals I hNewton hCov P s h₀ h₁ hA hdet hOpen j⟩
  · simp only [movingSectionAmbientPoint,movingSectionChart,add_zero]
    rfl
  · rw [unframedMovingChartGerm,polynomialGerm_germ]
    apply congrArg (fun f : AmbientModel → ℂ => (f : Filter.Germ (𝓝 (0 : AmbientModel)) ℂ))
    funext t
    change eval t (unframedMovingEquation P s j) =
      1 * cubicAnalyticEquation (coefficients P s) finiteEChart
        (witnessAffineToAmbientModel (actualFramedCenter P s j) + witnessAffineToAmbientModel t)
    rw [one_mul,← map_add]
    exact (cubicAnalyticEquation_on_movingSectionChart P s j t).symm

theorem movingMarks_on_divisor (q : CubicPlaneParameter)
    (hJ : cubicProjectiveJacobianLocus (A q) = movingMarks q) :
    movingMarks q ⊆ (movingCubicComplement q : Set ambientTop)ᶜ := by
  intro x hx
  change x ∈ (cubicAnalyticLocus (A q))ᶜᶜ
  rw [compl_compl]
  intro a ha
  exact ((mem_cubicProjectiveJacobianLocus (A q) x).mp (hJ.symm ▸ hx) a ha).1

theorem movingCubic_marked_chart_value_derivative (q : CubicPlaneParameter)
    (hJ : cubicProjectiveJacobianLocus (A q) = movingMarks q)
    (a : (movingCubicDivisorAtlas q).Index) (x : Model)
    (h : (movingCubicDivisorAtlas q).chart a x ∈ movingMarks q) :
    (movingCubicDivisorAtlas q).equation a x = 0 ∧
      fderiv ℝ ((movingCubicDivisorAtlas q).equation a) x = 0 := by
  change ambientChartParametrization a x ∈ movingMarks q at h
  have hx : ambientChartParametrization a x ∈ (ambientAnalyticChart a).source := by
    rw [ambientAnalyticChart_source]
    exact Set.mem_range_self x
  have hr := (mem_cubicProjectiveJacobianLocus (A q) _).mp (hJ.symm ▸ h) a hx
  rw [← ambientAnalyticChart_symm_apply, (ambientAnalyticChart a).right_inv
    (by rw [ambientAnalyticChart_target]; exact mem_univ x)] at hr
  change cubicAnalyticEquation (A q) a x = 0 ∧ _
  refine ⟨hr.1,?_⟩
  have hc := (cubicAnalyticEquation_fderiv_zero_iff (A q) a x hr.1).mpr hr.2
  have hD := (((cubicAnalyticEquation_contDiff (A q) a ∞).differentiable (by simp)) x).hasFDerivAt
  rw [hc] at hD
  exact (hD.restrictScalars ℝ).fderiv

/-- The complement of the actual moving equation is dense in every
affine chart, including the charts at infinity. -/
theorem movingCubic_chartComplement_dense (q : CubicPlaneParameter)
    (a : (movingCubicDivisorAtlas q).Index) :
    Dense (divisorChartComplement (movingCubicDivisorAtlas q) a : Set Model) := by
  let F := cubicAnalyticEquation (A q) a
  have hNZ : F ≠ 0 := by
    rcases a with ⟨b,p⟩
    intro h
    apply (isRegular_iff_ne_zero.mp (movingPivot_regular q b p))
    refine (pivotFlatten p).symm.injective (a₁ := pivotEquation (A q) b p) (a₂ := (0 : PivotRing p)) ?_
    rw [map_zero]
    apply MvPolynomial.funext
    intro v
    rw [map_zero]
    let y := (pivotCoordinatesEquiv p).symm v
    have hv : pivotCoordinates p y = v :=
      (pivotCoordinatesEquiv_apply p y).symm.trans ((pivotCoordinatesEquiv p).apply_symm_apply v)
    rw [← hv]
    change eval (pivotCoordinates p y) (pivotPolynomial (A q) b p) = 0
    rw [eval_pivotPolynomial]
    have he := congrFun h ((modelToPatch p).symm y)
    change eval (dehomogenizedLift p (modelToPatch p ((modelToPatch p).symm y)))
      (cubicAnalyticChartPolynomial (A q) b) = 0 at he
    rwa [ContinuousLinearEquiv.apply_symm_apply] at he
  apply dense_iff_inter_open.mpr
  rintro U hU ⟨x,hx⟩
  by_contra hNone
  have hU' : ∀ᶠ z in 𝓝 x, z ∈ U := hU.mem_nhds hx
  have hEq : F =ᶠ[𝓝 x] (fun _ => 0) := hU'.mono fun z hz => by
    by_contra hne
    exact hNone ⟨z,hz,hne⟩
  have ha : AnalyticOnNhd ℂ F univ := (cubicAnalyticEquation_contDiff (A q) a ω).analyticOnNhd
  exact hNZ (ha.eq_of_eventuallyEq analyticOnNhd_const hEq)

def movingCubic_smoothAwayFromMarks (q : CubicPlaneParameter)
    (hJ : cubicProjectiveJacobianLocus (A q) = movingMarks q) :
    SmoothAwayFromMarks (movingCubicAlgebraicPair q) (movingMarks q) where
  regular := movingCubicRegularOver q hJ
  inclusion := movingCubicRegularInclusion q hJ
  openImmersion := inferInstance
  smooth := inferInstance
  image := by
    let E := movingCubicRegularPointHomeomorph q hJ
    have happ (v : cubicFamilyOpen q) :
        schemeComplexPoints.map (movingCubicRegularInclusion q hJ ≫ cubicFamilyAlgebraicInclusion (A q))
          (E v) = compactAmbientPointHomeomorph v.val.val := by
      change E v ≫ (movingCubicRegularInclusion q hJ ≫ cubicFamilyAlgebraicInclusion (A q)) = _
      rw [← Category.assoc, movingCubicRegularPointHomeomorph_inclusion]
      exact movingCubicPointHomeomorph_inclusion (A q) v.val
    ext x
    change compactAmbientPointHomeomorph x ∈ Set.range (schemeComplexPoints.map
      (movingCubicRegularInclusion q hJ ≫ cubicFamilyAlgebraicInclusion (A q))) ↔
        x ∈ (cubicAnalyticLocus (A q))ᶜᶜ \ movingMarks q
    rw [compl_compl]
    constructor
    · rintro ⟨v,hv⟩
      obtain ⟨y,rfl⟩ := E.surjective v
      rw [happ] at hv
      have he := compactAmbientPointHomeomorph.injective hv
      rw [← he]
      exact ⟨y.val.property,y.property⟩
    · rintro ⟨hx,hm⟩
      let y : cubicFamilyOpen q := ⟨⟨x,hx⟩,hm⟩
      exact ⟨E y,happ y⟩

#print axioms movingCubicAlgebraicPair_smoothProjectiveHypersurface
#print axioms movingCubic_chartEquations
#print axioms movingCubic_pointHodgeIdealPattern
#print axioms movingCubic_marked_chart_value_derivative
#print axioms movingCubic_chartComplement_dense
#print axioms movingCubic_smoothAwayFromMarks

end
end MumfordUpstream.ProjectiveHypersurfaceFilteredPoles
