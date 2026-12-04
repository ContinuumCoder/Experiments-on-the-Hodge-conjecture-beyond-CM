import MumfordUpstream.CanonicalHolomorphicOpenDirectImage
import MumfordUpstream.CubicAmbientAlgebraicAtlas
import MumfordUpstream.CubicWitnessUnframedHodgeEquations
import MumfordUpstream.CubicWitnessUniformCdm

/-! The compact witness satisfies the local pole conditions of the
uniform point-ideal de Rham comparison. Its chosen cochain
presentation and ordinary Betti map are the native ones. -/

namespace MumfordUpstream.ProjectiveHypersurfaceFilteredPoles

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial TopologicalSpace
open Mumford.CubicPlaneConfiguration
open Mumford.Cubic
open MumfordUpstream.CubicAmbientTopology MumfordUpstream.CubicProjectiveTopology
open MumfordUpstream.CubicAlgebraicAmbient MumfordUpstream.CubicAlgebraicDivisorGlobal
open MumfordUpstream.CubicCompactPivotChart
open MumfordUpstream.CubicAlgebraicAnalyticEquations (witnessCoefficients)
open MumfordUpstream.CubicAnalyticJets MumfordUpstream.CubicWitnessFiniteAffineAmbient
open MumfordUpstream.CubicRegularAmbient
open MumfordUpstream.CubicRelativePurity
open MumfordUpstream.CubicAmbientSeparation
open MumfordUpstream.FilteredHolomorphicBettiRealization
open MumfordUpstream.GaussianCompactCubicChart
open MumfordUpstream.IsolatedHypersurfaceBettiSupport
open MumfordUpstream.SaitoAlgebraicBettiLocalization MumfordUpstream.MarkedWhitneyHypersurfaceFamily
open MumfordUpstream.SaitoProjectiveAnalyticIHVariation
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveCoordinatesIn.Algebraic.ProjectiveCoordinates
open OAI.LinearAlgebra.Foundations.HodgeStructureOf.HodgeStructure
open scoped ContDiff Manifold Topology

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000

private abbrev witnessMarks : Set ambientTop := witnessInclusion '' compactWitnessPoints
private abbrev Compl := (Opens.toTopCat ambientTop).obj ambientComplement
local instance witnessPointIdealComplementCharts : ChartedSpace Model Compl :=
  inferInstanceAs (ChartedSpace AmbientModel (↥ambientComplement))
local instance witnessPointIdealComplementManifold : IsManifold 𝓘(ℂ, Model) ∞ Compl :=
  inferInstanceAs (IsManifold 𝓘(ℂ, AmbientModel) ∞ (↥ambientComplement))
local instance witnessPointIdealMetrizable : MetrizableSpace Compl := by
  let : MetrizableSpace CompactAmbient := compactAmbient_metrizableSpace
  change MetrizableSpace (↥ambientComplement)
  infer_instance

private theorem marksFinite : witnessMarks.Finite :=
  ((Set.finite_singleton compactWitnessPoint1).insert compactWitnessPoint0).image witnessInclusion

private theorem marksOnDivisor : witnessMarks ⊆ (ambientComplement : Set ambientTop)ᶜ := by
  rintro _ ⟨x, _, rfl⟩ h
  exact h ⟨x, rfl⟩

/-- The actual polynomial pivot quotient induces precisely the
analytic equation and affine chart used in the pole calculation. -/
theorem witnessAlgebraicDivisorChartEquations :
    AlgebraicDivisorChartEquations ambientTop ambientComplement compactWitnessAlgebraicPair
      compactWitnessDivisorAtlas := by
  rintro ⟨b, p⟩
  let L := (modelToPatch p).trans (pivotCoordinatesEquiv p)
  let R := PivotRing p
  let j : affineSchemeOver ℂ R ⟶ compactAmbientSchemeOver := Over.homMk (ambientPivotChart b p) (by
    change ambientPivotChart b p ≫ compactAmbientSchemeOver.hom = _
    exact ambientPivotChart_over b p)
  let e := pivotFlatten p
  let f := pivotEquation witnessCoefficients b p
  refine ⟨PivotIndex p, inferInstance, R, inferInstance, inferInstance, L, e, f, 150, j,
    divisorPivotChart witnessCoefficients b p, by norm_num, ?_, ?_, ?_⟩
  · change IsOpenImmersion (ambientPivotChart b p)
    infer_instance
  · exact divisorPivotChart_isPullback witnessCoefficients b p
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
      rw [RingHom.comp_assoc, he, RingHom.comp_id] at h
      exact h.symm
    constructor
    · apply Over.OverMorphism.ext
      have hChart := congrArg (fun z => z.left) (ambientPivotAffineOver_point b p y)
      refine hChart.symm.trans ?_
      change Spec.map (CommRingCat.ofHom (eval (L x))) ≫
        (Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫ ambientPivotChart b p) =
        Spec.map (CommRingCat.ofHom ((MvPolynomial.aeval (L x)).comp e.symm.toAlgHom).toRingHom) ≫
          ambientPivotChart b p
      rw [← Category.assoc, ← Spec.map_comp]
      rfl
    · change eval (Mumford.Cubic.dehomogenizedLift p y) (MumfordUpstream.CubicRelativePurity.chartPolynomial b) =
        150 * ((MvPolynomial.aeval (L x)).comp e.symm.toAlgHom) f
      rw [show ((MvPolynomial.aeval (L x)).comp e.symm.toAlgHom) f = pivotEvaluation p v f from
        DFunLike.congr_fun hEval f, witness_chartPolynomial_eq, map_mul, eval_C]
      have h := eval_pivotPolynomial witnessCoefficients b p y
      rw [← eval_pivotFlatten p v] at h
      change pivotEvaluation p v (e (e.symm f)) = _ at h
      rw [AlgEquiv.apply_symm_apply] at h
      rw [h]

private def witnessRegularOutsideMarks : SmoothAwayFromMarks compactWitnessAlgebraicPair witnessMarks where
  regular := witnessOriginalRegularOver
  inclusion := witnessOriginalRegularInclusion
  openImmersion := inferInstance
  smooth := witnessOriginalRegular_smooth
  image := by
    ext y
    constructor
    · rintro ⟨v, hv⟩
      let x := witnessOriginalRegularPointHomeomorph.symm v
      have h := witnessOriginalRegularPointHomeomorph_toCompact x
      rw [show witnessOriginalRegularPointHomeomorph x = v from
        witnessOriginalRegularPointHomeomorph.apply_symm_apply v] at h
      have hy : y = witnessInclusion x.val := compactAmbientPointHomeomorph.injective
        (hv.symm.trans ((congrArg (schemeComplexPoints.map compactWitnessSchemeInclusion) h).trans
          (compactWitnessPointHomeomorph_inclusion x.val)))
      rw [hy]
      refine ⟨?_, ?_⟩
      · intro hU
        exact hU ⟨x.val, rfl⟩
      · rintro ⟨z, hz, he⟩
        exact x.property (witnessInclusion_isClosedEmbedding.injective he ▸ hz)
    · rintro ⟨hy, hyMarks⟩
      change y ∈ (Set.range witnessInclusion)ᶜᶜ at hy
      have hy' : y ∈ Set.range witnessInclusion := by simpa only [compl_compl] using hy
      obtain ⟨z, rfl⟩ := hy'
      let v : compactWitnessRegularOpen := ⟨z, fun hz => hyMarks ⟨z, hz, rfl⟩⟩
      refine ⟨witnessOriginalRegularPointHomeomorph v, ?_⟩
      exact (congrArg (schemeComplexPoints.map compactWitnessSchemeInclusion)
        (witnessOriginalRegularPointHomeomorph_toCompact v)).trans (compactWitnessPointHomeomorph_inclusion z)

private theorem witnessMarkedHodgeIdealPattern (I : LocalHodgeIdealReadout)
    (hI : NewtonHodgeIdealFormula I) (hC : HodgeIdealCoordinateInvariance I) :
    PointHodgeIdealPattern I compactWitnessDivisorAtlas witnessMarks := by
  rintro _ ⟨x, hx, rfl⟩
  have h : x = compactWitnessPoint0 ∨ x = compactWitnessPoint1 := by
    simpa only [compactWitnessPoints, Set.mem_insert_iff, Set.mem_singleton_iff] using hx
  rcases h with rfl | rfl
  · refine ⟨finiteEChart, witnessAffineToAmbientModel witnessPoint0Coordinates,
      witnessAffineToAmbientModel, (150 : ℂ)⁻¹, chartEquation0, ?_, by norm_num, ?_, ?_⟩
    · exact witnessAffine_chart_matches_embedding witnessAffinePoint0
    · simpa only [compactWitnessDivisorAtlas, map_add] using chartEquation0_is_normalized_actual_germ
    · have h0 : witnessNewtonEquation (0 : Fin 2) = chartEquation0 := by simp [witnessNewtonEquation]
      simpa only [h0] using witness_original_hodge_ideals I hI hC (0 : Fin 2)
  · refine ⟨finiteEChart, witnessAffineToAmbientModel witnessPoint1Coordinates,
      witnessAffineToAmbientModel, (150 : ℂ)⁻¹, chartEquation1, ?_, by norm_num, ?_, ?_⟩
    · exact witnessAffine_chart_matches_embedding witnessAffinePoint1
    · simpa only [compactWitnessDivisorAtlas, map_add] using chartEquation1_is_normalized_actual_germ
    · have h1 : witnessNewtonEquation (1 : Fin 2) = chartEquation1 := by simp [witnessNewtonEquation]
      simpa only [h1] using witness_original_hodge_ideals I hI hC (1 : Fin 2)

/-- Every germ satisfying the generic point-ideal pole condition is
included in the actual native presheaf of the witness. -/
def witnessPointIdealPoleTerms :
    PointIdealPoleTerms ambientTop ambientComplement compactWitnessDivisorAtlas witnessMarks where
  four := compactWitnessNativeFilteredTerms.four
  five := compactWitnessNativeFilteredTerms.five
  d := compactWitnessNativeFilteredTerms.d
  inclFour := compactWitnessNativeFilteredTerms.inclFour
  inclFive := compactWitnessNativeFilteredTerms.inclFive
  differential := compactWitnessNativeFilteredTerms.exteriorCompatibility
  injectiveFour _ _ _ h := Subtype.ext h
  injectiveFive _ _ _ h := Subtype.ext h
  rangeFour W form :=
    (compactWitnessNativeFilteredTerms_four_range W form).trans (compactWitnessPoleTest_iff 4 1 ∅ W.unop form).symm
  rangeFive W form :=
    (compactWitnessNativeFilteredTerms_five_range W form).trans
      (compactWitnessPoleTest_iff 5 2 witnessMarks W.unop form).symm

def witnessPointIdealOrdinaryComparison :
    PointIdealOrdinaryComparison (X := ambientTop) (O := ambientComplement) :=
  canonicalPointIdealOrdinaryComparison ambientTop ambientComplement ambientComplementDeRham_six_isZero

/-- For this specific compact witness the model admitted by the
uniform Saito assertion has precisely the native filtered Betti map. -/
theorem witnessPointIdealBettiMap :
    (witnessPointIdealPoleTerms.filteredPresentation witnessPointIdealOrdinaryComparison).bettiMap
      ambientTop ambientComplement 5 = compactWitnessNativeFilteredTerms.filteredBettiMap := rfl

/-- The compact witness satisfies the hypotheses of the uniform
point-ideal filtered de Rham comparison using the original two
local equations. -/
theorem compactWitness_filteredDR_of_point_ideals
    (I : LocalHodgeIdealReadout) (hI : NewtonHodgeIdealFormula I) (hCov : HodgeIdealCoordinateInvariance I)
    (L : HodgeFiltrationReadout) (hDR : SaitoPointIdealFilteredDeRham I L) :
    L.onComplement compactWitnessAlgebraicPair 5 4 = compactWitnessNativeFilteredTerms.filteredBettiMap.hom.range := by
  rw [← witnessPointIdealBettiMap]
  exact hDR compactWitnessAlgebraicPair compactWitnessAlgebraicPair_smoothProjectiveHypersurface
    compactWitnessDivisorAtlas witnessMarks marksFinite marksOnDivisor witnessAlgebraicDivisorChartEquations
    witnessRegularOutsideMarks
    (witnessMarkedHodgeIdealPattern I hI hCov) witnessPointIdealPoleTerms ambientComplementDeRham_six_isZero

/-- The cofinite Gaussian statement now uses only the uniform
classical filtered, support and variation assertions. -/
theorem exists_gaussianCofiniteCubicFibres_of_point_ideal_filtration
    (I : LocalHodgeIdealReadout) (hI : NewtonHodgeIdealFormula I) (hCov : HodgeIdealCoordinateInvariance I)
    (H : AbsoluteIntersectionHodgeReadout)
    (L : HodgeFiltrationReadout) (hL : LocalizationStrict L)
    (hCdm : ShiftedDualHodgeSupport H L) (hDR : SaitoPointIdealFilteredDeRham I L)
    (e : EyralOkaIsolatedNewtonWhitneyB) (iso : ThomFirstIsotopyForMarkedHypersurfaces)
    (saito : SaitoAnalyticProjectiveIHDirectImage H) :
    ∃ r : PeriodBranchRestriction, ∀ t : CubicBranchParameter, r.certifies t →
      ∃ bad : Set ℂ, bad.Finite ∧ ∀ c ∉ bad,
        let q := gaussianCubicParameter t.points c
        c ≠ 0 ∧ Function.Injective t.points ∧ q ∈ certifiedCubicPlaneParameters ∧
        cubicProjectiveJacobianLocus (cubicCoefficientsAt t.points (c ^ 2)) =
          Set.range (movingSectionAmbientPoint q.rows q.2) ∧
        IsIntegral (cubicDivisorScheme (cubicCoefficientsAt t.points (c ^ 2))) ∧
        ∀ x : cubicFamilyIntersectionCohomology q 4, cubicFamilyIH4Sign q x = -x →
          x ∈ (cubicFamilyHodgeOfSaito H q).hodgeClasses 2 :=
  exists_gaussianCofiniteCubicFibres_of_classical_support H L hL hCdm compactWitnessNativeFilteredTerms
    (compactWitness_filteredDR_of_point_ideals I hI hCov L hDR).le e iso saito

#print axioms compactWitness_filteredDR_of_point_ideals
#print axioms witnessAlgebraicDivisorChartEquations
#print axioms witnessPointIdealBettiMap
#print axioms exists_gaussianCofiniteCubicFibres_of_point_ideal_filtration

end
end MumfordUpstream.ProjectiveHypersurfaceFilteredPoles
