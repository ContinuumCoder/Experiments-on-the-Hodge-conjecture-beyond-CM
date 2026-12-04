import MumfordUpstream.CubicCompactAmbientPointHomeomorph
import MumfordUpstream.CubicAlgebraicAnalyticEquations
import MumfordUpstream.CubicClosedDivisorPointRange
import MumfordUpstream.ClosedImmersionComplexPointRange
import OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemeClosed
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-! The analytic cubic witness is the complex-point space of the actual
glued algebraic divisor. -/

namespace MumfordUpstream.CubicAlgebraicAmbient

open AlgebraicGeometry CategoryTheory Limits MvPolynomial
open CubicAlgebraicDivisorCharts CubicAlgebraicDivisorGlobal CubicAlgebraicDivisorOverlap
open CubicAlgebraicAnalyticEquations CubicProjectiveBaseTransition
open CubicProjectiveTopology CubicAmbientTopology
open OAI.AlgebraicGeometry.Foundations.Scheme
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

abbrev compactWitnessSchemeOver :=
  Over.mk (cubicDivisorToAmbient witnessCoefficients ≫ compactAmbientSchemeOver.hom)

def compactWitnessSchemeInclusion : compactWitnessSchemeOver ⟶ compactAmbientSchemeOver :=
  Over.homMk (cubicDivisorToAmbient witnessCoefficients) rfl

instance compactWitnessSchemeInclusion_closed : IsClosedImmersion compactWitnessSchemeInclusion.left :=
  cubicDivisorToAmbient_closed witnessCoefficients

private theorem chartInclusion_range (b : Bool) :
    Set.range (chartDivisorInclusion witnessCoefficients b) =
      chartImmersion b ⁻¹' Set.range (cubicDivisorToAmbient witnessCoefficients) := by
  let e := (divisorChart_isPullback witnessCoefficients b).isoPullback
  let i := chartDivisorInclusion witnessCoefficients b
  let π := pullback.snd (cubicDivisorToAmbient witnessCoefficients) (chartImmersion b)
  have h : e.hom ≫ π = i :=
    (divisorChart_isPullback witnessCoefficients b).isoPullback_hom_snd
  change Set.range i = _
  rw [← h]
  have hr : Set.range (e.hom ≫ π) = Set.range π := by
    ext z
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨e.hom w, rfl⟩
    · rintro ⟨w, rfl⟩
      refine ⟨e.inv w, ?_⟩
      exact congrArg (fun f => f w) (e.inv_hom_id_assoc π)
  exact hr.trans (Scheme.Pullback.range_snd _ _)

private theorem evalSpecialized (h : ℂ) (v : Fibre) :
    (MvPolynomial.eval v).comp (coefficientGraded (baseEval h)).toRingHom =
      evaluateAmbientModel h v := by
  apply MvPolynomial.ringHom_ext
  · intro p
    change MvPolynomial.eval v (coefficientGraded (baseEval h) (C p)) =
      MvPolynomial.eval₂Hom (Polynomial.evalRingHom h) v (C p)
    simp [MvPolynomial.eval₂Hom_C]
  · intro j
    change MvPolynomial.eval v (coefficientGraded (baseEval h) (X j)) =
      MvPolynomial.eval₂Hom (Polynomial.evalRingHom h) v (X j)
    simp

private theorem affineBaseVectorPoint_mem_chartDivisor (b : Bool) (h : ℂ) (v : Fibre) (hv : v ≠ 0) :
    schemeComplexPoints.underlying (affineBaseVectorPoint h v hv) ∈
      Set.range (chartDivisorInclusion witnessCoefficients b) ↔
      evaluateAmbientModel h v (cubicChartForm witnessCoefficients b) = 0 := by
  let F := cubicChartForm witnessCoefficients b
  let x : ProjectiveSpace.complexBase := schemeComplexPoints.basePoint
  rw [cubicChartImmersion_mem_range F]
  change coefficientGraded (baseEval h) (F : MvPolynomial (Fin 5) chartBase) ∈
    (ProjectiveVectorPoint.projectiveVectorPoint v hv x).asHomogeneousIdeal ↔ _
  have hh := ProjectiveVectorScale.projectiveVectorPoint_homogeneous_mem_iff v hv
    (coefficientGraded (baseEval h) F.val) 3 ((coefficientGraded (baseEval h)).map_mem F.property) x
  exact hh.trans ((congrArg (· = 0) (RingHom.congr_fun (evalSpecialized h v) F.val)).to_iff)

private theorem finiteAmbientVectorPoint_mem_witness (h : ℂ) (v : Fibre) (hv : v ≠ 0) :
    finiteAmbientInclusion (h, Projectivization.mk ℂ v hv) ∈ Set.range witnessInclusion ↔
      evaluateAmbientModel h v (cubicChartForm witnessCoefficients false) = 0 := by
  let w : FibreNonzero := ⟨v, hv⟩
  have he := finiteProjectiveLocus_mk h w
  change (h, Projectivization.mk ℂ v hv) ∈ finiteProjectiveLocus ↔
    Mumford.Cubic.scaledCubicEquation h (v 0) (v 1) (v 2) (v 3) (v 4) = 0 at he
  rw [finiteWitnessEvaluation h v, mul_eq_zero, or_iff_right (by norm_num : (150 : ℂ) ≠ 0)] at he
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨z, hz, _⟩ := finite_chart_of_ambient_eq ha
    exact he.mp (hz ▸ z.property)
  · intro hz
    let a : FiniteChart := ⟨(h, Projectivization.mk ℂ v hv), he.mpr hz⟩
    exact ⟨finiteChartInclusion a, witnessInclusion_finite a⟩

private theorem infinityAmbientVectorPoint_mem_witness (k : ℂ) (v : Fibre) (hv : v ≠ 0) :
    infinityAmbientInclusion (k, Projectivization.mk ℂ v hv) ∈ Set.range witnessInclusion ↔
      evaluateAmbientModel k v (cubicChartForm witnessCoefficients true) = 0 := by
  let w : FibreNonzero := ⟨v, hv⟩
  have he := infinityProjectiveLocus_mk k w
  change (k, Projectivization.mk ℂ v hv) ∈ infinityProjectiveLocus ↔
    Mumford.Cubic.scaledCubicInfinity k (v 0) (v 1) (v 2) (v 3) (v 4) = 0 at he
  rw [infinityWitnessEvaluation k v, mul_eq_zero, or_iff_right (by norm_num : (150 : ℂ) ≠ 0)] at he
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨z, hz, _⟩ := infinity_chart_of_ambient_eq ha
    exact he.mp (hz ▸ z.property)
  · intro hz
    let a : InfinityChart := ⟨(k, Projectivization.mk ℂ v hv), he.mpr hz⟩
    exact ⟨infinityChartInclusion a, witnessInclusion_infinity a⟩

/-- The actual algebraic cubic and the analytic witness have the same
closed subset in the identified compact ambient space. -/
theorem compactAmbientPointHomeomorph_mem_witness (a : CompactAmbient) :
    compactAmbientPointHomeomorph a ∈ Set.range (schemeComplexPoints.map compactWitnessSchemeInclusion) ↔
      a ∈ Set.range witnessInclusion := by
  rw [schemeComplexPoints_range_closedImmersion]
  induction a using Quotient.inductionOn with
  | h a =>
    have step (b : Bool) (h : ℂ) (v : Fibre) (hv : v ≠ 0) :
        schemeComplexPoints.underlying
          (schemeComplexPoints.map (ambientChartOver b)
            (affineBaseModelAnalyticProduct.symm (h, Projectivization.mk ℂ v hv))) ∈
            Set.range compactWitnessSchemeInclusion.left ↔
          evaluateAmbientModel h v (cubicChartForm witnessCoefficients b) = 0 := by
      change chartImmersion b (schemeComplexPoints.underlying (affineBaseModelAnalyticProduct.symm
        (h, Projectivization.mk ℂ v hv))) ∈ Set.range (cubicDivisorToAmbient witnessCoefficients) ↔ _
      rw [← Set.mem_preimage, ← chartInclusion_range]
      have he := affineBaseModelAnalyticProduct_vectorPoint h v hv
      nth_rw 1 [← he]
      rw [Homeomorph.symm_apply_apply]
      exact affineBaseVectorPoint_mem_chartDivisor b h v hv
    cases a with
    | inl p =>
      obtain ⟨h, q⟩ := p
      induction q using Projectivization.ind with
      | h v hv =>
        exact (step false h v hv).trans (finiteAmbientVectorPoint_mem_witness h v hv).symm
    | inr p =>
      obtain ⟨k, q⟩ := p
      induction q using Projectivization.ind with
      | h v hv =>
        exact (step true k v hv).trans (infinityAmbientVectorPoint_mem_witness k v hv).symm

/-- The comparison of the actual compact algebraic cubic with the analytic
compact witness, compatible with their embeddings in the ambient bundle. -/
def compactWitnessPointHomeomorph : CompactWitness ≃ₜ schemeComplexPoints compactWitnessSchemeOver := by
  let E := witnessInclusion_isClosedEmbedding.isEmbedding.toHomeomorph
  let F := (schemeComplexPoints.isClosedEmbedding_map_of_isClosedImmersion compactWitnessSchemeInclusion).isEmbedding.toHomeomorph
  exact E.trans ((compactAmbientPointHomeomorph.subtype
    (fun a => (compactAmbientPointHomeomorph_mem_witness a).symm)).trans F.symm)

theorem compactWitnessPointHomeomorph_inclusion (x : CompactWitness) :
    schemeComplexPoints.map compactWitnessSchemeInclusion (compactWitnessPointHomeomorph x) =
      compactAmbientPointHomeomorph (witnessInclusion x) := by
  let E := witnessInclusion_isClosedEmbedding.isEmbedding.toHomeomorph
  let F := (schemeComplexPoints.isClosedEmbedding_map_of_isClosedImmersion
    compactWitnessSchemeInclusion).isEmbedding.toHomeomorph
  let I := compactAmbientPointHomeomorph.subtype
    (fun a => (compactAmbientPointHomeomorph_mem_witness a).symm)
  change (F (F.symm (I (E x)))).val = _
  rw [Homeomorph.apply_symm_apply]
  rfl

#print axioms compactAmbientPointHomeomorph_mem_witness
#print axioms compactWitnessPointHomeomorph
#print axioms compactWitnessPointHomeomorph_inclusion

end

end MumfordUpstream.CubicAlgebraicAmbient
