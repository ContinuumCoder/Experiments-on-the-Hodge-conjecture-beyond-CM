import MumfordUpstream.CubicCompactAmbientPointHomeomorph
import MumfordUpstream.CubicAlgebraicAnalyticEquations
import MumfordUpstream.CubicClosedDivisorPointRange
import MumfordUpstream.ClosedImmersionComplexPointRange
import MumfordUpstream.CubicCoveringNormalization
import MumfordUpstream.CubicCompactDivisorSignScheme
import OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemeClosed
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-! The moving compact analytic cubic is the analytification of the
algebraic divisor with the same coefficients, compatibly with the sign. -/

namespace MumfordUpstream.CubicAlgebraicAmbient

open AlgebraicGeometry CategoryTheory Limits MvPolynomial Set
open Mumford.CubicDivisorTransition Mumford.Cubic
open CubicAlgebraicDivisorCharts CubicAlgebraicDivisorGlobal CubicAlgebraicDivisorOverlap
open CubicAlgebraicAnalyticEquations CubicProjectiveBaseTransition CubicAlgebraicEquations
open CubicProjectiveTopology CubicAmbientTopology CubicRelativePurity
open OAI.AlgebraicGeometry.Foundations.Scheme
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000

variable (A : CubicCoefficients ℂ)

abbrev cubicFamilyAlgebraicOver :=
  Over.mk (cubicDivisorToAmbient A ≫ compactAmbientSchemeOver.hom)

def cubicFamilyAlgebraicInclusion : cubicFamilyAlgebraicOver A ⟶ compactAmbientSchemeOver :=
  Over.homMk (cubicDivisorToAmbient A) rfl

instance : IsClosedImmersion (cubicFamilyAlgebraicInclusion A).left :=
  cubicDivisorToAmbient_closed A

private theorem chartRange (b : Bool) :
    Set.range (chartDivisorInclusion A b) = chartImmersion b ⁻¹' Set.range (cubicDivisorToAmbient A) := by
  let e := (divisorChart_isPullback A b).isoPullback
  let i := chartDivisorInclusion A b
  let π := pullback.snd (cubicDivisorToAmbient A) (chartImmersion b)
  have h : e.hom ≫ π = i := (divisorChart_isPullback A b).isoPullback_hom_snd
  change Set.range i = _
  rw [← h]
  have hr : Set.range (e.hom ≫ π) = Set.range π := by
    ext z
    constructor
    · rintro ⟨w,rfl⟩
      exact ⟨e.hom w,rfl⟩
    · rintro ⟨w,rfl⟩
      refine ⟨e.inv w,?_⟩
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

private theorem evalCubic (b : Bool) (h : ℂ) (v : Fibre) :
    evaluateAmbientModel h v (cubicChartForm A b) = cubicHomogeneousEquation A b h v := by
  let e := MvPolynomial.eval₂Hom (Polynomial.evalRingHom h) v
  have hA : (A.map (C.comp Polynomial.C)).map e = A := by
    simp [CubicCoefficients.map, LinearCoefficients.map, e]
  cases b
  · change e (finiteEquation _ _ _ _ _ _ _) = _
    rw [map_finiteEquation,hA]
    simp [e,cubicHomogeneousEquation]
  · change e (infinityEquation _ _ _ _ _ _ _) = _
    rw [map_infinityEquation,hA]
    simp [e,cubicHomogeneousEquation]

private theorem affineBaseVectorPoint_mem_chart (b : Bool) (h : ℂ) (v : Fibre) (hv : v ≠ 0) :
    schemeComplexPoints.underlying (affineBaseVectorPoint h v hv) ∈
      Set.range (chartDivisorInclusion A b) ↔
      evaluateAmbientModel h v (cubicChartForm A b) = 0 := by
  let F := cubicChartForm A b
  let x : ProjectiveSpace.complexBase := schemeComplexPoints.basePoint
  rw [cubicChartImmersion_mem_range F]
  change coefficientGraded (baseEval h) (F : MvPolynomial (Fin 5) chartBase) ∈
    (ProjectiveVectorPoint.projectiveVectorPoint v hv x).asHomogeneousIdeal ↔ _
  have hh := ProjectiveVectorScale.projectiveVectorPoint_homogeneous_mem_iff v hv
    (coefficientGraded (baseEval h) F.val) 3 ((coefficientGraded (baseEval h)).map_mem F.property) x
  exact hh.trans ((congrArg (· = 0) (RingHom.congr_fun (evalSpecialized h v) F.val)).to_iff)

theorem compactAmbientPointHomeomorph_mem_movingCubic (a : CompactAmbient) :
    compactAmbientPointHomeomorph a ∈ range (schemeComplexPoints.map (cubicFamilyAlgebraicInclusion A)) ↔
      a ∈ cubicAnalyticLocus A := by
  rw [schemeComplexPoints_range_closedImmersion]
  have step (b : Bool) (h : ℂ) (v : Fibre) (hv : v ≠ 0) :
      schemeComplexPoints.underlying
        (schemeComplexPoints.map (ambientChartOver b)
          (affineBaseModelAnalyticProduct.symm (h,Projectivization.mk ℂ v hv))) ∈
          range (cubicFamilyAlgebraicInclusion A).left ↔
      chartInclusion b (h,Projectivization.mk ℂ v hv) ∈ cubicAnalyticLocus A := by
    change chartImmersion b (schemeComplexPoints.underlying (affineBaseModelAnalyticProduct.symm
      (h,Projectivization.mk ℂ v hv))) ∈ range (cubicDivisorToAmbient A) ↔ _
    rw [← Set.mem_preimage, ← chartRange A]
    have he := affineBaseModelAnalyticProduct_vectorPoint h v hv
    nth_rw 1 [← he]
    rw [Homeomorph.symm_apply_apply, affineBaseVectorPoint_mem_chart, evalCubic]
    exact (cubicAnalyticLocus_chartInclusion_iff A b h ⟨v,hv⟩).symm
  induction a using Quotient.inductionOn with
  | h a =>
    cases a with
    | inl p =>
      obtain ⟨h,q⟩ := p
      induction q using Projectivization.ind with
      | h v hv => exact step false h v hv
    | inr p =>
      obtain ⟨h,q⟩ := p
      induction q using Projectivization.ind with
      | h v hv => exact step true h v hv

def movingCubicPointHomeomorph : cubicAnalyticLocus A ≃ₜ schemeComplexPoints (cubicFamilyAlgebraicOver A) :=
  (compactAmbientPointHomeomorph.subtype (fun a => (compactAmbientPointHomeomorph_mem_movingCubic A a).symm)).trans
    (schemeComplexPoints.isClosedEmbedding_map_of_isClosedImmersion
      (cubicFamilyAlgebraicInclusion A)).isEmbedding.toHomeomorph.symm

theorem movingCubicPointHomeomorph_inclusion (x : cubicAnalyticLocus A) :
    schemeComplexPoints.map (cubicFamilyAlgebraicInclusion A) (movingCubicPointHomeomorph A x) =
      compactAmbientPointHomeomorph x.val := by
  let F := (schemeComplexPoints.isClosedEmbedding_map_of_isClosedImmersion
    (cubicFamilyAlgebraicInclusion A)).isEmbedding.toHomeomorph
  let I := compactAmbientPointHomeomorph.subtype (fun a => (compactAmbientPointHomeomorph_mem_movingCubic A a).symm)
  change (F (F.symm (I x))).val = _
  rw [Homeomorph.apply_symm_apply]
  rfl

def movingCubicAlgebraicSign : cubicFamilyAlgebraicOver A ⟶ cubicFamilyAlgebraicOver A :=
  Over.homMk (cubicDivisorSign A) (by
    change cubicDivisorSign A ≫ cubicDivisorToAmbient A ≫ compactAmbientSchemeOver.hom = _
    rw [← Category.assoc,cubicDivisorSign_inclusion,Category.assoc]
    exact congrArg (cubicDivisorToAmbient A ≫ ·) (Over.w cubicAmbientSignOver))

theorem movingCubicPointHomeomorph_equivariant (x : cubicAnalyticLocus A) :
    movingCubicPointHomeomorph A
      ((ambientSignHomeomorphism.subtype fun z => (ambientSign_mem_cubicAnalyticLocus_iff A z).symm) x) =
      schemeComplexPoints.map (movingCubicAlgebraicSign A) (movingCubicPointHomeomorph A x) := by
  let i := cubicFamilyAlgebraicInclusion A
  let t := cubicAmbientSignOver
  let s := movingCubicAlgebraicSign A
  let y := movingCubicPointHomeomorph A x
  apply (schemeComplexPoints.isClosedEmbedding_map_of_isClosedImmersion i).injective
  calc
    _ = compactAmbientPointHomeomorph (ambientSignHomeomorphism x.val) := movingCubicPointHomeomorph_inclusion A _
    _ = schemeComplexPoints.map t (compactAmbientPointHomeomorph x.val) := compactAmbientPointHomeomorph_equivariant _
    _ = schemeComplexPoints.map t (schemeComplexPoints.map i y) :=
      congrArg (schemeComplexPoints.map t) (movingCubicPointHomeomorph_inclusion A x).symm
    _ = schemeComplexPoints.map (i ≫ t) y := rfl
    _ = schemeComplexPoints.map (s ≫ i) y :=
      congrArg (fun f => schemeComplexPoints.map f y)
        (Over.OverMorphism.ext (cubicDivisorSign_inclusion A)).symm
    _ = _ := rfl

#print axioms movingCubicPointHomeomorph_inclusion
#print axioms movingCubicPointHomeomorph_equivariant

end
end MumfordUpstream.CubicAlgebraicAmbient
