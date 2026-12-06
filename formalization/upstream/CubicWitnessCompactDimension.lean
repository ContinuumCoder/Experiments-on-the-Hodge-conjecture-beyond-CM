import MumfordUpstream.CubicWitnessStrictCodimension
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-! Dimensions of the original compact ambient scheme and its actual
integral cubic, before any modification. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory
open CubicAlgebraicAmbient CubicAlgebraicFormsModel CubicAlgebraicBaseProjection CubicAlgebraicDivisorGlobal
open CubicAlgebraicAnalyticEquations (witnessCoefficients)
open CubicCompactPivotChart
open Mumford.CubicDivisorTransition (CubicCoefficients)
open OAI.AlgebraicGeometry.Foundations.Scheme
open OAI.AlgebraicGeometry.CycleClass.Thom.Affine.DimensionBridge.Constructions
open OAI.PiExponent.ProjectiveLine (structureMap)

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

private theorem pivotRing_trdeg (p : Fin 5) : Algebra.trdeg ℂ (PivotRing p) = 5 := by
  rw [← (pivotFlatten p).trdeg_eq, MvPolynomial.trdeg_of_isDomain, Cardinal.mk_fintype, Cardinal.lift_natCast]
  exact congrArg (fun n : ℕ => (n : Cardinal)) (show Fintype.card (PivotIndex p) = 5 by fin_cases p <;> decide)

/-- The original projective-bundle ambient scheme has dimension five,
computed on a nonempty native projective chart. -/
theorem witnessCompactAmbient_transcendenceDimension :
    TranscendenceDimension.schemeTranscendenceDimension cubicAmbientToComplex = 5 := by
  let a := ambientPivotChart true 4
  have h := OpenFunctionField.schemeTranscendenceDimension_openImmersion a cubicAmbientToComplex
  have ha : a ≫ cubicAmbientToComplex =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (PivotRing 4))) := by
    rw [cubicAmbient_structure_eq, ambientPivotChart_over]
  rw [ha, schemeTranscendenceDimension_spec_algebra, pivotRing_trdeg] at h
  exact h.symm.trans (by norm_num)

/-- Every integral compact cubic in the family is four-dimensional. -/
theorem cubicDivisor_transcendenceDimension
    (B : CubicCoefficients ℂ) [IsIntegral (cubicDivisorScheme B)] :
    TranscendenceDimension.schemeTranscendenceDimension
      (cubicDivisorProjection B ≫ structureMap ℂ) = 4 := by
  let n := TranscendenceDimension.schemeTranscendenceDimension
    (cubicDivisorProjection B ≫ structureMap ℂ)
  have h : TranscendenceDimension.schemeTranscendenceDimension cubicAmbientToComplex - n = 1 :=
    cubicDivisor_codimension B
  rw [witnessCompactAmbient_transcendenceDimension] at h
  change n = 4
  omega

/-- Every nonempty open subscheme of an integral compact cubic carries
the same four-dimensional function field. -/
theorem cubicDivisor_open_transcendenceDimension (B : CubicCoefficients ℂ)
    [IsIntegral (cubicDivisorScheme B)] {Z : Scheme.{0}} (j : Z ⟶ cubicDivisorScheme B)
    [IsOpenImmersion j] [Nonempty Z] :
    letI : IsIntegral Z := isIntegral_of_isOpenImmersion j
    TranscendenceDimension.schemeTranscendenceDimension
      (j ≫ (cubicDivisorProjection B ≫ structureMap ℂ)) = 4 := by
  let : IsIntegral Z := isIntegral_of_isOpenImmersion j
  exact (OpenFunctionField.schemeTranscendenceDimension_openImmersion j
    (cubicDivisorProjection B ≫ structureMap ℂ)).trans (cubicDivisor_transcendenceDimension B)

/-- The original compact cubic is an integral fourfold. -/
theorem witnessCompactCubic_transcendenceDimension :
    letI := witnessCompactCubic_isIntegral
    TranscendenceDimension.schemeTranscendenceDimension
      (cubicDivisorProjection witnessCoefficients ≫ structureMap ℂ) = 4 := by
  let : IsIntegral (cubicDivisorScheme witnessCoefficients) := witnessCompactCubic_isIntegral
  exact cubicDivisor_transcendenceDimension witnessCoefficients

#print axioms witnessCompactAmbient_transcendenceDimension
#print axioms cubicDivisor_transcendenceDimension
#print axioms cubicDivisor_open_transcendenceDimension
#print axioms witnessCompactCubic_transcendenceDimension

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
